package main

import (
	"bufio"
	"bytes"
	"crypto/tls"
	"embed"
	"encoding/json"
	"fmt"
	"io"
	"log"
	"net"
	"net/http"
	"net/http/httputil"
	"net/url"
	"os"
	"os/exec"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
)

//go:embed templates/*
var templateFS embed.FS

// ---------------------------------------------------------------------------
// Configuration constants
// ---------------------------------------------------------------------------
const (
	targetURL           = "http://127.0.0.1:8080"
	managementPort      = 8090
	blocklistFile       = "/etc/proxyshield/blocked_ips.txt"
	defaultAutoUnbanSec = 300
	rateLimitWindow     = 10
	maxReqPerWindow     = 60
	ddosBanThreshold    = 200
	maxContentLength    = 10485760
	logFilePath         = "/var/log/proxyshield.log"
	sslCertFile         = "/etc/letsencrypt/live/yourdomain.com/fullchain.pem"
	sslKeyFile          = "/etc/letsencrypt/live/yourdomain.com/privkey.pem"
	maxTrafficLogs      = 2000
	maxAPILogReturn     = 200
)

// ---------------------------------------------------------------------------
// Logging
// ---------------------------------------------------------------------------
var logger *log.Logger

func initLogging() {
	logFile, err := os.OpenFile(logFilePath, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0644)
	if err != nil {
		fmt.Fprintf(os.Stderr, "Warning: Could not open log file: %v\n", err)
		logger = log.New(os.Stderr, "", log.LstdFlags)
		return
	}
	multiWriter := io.MultiWriter(os.Stdout, logFile)
	logger = log.New(multiWriter, "", log.LstdFlags)
}

// ---------------------------------------------------------------------------
// Regular expressions (WAF)
// ---------------------------------------------------------------------------
var badUserAgents = []string{
	"sqlmap", "nikto", "dirbuster", "nmap", "masscan",
	"w3af", "acunetix", "netsparker", "hydra", "zmeu",
}

var l7ExploitPatterns = []string{
	`\.\./`, `\.\.\\`,
	`union\s+select`, `or\s+\d+=\d+`,
	`select\s+.*\s+from`, `concat\(`,
	`<script`, `javascript:`, `onerror=`,
	`\.env`, `wp-config`, `\.git`,
	`etc/passwd`, `boot\.ini`,
}

var uaRegex *regexp.Regexp
var wafRegex *regexp.Regexp

func initRegexes() {
	uaPattern := "(?i)" + strings.Join(badUserAgents, "|")
	uaRegex = regexp.MustCompile(uaPattern)
	wafPattern := "(?i)" + strings.Join(l7ExploitPatterns, "|")
	wafRegex = regexp.MustCompile(wafPattern)
}

// ---------------------------------------------------------------------------
// Geo location cache
// ---------------------------------------------------------------------------
type GeoLocation struct {
	Country string `json:"country"`
	City    string `json:"city"`
	Org     string `json:"org"`
	Query   string `json:"query"`
}

var geoClient = &http.Client{Timeout: 3 * time.Second}

func fetchGeoLocation(ip string) *GeoLocation {
	if ip == "" || strings.HasPrefix(ip, "127.") || strings.HasPrefix(ip, "192.168.") || ip == "::1" {
		return &GeoLocation{Country: "Localhost", City: "Localhost"}
	}
	req, _ := http.NewRequest("GET", "http://ip-api.com/json/"+ip, nil)
	resp, err := geoClient.Do(req)
	if err != nil {
		return &GeoLocation{Country: "Unknown"}
	}
	defer resp.Body.Close()
	var loc GeoLocation
	json.NewDecoder(resp.Body).Decode(&loc)
	return &loc
}

// ---------------------------------------------------------------------------
// Traffic log entry (with StatusCode added)
// ---------------------------------------------------------------------------
type TrafficLogEntry struct {
	IP         string       `json:"ip"`
	Timestamp  time.Time    `json:"timestamp"`
	Path       string       `json:"path"`
	UserAgent  string       `json:"user_agent"`
	Location   *GeoLocation `json:"location"`
	StatusCode int          `json:"status_code"` // ← ADDED
}

// ---------------------------------------------------------------------------
// statusRecorder – captures HTTP status code for logging
// ---------------------------------------------------------------------------
type statusRecorder struct {
	http.ResponseWriter
	statusCode int
}

func (s *statusRecorder) WriteHeader(code int) {
	s.statusCode = code
	s.ResponseWriter.WriteHeader(code)
}

func (s *statusRecorder) Write(b []byte) (int, error) {
	if s.statusCode == 0 {
		s.statusCode = http.StatusOK // default if WriteHeader not called
	}
	return s.ResponseWriter.Write(b)
}

// ---------------------------------------------------------------------------
// Shared state
// ---------------------------------------------------------------------------
type ProxyShield struct {
	mu               sync.RWMutex
	blockedIPs       map[string]time.Time
	rateTracker      map[string][]time.Time
	pendingReverify  map[string]bool
	autoUnbanSeconds int
	unbanTimers      map[string]*time.Timer

	trafficLogs     []TrafficLogEntry
	ipLocationCache map[string]*GeoLocation
}

func NewProxyShield() *ProxyShield {
	return &ProxyShield{
		blockedIPs:       make(map[string]time.Time),
		rateTracker:      make(map[string][]time.Time),
		pendingReverify:  make(map[string]bool),
		autoUnbanSeconds: defaultAutoUnbanSec,
		unbanTimers:      make(map[string]*time.Timer),
		trafficLogs:      make([]TrafficLogEntry, 0, maxTrafficLogs),
		ipLocationCache:  make(map[string]*GeoLocation),
	}
}

// ---------------------------------------------------------------------------
// Persistent blocklist file
// ---------------------------------------------------------------------------
func (ps *ProxyShield) loadBlocklist() map[string]time.Time {
	banned := make(map[string]time.Time)
	file, err := os.Open(blocklistFile)
	if err != nil {
		os.MkdirAll("/etc/proxyshield", 0755)
		return banned
	}
	defer file.Close()

	scanner := bufio.NewScanner(file)
	for scanner.Scan() {
		line := strings.TrimSpace(scanner.Text())
		if line == "" {
			continue
		}
		parts := strings.Fields(line)
		if len(parts) < 2 {
			continue
		}
		ip := parts[0]
		ts, err := strconv.ParseFloat(parts[1], 64)
		if err != nil {
			ts = float64(time.Now().Unix())
		}
		banned[ip] = time.Unix(int64(ts), 0)
	}
	return banned
}

func (ps *ProxyShield) saveBlocklist(banned map[string]time.Time) {
	os.MkdirAll("/etc/proxyshield", 0755)
	file, err := os.Create(blocklistFile)
	if err != nil {
		logger.Printf("ERROR: Could not save blocklist: %v\n", err)
		return
	}
	defer file.Close()

	ips := make([]string, 0, len(banned))
	for ip := range banned {
		ips = append(ips, ip)
	}
	sort.Strings(ips)

	for _, ip := range ips {
		ts := banned[ip].Unix()
		fmt.Fprintf(file, "%s %d\n", ip, ts)
	}
}

// ---------------------------------------------------------------------------
// iptables / fail2ban helpers
// ---------------------------------------------------------------------------
func runCommand(name string, args ...string) error {
	cmd := exec.Command(name, args...)
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		return fmt.Errorf("%s %v: %s", name, args, stderr.String())
	}
	return nil
}

func runCommandOutput(name string, args ...string) (string, error) {
	cmd := exec.Command(name, args...)
	out, err := cmd.Output()
	if err != nil {
		return "", err
	}
	return string(out), nil
}

func (ps *ProxyShield) enforceKernelDrop(ip string) {
	check := exec.Command("iptables", "-C", "INPUT", "-s", ip, "-j", "DROP")
	if check.Run() == nil {
		return
	}
	err := runCommand("iptables", "-I", "INPUT", "1", "-s", ip, "-j", "DROP")
	if err != nil {
		logger.Printf("KERNEL SHIELD ERROR: %v\n", err)
	} else {
		logger.Printf("KERNEL SHIELD: Successfully dropped packet traffic from %s at kernel layer.\n", ip)
	}
}

func (ps *ProxyShield) removeKernelDrop(ip string) {
	ipCidr := ip + "/32"
	for _, target := range []string{"DROP", "REJECT"} {
		for {
			check := exec.Command("iptables", "-C", "INPUT", "-s", ipCidr, "-j", target)
			if check.Run() != nil {
				break
			}
			err := runCommand("iptables", "-D", "INPUT", "-s", ipCidr, "-j", target)
			if err != nil {
				logger.Printf("Error deleting INPUT %s for %s: %v\n", target, ip, err)
			} else {
				logger.Printf("KERNEL UNBLOCK: removed INPUT %s for %s\n", target, ip)
			}
		}
	}

	f2bChain := "f2b-proxyshield"
	if _, err := runCommandOutput("iptables", "-L", f2bChain); err == nil {
		listOut, err := runCommandOutput("iptables", "-L", f2bChain, "-n", "--line-numbers")
		if err == nil {
			lines := strings.Split(listOut, "\n")
			var nums []int
			for _, line := range lines {
				if strings.Contains(line, ip) {
					parts := strings.Fields(line)
					if len(parts) > 0 {
						if n, err := strconv.Atoi(parts[0]); err == nil {
							nums = append(nums, n)
						}
					}
				}
			}
			sort.Sort(sort.Reverse(sort.IntSlice(nums)))
			for _, num := range nums {
				err := runCommand("iptables", "-D", f2bChain, strconv.Itoa(num))
				if err != nil {
					logger.Printf("Error deleting rule %d from %s: %v\n", num, f2bChain, err)
				} else {
					logger.Printf("KERNEL UNBLOCK: deleted rule %d from %s for %s\n", num, f2bChain, ip)
				}
			}
		}
	}

	allRules, err := runCommandOutput("iptables", "-S")
	if err == nil {
		for _, rule := range strings.Split(allRules, "\n") {
			rule = strings.TrimSpace(rule)
			if strings.Contains(rule, ipCidr) || strings.Contains(rule, " "+ip+" ") || strings.Contains(rule, ip+"/") {
				if strings.HasPrefix(rule, "-A ") {
					args := strings.Fields(rule[3:])
					deleteArgs := append([]string{"-D"}, args...)
					cmd := exec.Command("iptables", deleteArgs...)
					if err := cmd.Run(); err == nil {
						logger.Printf("KERNEL UNBLOCK: purged leftover rule -> %s\n", rule)
					}
				}
			}
		}
	}

	runCommand("conntrack", "-D", "-s", ip)

	ignoreFile := "/etc/fail2ban/jail.d/proxyshield-ignore.conf"
	content := ""
	if data, err := os.ReadFile(ignoreFile); err == nil {
		content = string(data)
	} else {
		content = "[proxyshield]\nignoreip = 127.0.0.1/8\n"
	}
	if !strings.Contains(content, ip) {
		re := regexp.MustCompile(`(?m)^(ignoreip\s*=\s*[^\n]*)`)
		if re.MatchString(content) {
			content = re.ReplaceAllString(content, "${1} "+ip)
		} else {
			content = strings.TrimRight(content, "\n") + "\nignoreip = 127.0.0.1/8 " + ip + "\n"
		}
		os.WriteFile(ignoreFile, []byte(content), 0644)
	}

	runCommand("fail2ban-client", "unban", ip)
	runCommand("fail2ban-client", "set", "proxyshield", "unbanip", ip)
	runCommand("fail2ban-client", "set", "proxyshield", "addignoreip", ip)
}

// ---------------------------------------------------------------------------
// Auto-unban logic
// ---------------------------------------------------------------------------
func (ps *ProxyShield) scheduleAutoUnban(ip string) {
	ps.mu.Lock()
	autoSec := ps.autoUnbanSeconds
	banTs, ok := ps.blockedIPs[ip]
	if !ok {
		banTs = time.Now()
	}
	elapsed := time.Since(banTs).Seconds()
	remaining := float64(autoSec) - elapsed
	if remaining < 0 {
		remaining = 0
	}
	if oldTimer, exists := ps.unbanTimers[ip]; exists {
		oldTimer.Stop()
	}
	timer := time.AfterFunc(time.Duration(remaining)*time.Second, func() {
		ps.performAutoUnban(ip)
	})
	ps.unbanTimers[ip] = timer
	ps.mu.Unlock()
	logger.Printf("AUTO-UNBAN: Scheduled unban for %s in %.1f seconds.\n", ip, remaining)
}

func (ps *ProxyShield) performAutoUnban(ip string) {
	logger.Printf("AUTO-UNBAN: Timer fired for %s. Removing all blocks.\n", ip)
	ps.removeKernelDrop(ip)
	ps.mu.Lock()
	delete(ps.blockedIPs, ip)
	delete(ps.rateTracker, ip)
	delete(ps.pendingReverify, ip)
	delete(ps.unbanTimers, ip)
	ps.mu.Unlock()
	currentBanned := ps.loadBlocklist()
	if _, exists := currentBanned[ip]; exists {
		delete(currentBanned, ip)
		ps.saveBlocklist(currentBanned)
	}
}

// ---------------------------------------------------------------------------
// Linux dependency check
// ---------------------------------------------------------------------------
func checkLinuxDependencies() {
	fmt.Println("[→] Scanning host infrastructure for Linux network security packages...")
	pkgMgr := ""
	if _, err := exec.LookPath("apt-get"); err == nil {
		pkgMgr = "apt"
	} else if _, err := exec.LookPath("dnf"); err == nil {
		pkgMgr = "dnf"
	} else if _, err := exec.LookPath("yum"); err == nil {
		pkgMgr = "yum"
	}
	if pkgMgr == "" {
		fmt.Println("    [!] Warning: Standard Linux package manager not spotted. Skipping OS automated installs.")
		return
	}
	if _, err := exec.LookPath("iptables"); err != nil {
		if pkgMgr == "apt" {
			runCommand("apt-get", "update")
		}
		runCommand(pkgMgr, "install", "-y", "iptables")
		fmt.Println("    [✓] iptables installed.")
	}
	if _, err := exec.LookPath("fail2ban-client"); err != nil {
		if pkgMgr == "apt" {
			runCommand("apt-get", "update")
		}
		runCommand(pkgMgr, "install", "-y", "fail2ban")
		fmt.Println("    [✓] fail2ban installed.")
	}
	filterPath := "/etc/fail2ban/filter.d/proxyshield.conf"
	filterContent := `[Definition]
failregex = \[WARNING\] RATE LIMIT: <HOST> soft-throttled\.
            \[CRITICAL\] L7 MALICIOUS SCOUT: <HOST> .*\.
ignoreregex =
`
	jailPath := "/etc/fail2ban/jail.d/proxyshield.conf"
	jailContent := "[proxyshield]\nenabled = true\nport = http,https\nfilter = proxyshield\nlogpath = /var/log/proxyshield.log\nmaxretry = 3\nfindtime = 60\nbantime = 86400\n"

	os.MkdirAll("/etc/fail2ban/filter.d", 0755)
	os.WriteFile(filterPath, []byte(filterContent), 0644)
	os.MkdirAll("/etc/fail2ban/jail.d", 0755)
	os.WriteFile(jailPath, []byte(jailContent), 0644)

	if _, err := exec.LookPath("systemctl"); err == nil {
		runCommand("systemctl", "enable", "fail2ban")
		runCommand("systemctl", "restart", "fail2ban")
	} else {
		runCommand("service", "fail2ban", "restart")
	}
}

// ---------------------------------------------------------------------------
// Helper: extract client IP
// ---------------------------------------------------------------------------
func getClientIP(r *http.Request) string {
	host, _, err := net.SplitHostPort(r.RemoteAddr)
	if err != nil {
		return r.RemoteAddr
	}
	return host
}

// ---------------------------------------------------------------------------
// Load embedded HTML templates
// ---------------------------------------------------------------------------
func loadTemplate(name string) string {
	data, err := templateFS.ReadFile("templates/" + name)
	if err != nil {
		logger.Fatalf("Failed to read embedded template %s: %v", name, err)
		return ""
	}
	return string(data)
}

func verificationScreenHTML() string {
	return loadTemplate("verify.html")
}

func dashboardHTML() string {
	return loadTemplate("dashboard.html")
}

// ---------------------------------------------------------------------------
// Main proxy handler
// ---------------------------------------------------------------------------
type proxyHandler struct {
	shield *ProxyShield
	proxy  *httputil.ReverseProxy
}

func newProxyHandler(shield *ProxyShield) *proxyHandler {
	target, _ := url.Parse(targetURL)
	proxy := httputil.NewSingleHostReverseProxy(target)
	originalDirector := proxy.Director
	proxy.Director = func(req *http.Request) {
		originalDirector(req)
		clientIP := getClientIP(req)
		req.Header.Set("X-Forwarded-For", clientIP)
		req.Header.Set("X-Forwarded-Proto", req.URL.Scheme)
		req.Header.Set("X-Forwarded-Host", req.Host)
		req.Host = target.Host
	}
	return &proxyHandler{shield: shield, proxy: proxy}
}

// ---------------------------------------------------------------------------
// logTraffic – new helper to log traffic with status code
// ---------------------------------------------------------------------------
func (h *proxyHandler) logTraffic(ip, path, ua string, statusCode int, ts time.Time) {
	h.shield.mu.Lock()
	defer h.shield.mu.Unlock()

	entry := TrafficLogEntry{
		IP:         ip,
		Timestamp:  ts,
		Path:       path,
		UserAgent:  ua,
		StatusCode: statusCode,
		Location:   nil,
	}

	// Get location from cache or fetch
	if loc, ok := h.shield.ipLocationCache[ip]; ok {
		entry.Location = loc
	} else {
		loc := fetchGeoLocation(ip)
		h.shield.ipLocationCache[ip] = loc
		entry.Location = loc
	}

	if len(h.shield.trafficLogs) >= maxTrafficLogs {
		h.shield.trafficLogs = h.shield.trafficLogs[1:]
	}
	h.shield.trafficLogs = append(h.shield.trafficLogs, entry)
}

// ---------------------------------------------------------------------------
// ServeHTTP – refactored to log after status is known
// ---------------------------------------------------------------------------
func (h *proxyHandler) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	clientIP := getClientIP(r)
	isHTTPS := r.TLS != nil
	now := time.Now()
	path := r.URL.RequestURI()
	ua := r.UserAgent()

	// ---- Check if already banned ----
	h.shield.mu.Lock()
	if _, banned := h.shield.blockedIPs[clientIP]; banned {
		h.shield.mu.Unlock()
		status := http.StatusForbidden
		h.logTraffic(clientIP, path, ua, status, now)
		http.Error(w, "Access Denied. Permanently Dropped.", status)
		return
	}
	h.shield.mu.Unlock()

	// ---- Rate limiting ----
	h.shield.mu.Lock()
	history := h.shield.rateTracker[clientIP]
	cutoff := now.Add(-rateLimitWindow * time.Second)
	var filtered []time.Time
	for _, ts := range history {
		if ts.After(cutoff) {
			filtered = append(filtered, ts)
		}
	}
	filtered = append(filtered, now)
	h.shield.rateTracker[clientIP] = filtered
	reqCount := len(filtered)
	h.shield.mu.Unlock()

	if reqCount > ddosBanThreshold {
		logger.Printf("DDoS SPIKE DETECTED: %s executed %d requests.\n", clientIP, reqCount)
		h.banIP(clientIP, now)
		status := http.StatusForbidden
		h.logTraffic(clientIP, path, ua, status, now)
		http.Error(w, "DDoS Signature detected.", status)
		return
	}
	if reqCount > maxReqPerWindow {
		logger.Printf("RATE LIMIT: %s soft-throttled.\n", clientIP)
		status := http.StatusTooManyRequests
		h.logTraffic(clientIP, path, ua, status, now)
		http.Error(w, "Too many requests.", status)
		return
	}

	// ---- Content length check ----
	if r.ContentLength > maxContentLength {
		logger.Printf("L7 MALICIOUS SCOUT: %s oversized content-length: %d bytes.\n", clientIP, r.ContentLength)
		h.banIP(clientIP, now)
		status := http.StatusRequestEntityTooLarge
		h.logTraffic(clientIP, path, ua, status, now)
		http.Error(w, "Payload Too Large.", status)
		return
	}

	// ---- User‑Agent WAF ----
	if uaRegex.MatchString(ua) {
		logger.Printf("L7 MALICIOUS SCOUT: %s bad user-agent: %s.\n", clientIP, ua)
		h.banIP(clientIP, now)
		status := http.StatusForbidden
		h.logTraffic(clientIP, path, ua, status, now)
		http.Error(w, "Malicious tool flagged.", status)
		return
	}

	// ---- Path/Query WAF ----
	query := r.URL.RawQuery
	if wafRegex.MatchString(path) || wafRegex.MatchString(query) {
		logger.Printf("L7 MALICIOUS SCOUT: %s exploit in path/query.\n", clientIP)
		h.banIP(clientIP, now)
		status := http.StatusForbidden
		h.logTraffic(clientIP, path, ua, status, now)
		http.Error(w, "Exploit payload flagged.", status)
		return
	}

	// ---- Body WAF ----
	var bodyBytes []byte
	if r.Body != nil {
		bodyBytes, _ = io.ReadAll(r.Body)
		r.Body.Close()
		r.Body = io.NopCloser(bytes.NewBuffer(bodyBytes))
		if len(bodyBytes) > 0 && wafRegex.MatchString(string(bodyBytes)) {
			logger.Printf("L7 MALICIOUS SCOUT: %s exploit in POST body.\n", clientIP)
			h.banIP(clientIP, now)
			status := http.StatusForbidden
			h.logTraffic(clientIP, path, ua, status, now)
			http.Error(w, "Exploit payload flagged.", status)
			return
		}
	}

	// ---- /verify-ip-session endpoint ----
	if path == "/verify-ip-session" {
		h.shield.mu.Lock()
		if _, pending := h.shield.pendingReverify[clientIP]; pending {
			delete(h.shield.pendingReverify, clientIP)
			logger.Printf("REAUTH: %s cleared from pending reverification.\n", clientIP)
		}
		h.shield.mu.Unlock()
		http.SetCookie(w, &http.Cookie{
			Name:     "ip_check_passed",
			Value:    "true",
			MaxAge:   1800,
			HttpOnly: true,
			Secure:   isHTTPS,
			SameSite: http.SameSiteLaxMode,
			Path:     "/",
		})
		w.Header().Set("Content-Type", "application/json")
		status := http.StatusOK
		h.logTraffic(clientIP, path, ua, status, now)
		w.Write([]byte(`{"status":"verified"}`))
		return
	}

	// ---- Pending reverification check ----
	h.shield.mu.RLock()
	_, pending := h.shield.pendingReverify[clientIP]
	h.shield.mu.RUnlock()
	if pending {
		logger.Printf("REAUTH: Forcing security check for unbanned IP %s\n", clientIP)
		w.Header().Set("Content-Type", "text/html")
		status := http.StatusOK
		h.logTraffic(clientIP, path, ua, status, now)
		w.WriteHeader(status)
		w.Write([]byte(verificationScreenHTML()))
		return
	}

	// ---- Check for cookie (only for GET HTML) ----
	if r.Method == http.MethodGet {
		accept := r.Header.Get("Accept")
		if strings.Contains(accept, "text/html") {
			cookie, _ := r.Cookie("ip_check_passed")
			if cookie == nil || cookie.Value != "true" {
				w.Header().Set("Content-Type", "text/html")
				status := http.StatusOK
				h.logTraffic(clientIP, path, ua, status, now)
				w.WriteHeader(status)
				w.Write([]byte(verificationScreenHTML()))
				return
			}
		}
	}

	// ---- Proxy the request and capture the status code ----
	recorder := &statusRecorder{ResponseWriter: w, statusCode: http.StatusOK}
	h.proxy.ServeHTTP(recorder, r)
	statusCode := recorder.statusCode

	// Log the entry with the real status code
	h.logTraffic(clientIP, path, ua, statusCode, now)
}

func (h *proxyHandler) banIP(ip string, now time.Time) {
	h.shield.mu.Lock()
	h.shield.blockedIPs[ip] = now
	delete(h.shield.rateTracker, ip)
	h.shield.mu.Unlock()

	h.shield.enforceKernelDrop(ip)
	current := h.shield.loadBlocklist()
	current[ip] = now
	h.shield.saveBlocklist(current)
	h.shield.scheduleAutoUnban(ip)
}

// ---------------------------------------------------------------------------
// Management API handlers
// ---------------------------------------------------------------------------
type managementHandler struct {
	shield *ProxyShield
}

func (mh *managementHandler) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	switch r.URL.Path {
	case "/":
		mh.handleDashboard(w, r)
	case "/banned_info":
		mh.handleBannedInfo(w, r)
	case "/set_auto_unban":
		mh.handleSetAutoUnban(w, r)
	case "/unblock":
		mh.handleUnblock(w, r)
	case "/blocked":
		mh.handleListBlocked(w, r)
	case "/traffic_logs":
		mh.handleTrafficLogs(w, r)
	case "/traffic_stats":
		mh.handleTrafficStats(w, r)
	case "/banned_logs":
		mh.handleBannedLogs(w, r)
	case "/clear_logs":
		mh.handleClearLogs(w, r)
	default:
		http.NotFound(w, r)
	}
}

func (mh *managementHandler) handleDashboard(w http.ResponseWriter, r *http.Request) {
	w.Header().Set("Content-Type", "text/html")
	w.Write([]byte(dashboardHTML()))
}

type BannedInfoResponse struct {
	Banned           []BannedEntry `json:"banned"`
	AutoUnbanSeconds int           `json:"auto_unban_seconds"`
}
type BannedEntry struct {
	IP           string   `json:"ip"`
	BanTimestamp float64  `json:"ban_timestamp"`
	RequestCount int      `json:"request_count"`
	Paths        []string `json:"paths"`
}

func (mh *managementHandler) handleBannedInfo(w http.ResponseWriter, r *http.Request) {
	mh.shield.mu.RLock()
	defer mh.shield.mu.RUnlock()

	ipRequests := make(map[string]int)
	ipPaths := make(map[string]map[string]bool)
	for _, log := range mh.shield.trafficLogs {
		ipRequests[log.IP]++
		if ipPaths[log.IP] == nil {
			ipPaths[log.IP] = make(map[string]bool)
		}
		ipPaths[log.IP][log.Path] = true
	}

	var entries []BannedEntry
	for ip, ts := range mh.shield.blockedIPs {
		paths := make([]string, 0, len(ipPaths[ip]))
		for p := range ipPaths[ip] {
			paths = append(paths, p)
		}
		entries = append(entries, BannedEntry{
			IP:           ip,
			BanTimestamp: float64(ts.Unix()),
			RequestCount: ipRequests[ip],
			Paths:        paths,
		})
	}
	resp := BannedInfoResponse{Banned: entries, AutoUnbanSeconds: mh.shield.autoUnbanSeconds}
	json.NewEncoder(w).Encode(resp)
}

func (mh *managementHandler) handleSetAutoUnban(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	secsStr := r.URL.Query().Get("seconds")
	secs, err := strconv.Atoi(secsStr)
	if err != nil || secs < 1 {
		http.Error(w, "Seconds must be a positive integer.", http.StatusBadRequest)
		return
	}
	mh.shield.mu.Lock()
	mh.shield.autoUnbanSeconds = secs
	mh.shield.mu.Unlock()
	logger.Printf("Auto-unban timer updated to %d seconds.\n", secs)
	fmt.Fprintf(w, `{"status":"success","new_auto_unban":%d}`, secs)
}

func (mh *managementHandler) handleUnblock(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	ip := r.URL.Query().Get("ip")
	if !regexp.MustCompile(`^\d{1,3}\.\d{1,3}\.\d{1,3}\.\d{1,3}$`).MatchString(ip) {
		http.Error(w, "Malformed address parameter.", http.StatusBadRequest)
		return
	}
	stateAltered := false
	mh.shield.mu.Lock()
	if _, ok := mh.shield.blockedIPs[ip]; ok {
		delete(mh.shield.blockedIPs, ip)
		stateAltered = true
	}
	delete(mh.shield.rateTracker, ip)
	if timer, ok := mh.shield.unbanTimers[ip]; ok {
		timer.Stop()
		delete(mh.shield.unbanTimers, ip)
	}
	mh.shield.mu.Unlock()
	mh.shield.removeKernelDrop(ip)
	current := mh.shield.loadBlocklist()
	if _, exists := current[ip]; exists {
		delete(current, ip)
		mh.shield.saveBlocklist(current)
		stateAltered = true
	}
	mh.shield.mu.Lock()
	mh.shield.pendingReverify[ip] = true
	mh.shield.mu.Unlock()
	logger.Printf("REAUTH: %s added to pending reverification queue.\n", ip)
	if stateAltered {
		fmt.Fprintf(w, `{"status":"success","message":"Target address %s successfully purged and will require re-verification."}`, ip)
	} else {
		fmt.Fprintf(w, `{"status":"info","message":"IP %s wasn't present in any block list."}`, ip)
	}
}

func (mh *managementHandler) handleListBlocked(w http.ResponseWriter, r *http.Request) {
	mh.shield.mu.RLock()
	defer mh.shield.mu.RUnlock()
	ips := make([]string, 0, len(mh.shield.blockedIPs))
	for ip := range mh.shield.blockedIPs {
		ips = append(ips, ip)
	}
	json.NewEncoder(w).Encode(map[string][]string{"blocked_ips": ips})
}

// handleTrafficLogs – unchanged, but now includes status_code in JSON
func (mh *managementHandler) handleTrafficLogs(w http.ResponseWriter, r *http.Request) {
	limit := maxAPILogReturn
	if l := r.URL.Query().Get("limit"); l != "" {
		if n, err := strconv.Atoi(l); err == nil && n > 0 && n <= 500 {
			limit = n
		}
	}
	mh.shield.mu.RLock()
	logs := make([]TrafficLogEntry, 0)
	start := len(mh.shield.trafficLogs) - limit
	if start < 0 {
		start = 0
	}
	for i := start; i < len(mh.shield.trafficLogs); i++ {
		logs = append(logs, mh.shield.trafficLogs[i])
	}
	mh.shield.mu.RUnlock()

	for i := range logs {
		if logs[i].Location == nil {
			ip := logs[i].IP
			mh.shield.mu.Lock()
			if loc, ok := mh.shield.ipLocationCache[ip]; ok {
				logs[i].Location = loc
			} else {
				loc := fetchGeoLocation(ip)
				mh.shield.ipLocationCache[ip] = loc
				logs[i].Location = loc
			}
			mh.shield.mu.Unlock()
		}
	}

	json.NewEncoder(w).Encode(logs)
}

func (mh *managementHandler) handleTrafficStats(w http.ResponseWriter, r *http.Request) {
	now := time.Now()
	days := make([]struct {
		Date  string `json:"date"`
		Label string `json:"label"`
		Count int    `json:"count"`
	}, 7)
	for i := 6; i >= 0; i-- {
		date := now.AddDate(0, 0, -i).Truncate(24 * time.Hour)
		days[6-i].Date = date.Format("2006-01-02")
		days[6-i].Label = date.Format("Mon")
	}

	mh.shield.mu.RLock()
	for _, log := range mh.shield.trafficLogs {
		logDate := log.Timestamp.Truncate(24 * time.Hour)
		for i := range days {
			if days[i].Date == logDate.Format("2006-01-02") {
				days[i].Count++
				break
			}
		}
	}
	mh.shield.mu.RUnlock()

	json.NewEncoder(w).Encode(days)
}

func (mh *managementHandler) handleBannedLogs(w http.ResponseWriter, r *http.Request) {
	ip := r.URL.Query().Get("ip")
	if ip == "" {
		http.Error(w, "Missing ip parameter", http.StatusBadRequest)
		return
	}

	mh.shield.mu.RLock()
	defer mh.shield.mu.RUnlock()

	type LogEntry struct {
		Timestamp time.Time `json:"timestamp"`
		Path      string    `json:"path"`
		UserAgent string    `json:"user_agent"`
	}
	logs := make([]LogEntry, 0)
	for _, entry := range mh.shield.trafficLogs {
		if entry.IP == ip {
			logs = append(logs, LogEntry{
				Timestamp: entry.Timestamp,
				Path:      entry.Path,
				UserAgent: entry.UserAgent,
			})
		}
	}

	json.NewEncoder(w).Encode(logs)
}

func (mh *managementHandler) handleClearLogs(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "Method not allowed", http.StatusMethodNotAllowed)
		return
	}
	mh.shield.mu.Lock()
	mh.shield.trafficLogs = make([]TrafficLogEntry, 0, maxTrafficLogs)
	mh.shield.ipLocationCache = make(map[string]*GeoLocation)
	mh.shield.mu.Unlock()
	logger.Println("Traffic logs cleared.")
	json.NewEncoder(w).Encode(map[string]string{"status": "ok"})
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------
func main() {
	if os.Geteuid() != 0 {
		fmt.Println("\n[✗] CRITICAL ACCESS DENIED: Root execution required (sudo).\n")
		os.Exit(1)
	}
	exec.Command("fuser", "-k", "80/tcp").Run()
	fmt.Println("\n=======================================================")
	fmt.Println("        PROXYSHIELD SECURITY CORE INITIALIZATION")
	fmt.Println("=======================================================")
	initLogging()
	initRegexes()
	checkLinuxDependencies()

	shield := NewProxyShield()
	persistent := shield.loadBlocklist()
	fmt.Printf("Loaded %d IP(s) from persistent blocklist.\n", len(persistent))

	for ip, ts := range persistent {
		if float64(shield.autoUnbanSeconds)-time.Since(ts).Seconds() > 0 {
			shield.blockedIPs[ip] = ts
			shield.enforceKernelDrop(ip)
		} else {
			delete(persistent, ip)
		}
	}
	shield.saveBlocklist(persistent)
	for ip := range persistent {
		shield.scheduleAutoUnban(ip)
	}

	proxyH := newProxyHandler(shield)
	mgmtH := &managementHandler{shield: shield}

	go func() { http.ListenAndServe(":80", proxyH) }()
	go func() {
		if _, err := os.Stat(sslCertFile); err == nil {
			if _, err := os.Stat(sslKeyFile); err == nil {
				server := &http.Server{
					Addr:    ":443",
					Handler: proxyH,
					TLSConfig: &tls.Config{MinVersion: tls.VersionTLS12},
				}
				server.ListenAndServeTLS(sslCertFile, sslKeyFile)
			}
		}
	}()
	go func() {
		mux := http.NewServeMux()
		mux.Handle("/", mgmtH)
		http.ListenAndServe(fmt.Sprintf(":%d", managementPort), mux)
	}()

	fmt.Println("=======================================================\n")
	select {}
}