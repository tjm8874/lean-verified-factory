# CI Supply-Chain, Git Subprocess & OS Sandbox Pitfalls

## 1. GitHub Actions Supply-Chain & Clean Runners
- **40-char Commit SHA Pinning**: Pin every `uses: owner/action@<40-hex-sha> # vX.Y.Z` (enforce via Gate 0 regex). Never use outdated `actions/setup-go@v5` for modern Go toolchains (falls back to retired `storage.googleapis.com/golang` -> HTTP `403`); use `setup-go@v7+`.
- **Verified Toolchains**: Never pipe `elan-init.sh` or installers directly to `sh`; download a versioned release archive and verify `sha256sum -c` first.
- **Clean Runner Git & Python**: Fresh Ubuntu runners have no `~/.gitconfig` and no third-party `pip` packages. Always pass `-c user.name=... -c user.email=...` in test `git commit` calls, and write CI gate/E2E scripts using Python 3 stdlib + preinstalled `go`/`node`.

## 2. Safe Git Subprocess Hardening
- Pass `--no-ext-diff` directly to `git diff` subcommands (`git diff --no-ext-diff --binary base..head`); do **not** pass `-c diff.external=` (empty string causes `git diff` to attempt spawning `""` and exit `128`).
- Isolate worktree snapshot capture with a temporary `GIT_INDEX_FILE` and `core.hooksPath=/dev/null`, and restore snapshots via NUL-delimited `git ls-tree -r -z` inside `os.OpenRoot` followed by post-rewind tree-SHA verification.

## 3. macOS Apple Silicon Seatbelt (`sandbox-exec` SBPL)
- `(regex ...)` in SBPL accepts **one regex literal per clause**: write `(regex #"a") (regex #"b")`, never `(regex #"a" #"b")`.
- Under `(deny default)`, Apple Silicon `dyld` requires `(literal "/")` and `(literal "/private")` in `(allow file-read* ...)` alongside `/bin`, `/usr`, `/System`, `/Library`, and `/dev/null` to launch `/bin/sh` without `SIGABRT` (`134`).
- Use an explicit `(allow mach-lookup ...)` allowlist excluding `com.apple.mDNSResponder*` and `com.apple.SecurityServer` (`securityd`) to prevent DNS/Keychain exfiltration under network blackout.

## 4. Go `net/netip` IPv4-in-IPv6 SSRF Filtering
- `net.ParseIP(ipv4Str)` returns a 16-byte IPv4-mapped IPv6 slice (`::ffff:<ipv4>`), so `netip.AddrFromSlice` yields an IPv6 address that skips IPv4 CIDR checks (RFC 1918 private, loopback, and link-local prefixes). Always normalize with `addr = addr.WithZone("").Unmap()` before matching RFC 6890 blocked prefixes, and dial the resolved literal IP directly via a custom `DialContext` to defeat DNS-rebinding TOCTOU.
