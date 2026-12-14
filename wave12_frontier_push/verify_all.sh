#!/usr/bin/env bash
# Antigravity Wave 12 -- Erdős Problem #677 Master Verification Gate
# Author: Ethan Cheung (@Ethan-prog-netizen)
# Policy: 100% unconditional mathematics only; strictly relative paths; zero warnings.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

TMP_BIN_DIR="$(mktemp -d)"
cleanup() {
  rm -rf "$TMP_BIN_DIR"
}
trap cleanup EXIT

echo "========================================================================"
echo "  ANTIGRAVITY WAVE 12 -- ERDŐS #677 MASTER VERIFICATION SUITE"
echo "  Author: Ethan Cheung (@Ethan-prog-netizen)"
echo "========================================================================"

echo ""
echo "[GATE 1/6] Toolchain & Manifest Integrity..."
TC="$(tr -d '[:space:]' < lean-toolchain)"
if [[ "$TC" != "leanprover/lean4:v4.14.0" ]]; then
  echo "FAIL: unexpected lean-toolchain: $TC" >&2
  exit 1
fi
sha256sum -c --quiet SHA256SUMS
echo "  PASS: lean-toolchain = $TC; SHA256SUMS 100% verified."

echo ""
echo "[GATE 2/6] Quarantine & Zero-Hardcoded-Path Audit..."
PAT_Q="conditional""_plugins|openai""/math|ABC""\\.Effective|\\bABC\\b|\\bGRH\\b"
PAT_P="/home""/|/Users""/"
if grep -rnE "$PAT_Q" --exclude="SHA256SUMS" --exclude="verify_all.sh" . ; then
  echo "FAIL: quarantined token detected!" >&2
  exit 1
fi
if grep -rnE "$PAT_P" --exclude="SHA256SUMS" --exclude="verify_all.sh" . ; then
  echo "FAIL: hardcoded machine path detected!" >&2
  exit 1
fi
echo "  PASS: 0 quarantined tokens, 0 hardcoded machine paths."

echo ""
echo "[GATE 3/6] Pure Init-Only Lean 4.14.0 Compilation (-DwarningAsError=true) & Axiom Audit..."
for lf in lean/Zone1Wave12Record.lean lean/Zone23SeamPush.lean lean/Zone4K10AndUnrestrictedK7.lean; do
  echo "  Checking $lf ..."
  if grep -qE "^[[:space:]]*import[[:space:]]|sorry|native_decide|^[[:space:]]*axiom[[:space:]]" "$lf"; then
    echo "FAIL: forbidden import/sorry/axiom/native_decide in $lf" >&2
    exit 1
  fi
  python3 - "$lf" <<'PYEOF'
import os, re, subprocess, sys
lf = sys.argv[1]
base = os.path.splitext(os.path.basename(lf))[0]
log_path = os.path.join("logs", f"{base}.axioms.log")
with open(lf) as f:
    src = f.read()
ns_m = re.search(r"^namespace\s+([A-Za-z0-9_]+)", src, re.M)
assert ns_m, f"No namespace found in {lf}"
ns = ns_m.group(1)
thms = re.findall(r"^theorem\s+([A-Za-z0-9_]+)", src, re.M)
assert len(thms) > 0, f"No public theorems found in {lf}"
code = src + "\n" + "\n".join(f"#print axioms {ns}.{t}" for t in thms) + "\n"
res = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=code, text=True, capture_output=True)
if res.returncode != 0:
    print(res.stderr, file=sys.stderr)
    sys.exit(res.returncode)
with open(log_path) as f:
    expected = f.read()
assert res.stdout == expected, f"Axiom log mismatch for {lf} vs {log_path}"
n_empty = 0
n_propext = 0
for line in res.stdout.splitlines():
    if "does not depend on any axioms" in line:
        n_empty += 1
    elif "depends on axioms: [propext]" in line:
        n_propext += 1
    elif "depends on axioms:" in line:
        print(f"FAIL: disallowed axiom in {lf}: {line}", file=sys.stderr)
        sys.exit(1)
assert n_empty + n_propext == len(thms), f"Count mismatch in {lf}: {n_empty}+{n_propext} != {len(thms)}"
print(f"    PASS: {lf} ({len(thms)} public theorems: []={n_empty}, [propext]={n_propext}, 0 warnings, log exact match)")
PYEOF
done

echo ""
echo "[GATE 4/6] C++20 Zero-Warning Compilation (-Wall -Wextra -Werror) & Execution..."
g++ -O3 -std=c++20 -Wall -Wextra -Werror track2_seam/lowk_collision_check.cpp -o "$TMP_BIN_DIR/lowk_collision_check"
"$TMP_BIN_DIR/lowk_collision_check" | tail -n 6
g++ -O3 -std=c++20 -Wall -Wextra -Werror track3_zone4/k7_collision_sieve.cpp -o "$TMP_BIN_DIR/k7_collision_sieve"
"$TMP_BIN_DIR/k7_collision_sieve"

echo ""
echo "[GATE 5/6] Track 1 (Zone 1) & Track 2 (Zone 2-3 Seam) 120-Digit Verification..."
python3 track1_zone1/zone1_wave12_opt.py > "$TMP_BIN_DIR/t1a.out"
tail -n 14 "$TMP_BIN_DIR/t1a.out"
python3 track1_zone1/engine2c_s9_probe.py > "$TMP_BIN_DIR/t1b.out"
tail -n 12 "$TMP_BIN_DIR/t1b.out"
python3 track2_seam/zone2_r2_push.py > "$TMP_BIN_DIR/t2a.out"
tail -n 12 "$TMP_BIN_DIR/t2a.out"
python3 track2_seam/zone3_full_graph_rigidity.py > "$TMP_BIN_DIR/t2b.out"
tail -n 12 "$TMP_BIN_DIR/t2b.out"

echo ""
echo "[GATE 6/6] Track 3 (Zone 4: k=10 Galois Wall via Live PARI/GP + Unrestricted k=7)..."
python3 track3_zone4/k10_galois_wall.py > "$TMP_BIN_DIR/t3a.out"
tail -n 14 "$TMP_BIN_DIR/t3a.out"
python3 track3_zone4/k7_unrestricted_attack.py > "$TMP_BIN_DIR/t3b.out"
tail -n 14 "$TMP_BIN_DIR/t3b.out"

echo ""
echo "========================================================================"
echo "  ALL 6/6 WAVE 12 VERIFICATION GATES PASSED (0 WARNINGS, 0 ERRORS)!"
echo "========================================================================"
