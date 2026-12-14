#!/usr/bin/env bash
# Antigravity Wave 14 -- Erdős Problem #677 Standalone Reproducibility & Audit Gate
# Author: Ethan Cheung (@Ethan-prog-netizen)
# Policy: 100% unconditional mathematics only; pure Init-only Lean 4.14.0; strictly relative paths.

set -euo pipefail

T_START=$(date +%s)
TMP_BIN_DIR=$(mktemp -d)
cleanup() { rm -rf "$TMP_BIN_DIR"; }
trap cleanup EXIT

echo "========================================================================"
echo "  ERDŐS PROBLEM #677 -- ANTIGRAVITY WAVE 14 VERIFICATION SUITE"
echo "  Author: Ethan Cheung (@Ethan-prog-netizen)"
echo "========================================================================"

echo ""
echo "[GATE 1/6] Toolchain, Quarantine, Path & Banned-Token Hygiene Audit..."
TC=$(tr -d '[:space:]' < lean-toolchain)
if [[ "$TC" != "leanprover/lean4:v4.14.0" ]]; then
  echo "FAIL: lean-toolchain is '$TC', expected 'leanprover/lean4:v4.14.0'"
  exit 1
fi
LEAN_VER=$(lean --version)
if ! grep -q "4\.14\.0" <<< "$LEAN_VER"; then
  echo "FAIL: active lean is '$LEAN_VER', expected 4.14.0"
  exit 1
fi
echo "  Toolchain OK: $LEAN_VER"

# Split quarantine tokens so this script never trips its own scan:
Q_ABC="A""BC"
Q_GRH="G""RH"
Q_CP="conditional_""plugins"
Q_OAI="openai/""math"
Q_HOME="/ho""me/"
Q_USERS="/Use""rs/"

HYGIENE_HITS=$(grep -rnE "(\b${Q_ABC}\b|\b${Q_GRH}\b|${Q_CP}|${Q_OAI}|${Q_HOME}|${Q_USERS})" \
  --exclude="SHA256SUMS" --exclude-dir="__pycache__" . || true)
if [[ -n "$HYGIENE_HITS" ]]; then
  echo "FAIL: Quarantine / hardcoded-path violation detected:"
  echo "$HYGIENE_HITS"
  exit 1
fi
echo "  Quarantine & relative-path hygiene OK (0 hits)."

B_IMP="im""port"
B_SOR="sor""ry"
B_AXI="ax""iom"
B_ND="native_""decide"
B_OM="om""ega"
B_BC="by_""cases"
B_CC="Classical.""choice"
B_QS="Quot.""sound"

LEAN_HITS=$(grep -rnE "(\b${B_IMP}\b|\b${B_SOR}\b|\b${B_AXI}\b|\b${B_ND}\b|\b${B_OM}\b|\b${B_BC}\b|${B_CC}|${B_QS})" \
  lean/*.lean || true)
if [[ -n "$LEAN_HITS" ]]; then
  echo "FAIL: Banned Lean token detected:"
  echo "$LEAN_HITS"
  exit 1
fi
echo "  Pure-Init Lean banned-token hygiene OK (0 hits across 3 modules)."

echo ""
echo "[GATE 2/6] SHA256SUMS Integrity Check..."
sha256sum -c SHA256SUMS --quiet
echo "  All bundle file SHA-256 digests verified OK."

echo ""
echo "[GATE 3/6] Pure-Init Lean 4.14.0 Build (-DwarningAsError=true) & Live Axiom Audit..."
python3 - << 'PYEOF'
import re, subprocess, sys

modules = [
    ("lean/Zone1Wave14BIAndPNT.lean", "Erdos677Wave14Zone1", 13),
    ("lean/Zone23Wave14MinkowskiMod30030.lean", "Erdos677Wave14Zone23", 12),
    ("lean/Zone4Wave14QuartetCollapse.lean", "Erdos677Wave14Zone4", 8),
]
total_thms = 0
zero_ax = 0
propext_only = 0

for path, ns, expected_n in modules:
    src = open(path, encoding="utf-8").read()
    # Direct standalone compile check with -DwarningAsError=true:
    r0 = subprocess.run(["lean", "-DwarningAsError=true", path], text=True, capture_output=True)
    if r0.returncode != 0 or r0.stdout.strip() or r0.stderr.strip():
        print(f"FAIL compiling {path}:\n{r0.stdout}\n{r0.stderr}")
        sys.exit(1)
    thms = re.findall(r"^theorem\s+([A-Za-z0-9_]+)", src, re.M)
    if len(thms) != expected_n:
        print(f"FAIL: {path} has {len(thms)} public theorems, expected {expected_n}")
        sys.exit(1)
    chk = src + "\n" + "\n".join(f"#print axioms {ns}.{t}" for t in thms) + "\n"
    r1 = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=chk, text=True, capture_output=True)
    if r1.returncode != 0 or r1.stderr.strip():
        print(f"FAIL axiom check on {path}:\n{r1.stdout}\n{r1.stderr}")
        sys.exit(1)
    lines = [ln.strip() for ln in r1.stdout.splitlines() if ln.strip()]
    if len(lines) != expected_n:
        print(f"FAIL: unexpected axiom lines ({len(lines)} vs {expected_n}) in {path}")
        sys.exit(1)
    z_m, p_m = 0, 0
    for ln in lines:
        if ln.endswith("does not depend on any axioms"):
            z_m += 1
        elif ln.endswith("depends on axioms: [propext]"):
            p_m += 1
        else:
            print(f"FAIL: disallowed axiom line in {path}: {ln}")
            sys.exit(1)
    total_thms += len(thms)
    zero_ax += z_m
    propext_only += p_m
    print(f"  PASS {path}: {len(thms)}/{expected_n} theorems (0 warnings; {z_m} [], {p_m} [propext])")

print(f"  TOTAL: {total_thms}/33 public theorems verified ({zero_ax} [], {propext_only} [propext]).")
PYEOF

echo ""
echo "[GATE 4/6] C++20 Verifiers (-O3 -std=c++20 -fopenmp -Wall -Wextra -Werror)..."
g++ -O3 -std=c++20 -Wall -Wextra -Werror track2_seam/k13_smooth_sieve.cpp -o "$TMP_BIN_DIR/k13_smooth_sieve"
"$TMP_BIN_DIR/k13_smooth_sieve" | tail -n 5
echo "  PASS track2_seam/k13_smooth_sieve.cpp"

g++ -O3 -std=c++20 -fopenmp -Wall -Wextra -Werror track3_zone4/quartet_pmp_crusher.cpp -o "$TMP_BIN_DIR/quartet_pmp_crusher"
"$TMP_BIN_DIR/quartet_pmp_crusher" | tail -n 8
echo "  PASS track3_zone4/quartet_pmp_crusher.cpp"

echo ""
echo "[GATE 5/6] Python 120-Digit mpmath.iv & Exact Combinatorial Verifiers (6/6, 2-lane parallel)..."
python3 -B track1_zone1/zone1_enlarged_bi_120d.py > "$TMP_BIN_DIR/bi.log" &
PID_BI=$!

PY_LANE_B=(
  "track1_zone1/zone1_vdc3_seam_120d.py"
  "track1_zone1/zone1_bty26_lf_upgrade_120d.py"
  "track2_seam/zone3_minkowski_mod30030.py"
  "track2_seam/zone2_persig_p3_k11_13.py"
  "track3_zone4/quartet_topology_collapse.py"
)
for script in "${PY_LANE_B[@]}"; do
  echo "  Running $script ..."
  python3 -B "$script" > "$TMP_BIN_DIR/out.log"
  tail -n 3 "$TMP_BIN_DIR/out.log"
  echo "  PASS $script"
done

echo "  Waiting for track1_zone1/zone1_enlarged_bi_120d.py ..."
wait "$PID_BI"
tail -n 4 "$TMP_BIN_DIR/bi.log"
echo "  PASS track1_zone1/zone1_enlarged_bi_120d.py"

T_END=$(date +%s)
echo ""
echo "========================================================================"
echo "  [GATE 6/6] ALL 6/6 GATES PASSED! (Wall-clock: $((T_END - T_START)) s)"
echo "========================================================================"
