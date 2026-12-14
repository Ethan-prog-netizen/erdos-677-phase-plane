#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT_DIR"

echo "========================================================================"
echo "  ERDŐS PROBLEM #677 — ANTIGRAVITY WAVE 10 (V16) VERIFICATION GATE"
echo "  Author: Ethan Cheung (@Ethan-prog-netizen)"
echo "========================================================================"
T_START=$(date +%s)

echo ""
echo "[1/7] SHA256SUMS integrity verification..."
sha256sum -c SHA256SUMS

echo ""
echo "[2/7] Hardcoded-path & unconditional quarantine audit..."
PAT_H="/ho""me/"
PAT_U="/Us""ers/"
PAT_C="conditional""_plugins"
PAT_O="openai""/math"
PAT_A="AB""C\\.Effective"
PAT_B="\\bAB""C\\b"
PAT_G="\\bGR""H\\b"
if grep -rnE "${PAT_H}|${PAT_U}|${PAT_C}|${PAT_O}|${PAT_A}|${PAT_B}|${PAT_G}" . ; then
  echo "FAIL: Forbidden path or quarantined string detected!" >&2
  exit 1
fi
echo "  PASS: Zero hardcoded machine paths and zero quarantined references."

echo ""
echo "[3/7] lean-toolchain verification..."
if [ ! -f lean-toolchain ]; then
  echo "FAIL: lean-toolchain missing!" >&2
  exit 1
fi
TC_VAL="$(tr -d ' \t\r\n' < lean-toolchain)"
if [ "$TC_VAL" != "leanprover/lean4:v4.14.0" ]; then
  echo "FAIL: Unexpected lean-toolchain: $TC_VAL" >&2
  exit 1
fi
echo "  PASS: lean-toolchain = $TC_VAL"

echo ""
echo "[4/7] Pure Init-only Lean 4.14.0 compilation & axiom audit on Erdos677GlobalMasterV16.lean..."
LEAN_BIN="$(command -v lean || echo "$HOME/.elan/bin/lean")"
LEAN_VER="$("$LEAN_BIN" --version)"
echo "  Using: $LEAN_VER"
case "$LEAN_VER" in
  *"4.14.0"*) ;;
  *) echo "FAIL: Expected Lean 4.14.0, got: $LEAN_VER" >&2; exit 1 ;;
esac

python3 -B - "$LEAN_BIN" lean/Erdos677GlobalMasterV16.lean logs/Erdos677GlobalMasterV16.axioms.log <<'PYEOF'
import re, subprocess, sys
lean_bin, path, log_path = sys.argv[1], sys.argv[2], sys.argv[3]
src = open(path, encoding="utf-8").read()
no_blk = re.sub(r"/-.*?-/", "", src, flags=re.S)
no_cmt = re.sub(r"--.*", "", no_blk)
for bad in ("import ", "sorry", "axiom ", "native_decide"):
    assert bad not in no_cmt, f"Forbidden token {bad!r} found in {path}"
thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", src, re.M)
assert len(thms) == 117, f"Expected 117 public theorems, got {len(thms)}"
chk = src + "\n" + "\n".join(f"#print axioms Erdos677GlobalMasterV16.{t}" for t in thms) + "\n"
res = subprocess.run([lean_bin, "-DwarningAsError=true", "--stdin"], input=chk, text=True, capture_output=True)
assert res.returncode == 0, res.stderr + res.stdout
assert res.stderr.strip() == "", f"Unexpected Lean stderr/warnings:\n{res.stderr}"
out = res.stdout
for forbidden in ("Classical.choice", "Quot.sound", "sorryAx", "ofReduceBool"):
    assert forbidden not in out, f"Forbidden axiom {forbidden} in {path}:\n{out}"
zero_ax = 0
propext_ax = 0
for line in out.strip().splitlines():
    if "does not depend on any axioms" in line:
        zero_ax += 1
    elif "depends on axioms:" in line:
        ax_part = line.split("depends on axioms:", 1)[1].strip()
        assert ax_part == "[propext]", f"Unexpected axiom set: {line}"
        propext_ax += 1
    else:
        raise AssertionError(f"Unexpected output line: {line}")
assert zero_ax + propext_ax == len(thms), f"Mismatch: {zero_ax}+{propext_ax} != {len(thms)}"
saved = open(log_path, encoding="utf-8").read()
assert out == saved, f"Live #print axioms output differs from {log_path}"
print(f"  PASS: {len(thms)}/{len(thms)} theorems in {path} ([]={zero_ax}, [propext]={propext_ax}, 0 warnings, exact axioms log match).")
PYEOF

echo ""
echo "[5/7] Running Track 1 (k = 9 even-rough-exponent square-class stratum closure)..."
T1_OUT="$(python3 -B track1_zone4_k9/k9_square_class_audit.py)"
echo "$T1_OUT" | tail -n 12
echo "$T1_OUT" | grep -q "18 / 18"
echo "$T1_OUT" | grep -q "630 / 630"
echo "$T1_OUT" | grep -q "31 / 31"
echo "$T1_OUT" | grep -q "EXACT MATCH {0, 1}"
echo "  PASS: Track 1 (k = 9 square-class closure) verified."

echo ""
echo "[6/7] Running Track 2A (live PARI/GP mod-2 Galois monodromy audit on 35/35 k=7,8 curves)..."
T2A_OUT="$(python3 -B track2_zone4_galois/mod2_galois_monodromy_audit.py)"
echo "$T2A_OUT" | grep -E "GP_GALOIS_LIVE_OK|CERTIFIED:|FINAL SUMMARY|ZERO live"
echo "$T2A_OUT" | grep -q "GP_GALOIS_LIVE_OK orbits=149"
echo "$T2A_OUT" | grep -q "13/13 (k=8"
echo "$T2A_OUT" | grep -q "22/22 (k=7"
echo "$T2A_OUT" | grep -q "35/35 F_2\[G_Q\]-IRREDUCIBLE"
echo "  PASS: Track 2A (149 live GP orbits, 35/35 mod-2 irreducible) verified."

echo ""
echo "[7/7] Running Track 2B (120-digit mpmath.iv joint (alpha, d, s) Zone 1 optimization)..."
T2B_OUT="$(python3 -B track3_zone1_opt/harman_ford_joint_opt_120d.py)"
echo "$T2B_OUT" | tail -n 16
echo "$T2B_OUT" | grep -q "ln k_0(beta_hi) = 16,000"
echo "$T2B_OUT" | grep -q "14,400 -> 14,000"
echo "$T2B_OUT" | grep -q "10,100 ->  9,500"
echo "  PASS: Track 2B (120-digit continuous certification of 16,000 / 14,000 / 9,500) verified."

T_END=$(date +%s)
echo ""
echo "========================================================================"
echo "  ALL 7/7 WAVE 10 (V16) VERIFICATION GATES PASSED in $((T_END - T_START)) s!"
echo "========================================================================"
