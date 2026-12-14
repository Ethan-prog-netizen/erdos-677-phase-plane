#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT_DIR"

echo "========================================================================"
echo "  ERDŐS PROBLEM #677 — ANTIGRAVITY WAVE 11 VERIFICATION GATE"
echo "  Author: Ethan Cheung (@Ethan-prog-netizen)"
echo "========================================================================"
T_START=$(date +%s)

echo ""
echo "[1/8] SHA256SUMS integrity verification..."
sha256sum -c SHA256SUMS

echo ""
echo "[2/8] Hardcoded-path & unconditional quarantine audit..."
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
echo "[3/8] lean-toolchain verification..."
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
echo "[4/8] Pure Init-only Lean 4.14.0 compilation & axiom audit (all 3 modular files, 43 theorems)..."
LEAN_BIN="$(command -v lean || echo "$HOME/.elan/bin/lean")"
LEAN_VER="$("$LEAN_BIN" --version)"
echo "  Using: $LEAN_VER"
case "$LEAN_VER" in
  *"4.14.0"*) ;;
  *) echo "FAIL: Expected Lean 4.14.0, got: $LEAN_VER" >&2; exit 1 ;;
esac

python3 -B - "$LEAN_BIN" <<'PYEOF'
import re, subprocess, sys, time

lean_bin = sys.argv[1]
specs = [
    ("track1_zone2/Zone2OverlapBridge.lean", "Zone2OverlapBridge", 18, "logs/Zone2OverlapBridge.axioms.log"),
    ("track2_zone3/Zone3EdgeFloor.lean", "Zone3EdgeFloor", 11, "logs/Zone3EdgeFloor.axioms.log"),
    ("track3_zone4/Zone4K10AndK9Mod2.lean", "Zone4K10AndK9Mod2", 14, "logs/Zone4K10AndK9Mod2.axioms.log"),
]

tot_thms = 0
tot_zero = 0
tot_propext = 0
for path, ns, expected_n, log_path in specs:
    t0 = time.time()
    src = open(path, encoding="utf-8").read()
    no_blk = re.sub(r"/-.*?-/", "", src, flags=re.S)
    no_cmt = re.sub(r"--.*", "", no_blk)
    for bad in ("import ", "sorry", "axiom ", "native_decide"):
        assert bad not in no_cmt, f"Forbidden token {bad!r} found in {path}"
    thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", src, re.M)
    assert len(thms) == expected_n, f"Expected {expected_n} theorems in {path}, got {len(thms)}"
    chk = src + "\n" + "\n".join(f"#print axioms {ns}.{t}" for t in thms) + "\n"
    res = subprocess.run([lean_bin, "-DwarningAsError=true", "--stdin"], input=chk, text=True, capture_output=True)
    assert res.returncode == 0, f"Lean failed on {path}:\n{res.stderr}\n{res.stdout}"
    assert res.stderr.strip() == "", f"Unexpected Lean stderr/warnings on {path}:\n{res.stderr}"
    out = res.stdout
    for forbidden in ("Classical.choice", "Quot.sound", "sorryAx", "ofReduceBool", "Lean.trustCompiler"):
        assert forbidden not in out, f"Forbidden axiom {forbidden} in {path}:\n{out}"
    zero_ax = 0
    propext_ax = 0
    for line in out.strip().splitlines():
        if "does not depend on any axioms" in line:
            zero_ax += 1
        elif "depends on axioms:" in line:
            ax_part = line.split("depends on axioms:", 1)[1].strip()
            assert ax_part == "[propext]", f"Unexpected axiom set in {path}: {line}"
            propext_ax += 1
        else:
            raise AssertionError(f"Unexpected output line: {line}")
    assert zero_ax + propext_ax == expected_n
    saved = open(log_path, encoding="utf-8").read()
    assert out == saved, f"Live #print axioms output differs from {log_path}"
    tot_thms += expected_n
    tot_zero += zero_ax
    tot_propext += propext_ax
    print(f"  PASS: {path}: {expected_n}/{expected_n} theorems ([]={zero_ax}, [propext]={propext_ax}, 0 warnings, {time.time()-t0:.1f}s)")

print(f"  TOTAL: {tot_thms}/{tot_thms} Lean 4.14.0 theorems verified ([]={tot_zero}, [propext]={tot_propext}, 0 forbidden axioms).")
PYEOF

echo ""
echo "[5/8] Running Track 1 (Zone 2 120-digit mpmath.iv beta_on tightening & r-witness overlap)..."
T1_OUT="$(python3 -B track1_zone2/zone2_overlap_tightening.py)"
tail -n 14 <<< "$T1_OUT"
grep -q "STRICT REDUCTION: -947.00, -11.85%" <<< "$T1_OUT"
grep -q "k = 11          : r = 5 (N_wit = 49" <<< "$T1_OUT"
grep -q "ALL k >= 12" <<< "$T1_OUT"
grep -q "ALL k >= 18" <<< "$T1_OUT"
echo "  PASS: Track 1 (Zone 2 tightening) verified."

echo ""
echo "[6/8] Running Track 2 (Zone 3 universal edge floor audit: H_k^full & H_k^excess)..."
T2_OUT="$(python3 -B track2_zone3/zone3_edge_floor_audit.py)"
tail -n 16 <<< "$T2_OUT"
grep -q "3 \* |E(H_k\^full)| >= k\^2 - 2\*k + 18" <<< "$T2_OUT"
grep -q "H_{2.50k+1}(14)" <<< "$T2_OUT"
echo "  PASS: Track 2 (Zone 3 edge floor & honesty gate) verified."

echo ""
echo "[7/8] Running Track 3A (k = 10 even-rough-exponent square-class stratum closure)..."
T3A_OUT="$(python3 -B track3_zone4/k10_square_class_audit.py)"
tail -n 12 <<< "$T3A_OUT"
grep -q "17 / 17" <<< "$T3A_OUT"
grep -q "670 / 670" <<< "$T3A_OUT"
grep -q "37 / 37" <<< "$T3A_OUT"
grep -q "103 / 103" <<< "$T3A_OUT"
grep -q "EXACT MATCH {0}" <<< "$T3A_OUT"
echo "  PASS: Track 3A (k = 10 square-class closure, 103/103 quartet) verified."

echo ""
echo "[8/8] Running Track 3B (live PARI/GP 31/31 k = 9 mod-2 Galois irreducibility audit)..."
T3B_OUT="$(python3 -B track3_zone4/k9_mod2_galois_audit.py)"
grep -E "GP_K9_MOD2_LIVE_OK|FINAL SUMMARY|k = 9 \(Genus-12|UNCONDITIONAL OBSTRUCTION|COMBINED ZONE 4" <<< "$T3B_OUT"
grep -q "GP_K9_MOD2_LIVE_OK orbits=42" <<< "$T3B_OUT"
grep -q "31 / 31 (100.00%) F_2\[G_Q\]-IRREDUCIBLE, 0 live chi_D candidates" <<< "$T3B_OUT"
grep -q "66 / 66 (100.00%) F_2\[G_Q\]-IRREDUCIBLE" <<< "$T3B_OUT"
echo "  PASS: Track 3B (42 live GP orbits, 31/31 k=9 & 66/66 combined mod-2 irreducible) verified."

T_END=$(date +%s)
echo ""
echo "========================================================================"
echo "  ALL 8/8 ANTIGRAVITY WAVE 11 VERIFICATION GATES PASSED in $((T_END - T_START)) s!"
echo "========================================================================"
