#!/usr/bin/env bash
# Erdős Problem #677 — Release v1.5 Master Verification Suite
# Author: Ethan Cheung (@Ethan-prog-netizen)
# Policy: 100% unconditional mathematics only; pure-Init Lean 4.14.0; strictly relative paths.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

if [[ -d "$HOME/.elan/bin" ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

T_START=$(date +%s)

echo "========================================================================"
echo "  ERDŐS PROBLEM #677 — RELEASE v1.5 MASTER VERIFICATION SUITE"
echo "  Author: Ethan Cheung (@Ethan-prog-netizen)"
echo "  Scope : Statement Bridge (7) + V16 (117) + Wave 11 (43) + Wave 12 (31) + Wave 14 (33)"
echo "          = 231 pure-Init Lean 4.14.0 theorems + Self-Contained Zone 1 120d Proof"
echo "========================================================================"

echo ""
echo "[1/7] Master SHA256SUMS & Toolchain Check..."
TC="$(tr -d '[:space:]' < lean-toolchain)"
if [[ "$TC" != "leanprover/lean4:v4.14.0" ]]; then
  echo "FAIL: unexpected lean-toolchain: $TC" >&2
  exit 1
fi
sha256sum -c SHA256SUMS

echo ""
echo "[2/7] Statement Bridge Lean 4.14.0 Compilation & Axiom Audit (7 theorems)..."
BRIDGE_LOG="$(mktemp)"
trap 'rm -f "$BRIDGE_LOG"' EXIT
lean -DwarningAsError=true lean/Erdos677StatementBridge.lean > "$BRIDGE_LOG" 2>&1
if grep -qE "Classical\.choice|Quot\.sound|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler" "$BRIDGE_LOG"; then
  echo "FAIL: forbidden axiom detected in Erdos677StatementBridge.lean" >&2
  cat "$BRIDGE_LOG" >&2
  exit 1
fi
BRIDGE_COUNT="$(grep -c "depends on axioms" "$BRIDGE_LOG" || true)"
if [[ "$BRIDGE_COUNT" -ne 7 ]]; then
  echo "FAIL: expected 7 audited theorems in Erdos677StatementBridge.lean, got $BRIDGE_COUNT" >&2
  cat "$BRIDGE_LOG" >&2
  exit 1
fi
echo "PASS: Erdos677StatementBridge.lean (7/7 theorems, strictly [propext], 0 warnings)"

echo ""
echo "[3/7] Running v16_global_master/verify_all.sh (117 theorems)..."
(cd v16_global_master && bash ./verify_all.sh)

echo ""
echo "[4/7] Running wave11_overlap_rigidity_k10/verify_all.sh (43 theorems)..."
(cd wave11_overlap_rigidity_k10 && bash ./verify_all.sh)

echo ""
echo "[5/7] Running wave12_frontier_push/verify_all.sh (31 theorems)..."
(cd wave12_frontier_push && bash ./verify_all.sh)

echo ""
echo "[6/7] Running wave14_frontier_push/verify_all.sh (33 theorems)..."
(cd wave14_frontier_push && bash ./verify_all.sh)

echo ""
echo "[7/7] Running verify_zone1_selfcontained.py (120-digit Theorem 1 proof check)..."
PYTHONDONTWRITEBYTECODE=1 python3 verify_zone1_selfcontained.py

T_END=$(date +%s)
echo ""
echo "========================================================================"
echo "  ALL RELEASE v1.5 GATES PASSED (7/7 gates, 231/231 Lean 4.14.0 theorems)"
echo "  Elapsed: $((T_END - T_START))s"
echo "========================================================================"
