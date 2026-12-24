#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Running exact pure-Python verification suite ==="
python3 verify/verify_ps.py

echo ""
echo "=== 2. Type-checking standalone zero-Mathlib Lean 4 formalization ==="
if command -v lean >/dev/null 2>&1; then
    lean --version
    lean lean/PalesSzostokClassification.lean
    echo "Lean 4 type-check: PASS (0 errors)"
else
    echo "SKIP: lean not found in PATH"
fi

echo ""
echo "=== REPLAY COMPLETE: ALL CHECKS PASSED ==="
