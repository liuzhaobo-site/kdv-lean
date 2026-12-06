#!/usr/bin/env bash
set -euo pipefail
cd "$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
if [[ $# -gt 1 || ( $# -eq 1 && "${1:-}" != "--fetch-cache" ) ]]; then
  echo "Usage: ./check.sh [--fetch-cache]" >&2
  exit 2
fi
if ! command -v lake >/dev/null 2>&1; then
  echo "Lake is unavailable. Install elan from https://lean-lang.org/install/." >&2
  exit 1
fi
if ! command -v python3 >/dev/null 2>&1; then
  echo "Python 3 is required for the audit runner." >&2
  exit 1
fi
export MATHLIB_CACHE_DIR="${MATHLIB_CACHE_DIR:-$PWD/.lake/mathlib-cache}"
python3 verification/verify.py --require-paper "$@"
