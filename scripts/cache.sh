#!/usr/bin/env bash
# Download just the Mathlib modules used in the proof and their dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
export MATHLIB_NO_CACHE_ON_UPDATE=1

imports=$(awk '$1 == "import" && $2 ~ /^Mathlib\./ { print $2 }' \
    Liouville.lean Liouville/*.lean AuditFast.lean AuditLiterature.lean | LC_ALL=C sort -u)
test -n "$imports"
# Each line is a single Lean module name. Keep the argument list portable to Bash 3.
modules=()
while IFS= read -r module; do
    modules+=("$module")
done <<< "$imports"
lake exe cache get "${modules[@]}"
