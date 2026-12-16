#!/usr/bin/env bash
# Use the same coqtop and load paths as the source build.
set -euo pipefail
dir=$(dirname "$0")

# Keep unexpected output in the diff rather than silently ignoring it.
"$@" -q -batch -l "$dir/audit.v" 2>&1 |
  awk '/^(Axioms:|Closed under the global context)$/ { next }
       /^[^[:space:]]+ : .+/ { print $1; next }
       { print }' |
  LC_ALL=C sort -u | diff -u "$dir/assumptions.allowlist" -
