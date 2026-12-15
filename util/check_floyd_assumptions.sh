#!/usr/bin/env bash
# Usage: check_floyd_assumptions.sh [--client] probe coqtop [load-path arguments ...]
set -euo pipefail
client=0
if [[ $1 == --client ]]; then client=1; shift; fi
probe=$1
shift
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# Ask Rocq to print the upstream Floyd constants in the same environment
# as the probe. A shadowing constant will have a different printed name.
# Regression clients may not assume CompCert's external-call relations.
awk -v client="$client" '
  client && /^compcert\.common\.Events\./ { next }
  { print "Check @" $0 "." }
' "$(dirname "$0")/floyd_assumptions.allowlist" > "$work/allowed.v"
cp "$probe" "$work/probe.v"
"$@" -q -batch -l "$work/probe.v" -l "$work/allowed.v" > "$work/report" 2>&1 || {
  cat "$work/report" >&2; exit 1
}

# Each Print Assumptions emits a closed result or a nonempty Axioms block.
# Each Check emits a name and its type. Reject any other output.
awk -v roots="$(grep -c '^Print Assumptions ' "$probe")" -v checks="$(wc -l < "$work/allowed.v")" '
  function fail(message) { print message > "/dev/stderr"; bad = 1; exit 1 }
  !n && /^(Axioms:|Closed under the global context)$/ {
    if (empty) fail("Empty Floyd assumptions block")
    blocks++; in_block = empty = ($0 == "Axioms:"); next
  }
  in_block && /^[^[:space:]]+ : .+/ { used[$1] = 1; empty = 0; next }
  /^@?[A-Za-z_][A-Za-z_0-9.]*$/ {
    in_block = 0; sub(/^@/, ""); allowed[$0] = 1; n++
    if (getline <= 0 || !/^ +: .+/) fail("Malformed Floyd reference type")
    next
  }
  { fail("Unexpected Floyd assumptions output: " $0) }
  END {
    if (bad) exit 1
    if (!roots || blocks != roots || empty || !checks || n != checks) fail("Incomplete Floyd assumptions report")
    for (name in used) if (!(name in allowed)) fail("Unexpected Floyd assumption: " name)
  }
' "$work/report"
printf 'No unexpected assumptions: %s\n' "$probe"
