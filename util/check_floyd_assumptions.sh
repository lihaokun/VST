#!/usr/bin/env bash
set -euo pipefail
dir=$(dirname "$0")
case $1 in
  floyd)  load=(-l floyd/tcb.v); roots=(Floyd_sound) ;;
  fusion) load=(-require VST.floyd.FusionStore); mapfile -t roots < "$dir/fusion/api.list" ;;
  *) echo 'Expected floyd or fusion' >&2; exit 1 ;;
esac
shift
rocq=("$@" -q -batch "${load[@]}")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fail() { echo "$*" >&2; exit 1; }

# Replay the same environment for both passes. Each result has its own file,
# so a printed type can never supply a Locate result, or hide a missing query.
query() {
  local command=$1 name path ident="[A-Za-z_][A-Za-z_0-9']*"
  shift
  results=()
  {
    echo 'Unset Printing All. Unset Printing Universes. Unset Printing Implicit. Unset Printing Coercions.'
    echo 'Set Printing Width 1000000. Set Printing Depth 1000000.'
    for name; do
      [[ $name =~ ^$ident(\.$ident)*$ ]] || fail "Invalid Rocq name: $name"
      path="$work/${command%% *}-${#results[@]}"
      results+=("$path.out")
      printf 'Redirect "%s" %s %s.\n' "${path//\"/\"\"}" "$command" "$name"
    done
  } > "$work/queries.v"
  if ! "${rocq[@]}" -l "$work/queries.v" > "$work/log" 2>&1 || [[ -s $work/log ]]; then
    cat "$work/log" >&2; exit 1
  fi
  for path in "${results[@]}"; do
    [[ -s $path ]] || fail "Missing result for $command: $path"
  done
}

(( ${#roots[@]} )) || fail 'No audit roots'
query 'Print Assumptions' "${roots[@]}"
for i in "${!roots[@]}"; do
  awk '
    NR == 1 { closed = ($0 == "Closed under the global context"); if (!closed && $0 != "Axioms:") exit 1; next }
    !closed && !pending && /^[^[:space:]]+ :($| )/ { print $1; seen = 1; pending = (NF == 2); next }
    seen && /^[[:blank:]]/ { if (NF) pending = 0; next }
    { exit 1 }
    END { if (!closed && (!seen || pending)) exit 1 }
  ' "${results[i]}" || { cat "${results[i]}" >&2; fail "Unexpected assumptions for ${roots[i]}"; }
done > "$work/names"

LC_ALL=C sort -u "$work/names" > "$work/used"
mapfile -t used < "$work/used"
if (( ${#used[@]} )); then
  query 'Locate Term' "${used[@]}"
  for i in "${!used[@]}"; do
    # Only the requested constant is unannotated.
    full=$(awk '
      /^(Constant|Inductive|Constructor|Variable|Notation) [^[:space:]]+ \(shorter name to refer to it in current context is [^[:space:]]+\)$/ { next }
      /^Constant [^[:space:]]+$/ { print $2; n++; next }
      { exit 1 }
      END { if (n != 1) exit 1 }
    ' "${results[i]}") || { cat "${results[i]}" >&2; fail "Cannot uniquely resolve ${used[i]}"; }
    [[ .$full == *."${used[i]}" ]] || fail "Unexpected resolution for ${used[i]}: $full"
    grep -Fxq -- "$full" "$dir/floyd_assumptions.allowlist" || fail "Unexpected Floyd assumption: $full"
    echo "  $full"
  done
fi
echo "No unexpected assumptions (queries: ${#roots[@]})"
