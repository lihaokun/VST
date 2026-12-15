#!/usr/bin/env bash
# 仅核指定安装根：独立编译所有客户端、假设审计、递归 kernel 检查。
set -euo pipefail
root=$(realpath "$(dirname "$0")/..")
prefix=${OPAM_SWITCH_PREFIX:?Use opam exec --switch=...}
vst=$(realpath "${1:-$prefix/lib/coq/user-contrib/VST}")
for module in FusionExact FusionExactSem FusionMemvals FusionViews64 FusionStore SeparationLogicAsLogicSoundness; do
  test -f "$vst/floyd/$module.vo" || { printf 'Missing installed module: %s\n' "$module" >&2; exit 1; }
done
unset COQPATH ROCQPATH COQLIB ROCQLIB COQCORELIB ROCQCORELIB CAML_LD_LIBRARY_PATH OCAMLPATH
unset MAKEFLAGS MAKEFILES GNUMAKEFLAGS MFLAGS MAKEOVERRIDES MAKELEVEL MAKE COQC COQTOP COQDEP COQFLAGS COQBIN OTHERFLAGS ROCQ
export PATH="$prefix/bin:$PATH"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$root"/progs64/fusion/*.v "$work/"
(
  cd "$work"
  args=(-Q "$vst" VST -Q . VST.progs64.fusion)
  # 文件存在不等于实际 import 到该文件；核指定库根的解析位置。
  for module in FusionExact FusionExactSem FusionMemvals FusionViews64 FusionStore SeparationLogicAsLogicSoundness; do
    printf 'Locate Library VST.floyd.%s.\n' "$module" |
      "$prefix/bin/coqtop" -q -quiet "${args[@]}" > locate.log 2>&1
    grep -Fxq "$vst/floyd/$module.vo" locate.log || { cat locate.log >&2; exit 1; }
  done
  "$prefix/bin/coq_makefile" "${args[@]}" ./*.v -o Makefile.coq
  make -f Makefile.coq -j2
  # 与源码树共用 Floyd 的可靠性检查。API 和客户端属于另行验证的使用方。
  for probe in floyd/tcb.v util/fusion/audit.coq; do
    bash "$root/util/check_floyd_assumptions.sh" "$root/$probe" "$prefix/bin/coqtop" "${args[@]}"
  done
  bash "$root/util/check_floyd_assumptions.sh" --client "$root/util/fusion/client-audit.coq" \
    "$prefix/bin/coqtop" "${args[@]}"
  "$prefix/bin/coqchk" -silent "${args[@]}" VST.progs64.fusion.fusion_checks VST.progs64.fusion.views_client
)
printf '%s\n' 'Fusion installed clients, assumptions and coqchk: PASS'
