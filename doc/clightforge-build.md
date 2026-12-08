# ClightForge 发行版语义组件消费验收（2026-12-08）

## 基线与改动范围

- VST 起点为 `5639fbc49e8d6cdb67d691fa8c71791a24a06d2e`（Fusion dev），工作分支
  `build/clightforge-semantics`，本记录对应版本 `2.16-ccv-forge-fusion.1`。
- 语义来源为 ClightForge 主线
  `656b0c9ca8b6a87bf3bfd83b0b6a2b4e6601a7c3`（安装/发布准备合入后的 `main`）。
  VST 只消费其语义组件：80 个模块（50 个 CompCert 3.17 Clight 文件 + 30 个 Flocq
  文件，`.v` 与 full `.vo`）及描述它们的 `semantics.json`；生成器、其证明和交付审计
  不是 VST 的构建输入。
- Makefile 新增 `COMPCERT=semantics` 并设为默认：读取生产者的 JSON 配置，映射
  `compcert`/`Flocq` 根，沿用现有 Make 目标、依赖闭包、安装和假设检查入口。
  官方 CompCert 各模式原样保留，所有旧入口显式传 `COMPCERT=platform`。
  不改变数学定义、已有证明或 soundness/VSU/Fusion/concurrency 模块集合。
- `coq-vst.opam`（本线）依赖 switch 内的 `clightforge` 包；官方 CompCert 线的配方在
  `release/compcert`。两条线源码相同，只差 `coq-vst.opam` 与 `VERSION`。

## 静态身份

| 比较 | 结果 |
|---|---|
| 80 个语义模块源文件：11-17 首轮验收所用版本 → `main@656b0c9` | `git diff` 为空 |
| `build/opam/{build,install,source_archive}.py` 与 `clightforge.opam`：11-25 真实安装验收所用版本 → `main` | `git diff` 为空 |
| 本分支新 `util/calc_install_files` vs `dev` 旧脚本，`COMPCERT=platform` 同一 switch 枚举 | 安装闭包 590 项逐项相同（284 `.v` + 284 `.vo` + 22 `.c`） |

`.vo` 内嵌自身构建路径，跨构建比较 `.vo` 字节没有意义（同一源码在两个目录编译即得
两个摘要）；跨构建只比较源文件与清单，库一致性由 Rocq 在 Require 时校验。
生产者侧 `identity.py`、`sources.mk` 在两个版本间有改动，只影响 `semantics.json` 的
`build_inputs` 与 id，不影响载荷文件。

## 生产者侧：导出与核验

在干净的 `main@656b0c9` 检出中执行（工具链取自任一 Rocq 9.0.0 switch；导出只写检出
的 `_build/` 与导出目录，不修改 switch；导出目录必须是新目录）：

```sh
opam exec --switch=<switch> -- make PROFILE=x86_64-linux -j2 semantics-export EXPORT_DIR=<export>
python3 -B build/components/identity.py verify-semantics \
  --root <export> --expect <checkout>/_build/x86_64-linux/.component-config/semantics-manifest.json
```

本轮实际值：导出 105 秒，rc=0；`verify-semantics` 两次（导出流程内一次、独立重跑
一次）均给出
`verified_id = 61be8322ff1c9158d3773f57109cdde189cfa2194badaadbde57705e3fbd92a5`。
`source_clean = true`，profile `x86_64-linux`，`semantic_version 3.17`，Stdlib 9.0.0，
80 模块、165 文件。与 11-25 起正式使用的已装包对账：85 个非 `.vo` 载荷文件
（80 `.v` + README + 4 个许可文件）sha256 全部相同。

VST 的 `util/semantics-config.py` 对该导出输出 `3.17 x86 64`。它只检查布局、版本与
文件可用性，不是另一套内容身份核验器；组件身份由生产者的 `semantics.json` 与核验
入口拥有。清单中的参数值是实现配置，不是新的 Rocq 等式。

## 消费者侧：构建、安装与检查

底座为一个只含 Rocq 9.0.0 / Stdlib / Ltac2 的 switch（`user-contrib` 下没有 compcert、
Flocq、VST），因此不需要屏蔽目录或 `-boot`。VST 源码树先 `make clean` 并删除
`VST.config`、`_CoqProject`、`_CoqProject-export`、`.depend`：换底座必须重建项目标志，
残留的 bundled 标志会让 coqdep 把 `zlist.*` 等解析到本地。

```sh
export SEMANTICS_DIR=<export>
opam exec --switch=<switch> -- make -j2 vst progs64 INSTALLDIR=<install>
opam exec --switch=<switch> -- make install INSTALLDIR=<install>
opam exec --switch=<switch> -- make assumptions.txt
opam exec --switch=<switch> -- make test-fusion-installed FUSION_VST_ROOT=<install>
```

消费探针：`<install>` 作 `-Q VST` 根，`<export>` 作 `-R compcert`/`-R Flocq` 根。

```sh
args=(-q -R "$SEMANTICS_DIR/compcert" compcert -R "$SEMANTICS_DIR/Flocq" Flocq -Q <install> VST)
clightforge util/clightforge/cell.c -o .build/cell.v
coqc "${args[@]}" .build/cell.v
coqc "${args[@]}" -Q .build '' util/clightforge/verif_cell.v
```

`cell.c` 含读取和写入 `unsigned int *` 的两个函数；证明给出带可读/可写 share 前提和
`data_at` 所有权的 `semax_body`，而不只是检查生成文件可导入。生成器二进制来自已装
的 `clightforge` 包，只用于这一探针。

## 实际结果

| 检查 | 结果 |
|---|---|
| `make -j2 vst progs64`，全部 full 模式 | 992 秒，退出 0；301 个模块重新编译，无旧底座 `.vo` 复用 |
| `make install` 到独立目录 | 287 `.v` + 287 full `.vo` + 22 个示例 `.c`；无 `compcert/`、`Flocq/` 副本，无官方 binary 或 bundled 编译器源码；`VERSION` 为 `2.16-ccv-forge-fusion.1`，`VST.config` 记录组件目录与清单路径 |
| 80 个组件库逐一 Require / Locate | 全部来自导出根 |
| 6 个 VST 根 Locate | proofauto、VSU、SeparationLogicAsLogicSoundness、FusionStore、tcb、concurrency.ghosts 全部来自安装根 |
| `make assumptions.txt` | 成功，原白名单检查通过 |
| `make test-fusion-installed` | 414 秒，退出 0：独立重编 Fusion 客户端、假设白名单比对、递归 `coqchk` 全部通过 |
| 实际生成的 `cell.v` 及 `verif_cell.v` | full 编译成功，两个 `semax_body` 均 Qed |
| CCV `vst_api.v` / `fusion_api.v` | full 编译成功；六个 Fusion 公开模块均从安装根加载 |
| `util/test_fusion_build.py` | 官方 CompCert 栈 9/9；仅 ClightForge 的栈 3 过 6 跳（旧模式用例按设计跳过） |
| 负控制 | 无 `SEMANTICS_DIR` 的 `make` 拒绝；`semantics-config.py` 对非 semantics 记录、非 x86_64/64 位布局、缺组件文件分别拒绝 |

opam 路径（`coq-vst.opam` 从 switch 内 `clightforge` 包取组件，调用者不传
`SEMANTICS_DIR`）的真实验收由下游记录：新建 switch 真实安装两包、所属文件对账与
基础/完整 Fusion 探针（c-code-verify 2026-11-25），固定 pin 的端到端出证
（c-code-verify 2026-12-01）。其 opam 配方与本线逐字节相同，其组件源文件与本记录
所用导出逐字节相同。

本轮发现并修复的问题：`util/check_fusion.sh` 在安装根缺 `VST.config`（旧模式安装或
部分安装根）时被 `set -e` 提前终止，退 2 而不是"缺模块退 1"，已恢复原契约并有回归
用例；`util/calc_install_files` 重写 awk 时丢掉了示例 `.c` 源，已恢复，官方模式安装
闭包与改前逐项相同。本轮原始日志在源码树 `.build/main-*.log`，机器结果
`.build/main-accept.result`；根目录 `assumptions.txt` 是 `make assumptions.txt` 的生成
输出，不纳入提交。

## 信任边界

`veric/tcb.v` 的 `VST_sound` 经 `NullExtension`、`SequentialClight2` 和
`semax_prog` 实现链推出 Clight safety。其显式前提包括 `ec_mem_sub`、
`semax_prog` 和成功初始化内存，不是无条件的 C 到机器码正确性结论。
现有 `make assumptions.txt` 已通过：假设包括经典逻辑/实数选择、命题与函数
外延、proof irrelevance、外部函数/内联汇编语义关系，以及
`Clight_core.inline_external_call_mem_events`。未新增公理或 admission。
Fusion 检查的假设集合与原 `util/fusion/assumptions.allowlist` 完全一致；
客户端检查还确认未依赖 `Events.external_functions_sem` 或
`Events.inline_assembly_sem`。实际生成程序的两个函数证明只依赖既有的七项
逻辑/实数选择/外延性假设（`classic`、`sig_not_dec`、`sig_forall_dec`、`prop_ext`、
`functional_extensionality_dep`、`Extensionality_Ensembles`、`eq_rect_eq`），
没有外部函数语义关系或新增项目公理。
Archi 的 Parameter 与 profile 中的实现值仍保持原来的区别。
