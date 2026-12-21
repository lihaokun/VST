#!/usr/bin/env python3
"""构建接线测试：只使用临时安装目录，不改所选 switch。"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
MODULES = ("FusionExact", "FusionExactSem", "FusionMemvals", "FusionViews64",
           "FusionStore", "SeparationLogicAsLogicSoundness")
PLATFORM = Path(os.environ.get("OPAM_SWITCH_PREFIX", "/nonexistent")) / "lib/coq/user-contrib/compcert"
requires_platform = unittest.skipUnless((PLATFORM / "compcert.config").is_file(),
                                        "requires an official CompCert in the opam switch")
requires_coqc = unittest.skipUnless(shutil.which("coqc"), "requires Rocq")
SEMANTICS_CONFIG = ("CLIGHTFORGE_PROFILE=x86_64-linux\nCOMPCERT_VERSION=3.17\n"
                    "COMPCERT_ARCH=x86\nCOMPCERT_MODEL=64\nCOMPCERT_BITSIZE=64\n"
                    "COMPCERT_ABI=standard\nCOMPCERT_SYSTEM=linux\nCOMPCERT_ENDIANNESS=little\n"
                    "COMPCERT_ALIGN_INT64=8\nCOMPCERT_ALIGN_FLOAT64=8\n")


@unittest.skipUnless(shutil.which("coqtop"), "requires Rocq")
class FloydAssumptionTests(unittest.TestCase):
    """Exercise the real printer and name resolution without an installed VST."""

    def audit(self, source, error=None, coqtop="coqtop"):
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / "floyd/tcb.v"
            probe.parent.mkdir()
            probe.write_text(source, encoding="utf-8")
            result = subprocess.run(["bash", ROOT / "util/check_floyd_assumptions.sh", "floyd", coqtop],
                                    cwd=tmp, capture_output=True, text=True, timeout=60)
        self.assertEqual(result.returncode, int(error is not None), result.stderr)
        if error:
            self.assertIn(error, result.stderr)
        return result.stdout

    def test_closed_and_subset(self):
        self.audit("Lemma Floyd_sound : True. Proof. exact I. Qed.")
        report = self.audit("""
            Require Stdlib.Reals.ClassicalDedekindReals.
            Set Printing Width 15. Set Printing Depth 1. Set Printing All.
            Definition Floyd_sound := ClassicalDedekindReals.sig_forall_dec.
        """)
        self.assertIn("Stdlib.Reals.ClassicalDedekindReals.sig_forall_dec", report)

    def test_shadowed_qualified_name(self):
        setup = """
            Require Stdlib.Logic.Classical_Prop.
            Module Other. Module Classical_Prop. Axiom classic : True. End Classical_Prop. End Other.
            Import Other.
        """
        self.audit(setup + "Definition Floyd_sound := Other.Classical_Prop.classic.",
                   "Unexpected Floyd assumption: Top.Other.Classical_Prop.classic")
        self.audit(setup + "Definition Floyd_sound := Stdlib.Logic.Classical_Prop.classic.")

    def test_annotated_inductive_and_notation(self):
        self.audit("""
            Require Stdlib.Logic.Classical_Prop.
            Module Other. Module Classical_Prop. Inductive classic : Set := C. End Classical_Prop. End Other.
            Module Aliases. Module Classical_Prop. Notation classic := True. End Classical_Prop. End Aliases.
            Definition Floyd_sound := Stdlib.Logic.Classical_Prop.classic.
        """)

    def test_unsafe_flags(self):
        self.audit("""
            Require Stdlib.Logic.Classical_Prop.
            Unset Guard Checking.
            Fixpoint probe (n : nat) := match n with O => O | S k => S (probe k) end.
            Set Guard Checking.
            Definition Floyd_sound := (probe, Classical_Prop.classic).
        """, "is assumed to be guarded")
        self.audit("Unset Positivity Checking. Inductive T : Type := C : T.\n"
                   "Set Positivity Checking. Definition Floyd_sound := T.", "is assumed to be positive")
        self.audit("Unset Universe Checking. Definition Floyd_sound := nat.\n"
                   "Set Universe Checking.", "unsafe hierarchy")

    def test_multiline_types_cannot_supply_names(self):
        setup = 'Require Import Stdlib.Strings.String. Open Scope string_scope.\n'
        self.audit(setup + 'Axiom a\' : "a\n   b" = "c".\nDefinition Floyd_sound := a\'.',
                   "Unexpected Floyd assumption: Top.a'")
        self.audit(setup + 'Axiom fake : "a\nfake\n     : Prop" = "b".\nDefinition Floyd_sound := fake.',
                   "Unexpected assumptions for Floyd_sound")

    def test_string_cannot_hide_axiom(self):
        self.audit(r"""
            Require Import Stdlib.Strings.String. Open Scope string_scope.
            Axiom r2 : False /\ ("Closed under the global context" = "x").
            Definition Floyd_sound := r2.
        """, "Unexpected Floyd assumption: Top.r2")

    def test_incomplete_probe(self):
        self.audit("(* Definition Floyd_sound := I. *)", "Floyd_sound")
        self.audit("Definition Floyd_sound := I.\nQuit.", "Syntax error: illegal begin of vernac")
        self.audit("Definition Floyd_sound := I.", "Missing result", coqtop="true")


class BuildTests(unittest.TestCase):
    @requires_platform
    def test_unsupported_external_version_is_rejected(self):
        result = subprocess.run(["make", "-o", ".depend", "nothing", "COMPCERT=platform", "ZLIST=platform",
                                 "BITSIZE=64", "CV2=version=99.0"], cwd=ROOT,
                                capture_output=True, text=True, timeout=60)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Unsupported external COMPCERT VERSION", result.stderr)

    @requires_platform
    def test_make_test_includes_fusion_only_on_x86_64(self):
        clients = {p.relative_to(ROOT).as_posix() for p in (ROOT / "progs64/fusion").glob("*.v")}
        self.assertTrue(clients)
        for arch, expected in (("x86", clients), ("aarch64", set())):
            with self.subTest(arch=arch):
                # Force a dry run even if the checkout already has compiled clients.
                result = subprocess.run([
                    "make", "-Bn", "-o", ".depend", "-o", "vst", "-o", "progs64", "test",
                    "COMPCERT=platform", "ZLIST=platform", "BITSIZE=64", f"ARCH={arch}",
                    f"COMPCERT_ARCH={arch}"], cwd=ROOT, capture_output=True, text=True, timeout=60)
                self.assertEqual(result.returncode, 0, result.stderr)
                built = re.findall(r"^echo COQC (progs64/fusion/\S+\.v)$", result.stdout, re.M)
                self.assertCountEqual(built, expected)
                self.assertEqual("util/check_floyd_assumptions.sh fusion" in result.stdout, bool(expected))

    @requires_platform
    def test_install_build_failure_precedes_copy(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp) / "VST"
            result = subprocess.run([
                "make", "install", "-o", "vst", "COMPCERT=platform", "ZLIST=platform", "BITSIZE=64",
                f"INSTALLDIR={dest}", "INSTALL_FILES_VO=missing_required_fusion.vo"],
                cwd=ROOT, capture_output=True, text=True, timeout=60)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("missing_required_fusion.vo", result.stderr)
            self.assertFalse(dest.exists())

    @unittest.skipUnless(shutil.which("clightgen"), "requires official clightgen")
    def test_canonical_clight_regeneration(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            for stem in ("seed_program", "seed_union_rw"):
                shutil.copyfile(ROOT / "progs64/fusion" / (stem + ".c"), work / (stem + ".c"))
                subprocess.run(["clightgen", "-normalize", "-canonical-idents", stem + ".c"],
                               cwd=work, check=True, capture_output=True, timeout=60)
                def normalize(text):
                    # 历史 fixture 清过行尾空格；只归一这一格式差异和已知路径字段。
                    text = re.sub(r'Definition source_file := "[^"]*"\.',
                                  'Definition source_file := "<source>".', text)
                    return "\n".join(line.rstrip() for line in text.splitlines()).rstrip()
                self.assertEqual(normalize((work / (stem + ".v")).read_text()),
                                 normalize((ROOT / "progs64/fusion" / (stem + ".v")).read_text()))

    def test_clean_preserves_nested_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            examples = work / "progs64/fusion"
            examples.mkdir(parents=True)
            for suffix in ("v", "c", "vo", "vos", "vok", "glob"):
                (examples / ("sample." + suffix)).touch()
            (examples / ".sample.aux").touch()
            subprocess.run(["make", "-f", str(ROOT / "Makefile"), "clean", "SEMANTICS_DIR="],
                            cwd=work, check=True, capture_output=True, timeout=60)
            self.assertEqual({p.name for p in examples.iterdir()}, {"sample.v", "sample.c"})

    @requires_platform
    def test_first_copy_failure_cannot_be_hidden_by_last_success(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp) / "VST"
            result = subprocess.run([
                "make", "--no-print-directory", "install", "-o", "vst", "MAKE=true",
                "COMPCERT=platform", "ZLIST=platform", "BITSIZE=64", f"INSTALLDIR={dest}",
                "INSTALL_FILES=missing_fusion_regression.vo VERSION", "INSTALL_FILES_VO=",
                "EXTRA_INSTALL_FILES="], cwd=ROOT, capture_output=True, text=True, timeout=60)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("missing_fusion_regression.vo", result.stderr)
            self.assertFalse((dest / "VERSION").exists())

    @requires_platform
    def test_platform_ignores_component_environment(self):
        result = subprocess.run(["make", "-n", "-o", ".depend", "VST.config", "COMPCERT=platform"],
                                env={**os.environ, "SEMANTICS_DIR": "/stale", "SEMANTICS_MANIFEST": "/stale/json"},
                                cwd=ROOT, capture_output=True, text=True, check=True, timeout=30)
        self.assertNotIn("/stale", result.stdout)

    @requires_platform
    def test_install_manifest_excludes_fusion_clients(self):
        result = subprocess.run([
            "make", "-o", ".depend", "print_install_files",
            "--eval=print_install_files: ; @printf '%s\\n' $(INSTALL_FILES) "
            "$(filter progs64/fusion/%,$(INSTALL_FILES_VO))",
            "COMPCERT=platform", "ZLIST=platform", "BITSIZE=64"],
            cwd=ROOT, capture_output=True, text=True, timeout=60)
        self.assertEqual(result.returncode, 0, result.stderr)
        files = result.stdout.splitlines()
        for module in MODULES:
            self.assertIn(f"floyd/{module}.v", files)
            self.assertIn(f"floyd/{module}.vo", files)
        self.assertIn("progs64/reverse.vo", files)
        self.assertEqual([f for f in files if f.startswith("progs64/fusion/")], [])

    def write_component(self, root, lib):
        (root / "semantics.json").write_text("{}")
        (root / "semantics.config").write_text(SEMANTICS_CONFIG)
        objects = [lib / p for p in ("compcert/cfrontend/Clight.vo", "Flocq/Core/Core.vo")]
        for obj in objects:
            obj.parent.mkdir(parents=True)
            obj.write_bytes(b"prebuilt")
            obj.with_suffix(".v").touch()
        return objects

    @requires_coqc
    def test_semantics_config(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.write_component(root, root)
            cmd = ["make", "-o", ".depend", "nothing", "COMPCERT=semantics", f"SEMANTICS_DIR={root}"]
            env = {**os.environ, "SEMANTICS_MANIFEST": "   ", "COMPCERT_ENDIANNESS": "little"}
            subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, check=True, timeout=30)
            for name, config, error in (
                ("internal key", SEMANTICS_CONFIG + "COMPCERT_BUILD_FROM_SRC=true\n", "Invalid Make assignment"),
                ("wrong endian", SEMANTICS_CONFIG.replace("little", "big"), "Unsupported ClightForge"),
                ("missing key", SEMANTICS_CONFIG.replace("COMPCERT_ENDIANNESS=little\n", ""), "Unsupported ClightForge"),
            ):
                with self.subTest(name):
                    (root / "semantics.config").write_text(config)
                    result = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=30)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(error, result.stderr)

    @requires_coqc
    def test_split_install_keeps_component_read_only(self):
        with tempfile.TemporaryDirectory(prefix="vst+forge-") as tmp:
            work = Path(tmp).resolve()
            for name in ("Makefile", "VERSION", "util", "msl", "sepcomp", "veric", "zlist",
                         "floyd", "progs", "progs64", "concurrency", "atomics"):
                (work / name).symlink_to(ROOT / name)
            (work / ".depend").touch()
            objects = self.write_component(work, work / "lib")
            result = subprocess.run([
                "make", "-Bn", "-o", ".depend", "install", *objects, work / "floyd/tcb.vo",
                "COMPCERT=semantics", "SEMANTICS_DIR=lib", "SEMANTICS_MANIFEST=semantics.json",
                f"INSTALLDIR={work}/VST"], cwd=work, capture_output=True, text=True, timeout=60,
                env={**os.environ, "SEMANTICS_DIR": "", "SEMANTICS_MANIFEST": ""})
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(f"VST_SEMANTICS_MANIFEST={work}/semantics.json", result.stdout)
            self.assertIn("floyd/FusionStore.vo", result.stdout)
            built = re.findall(r"^echo COQC (\S+\.v)$", result.stdout, re.M)
            self.assertIn("floyd/tcb.v", built)
            self.assertFalse(any(Path(f).is_absolute() for f in built))


if __name__ == "__main__":
    unittest.main()
