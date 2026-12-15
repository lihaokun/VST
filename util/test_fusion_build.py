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


class FloydAssumptionTests(unittest.TestCase):
    def test_floyd_assumption_controls(self):
        prefix = Path(os.environ.get("OPAM_SWITCH_PREFIX", "/nonexistent"))
        if not (prefix / "lib/coq/user-contrib/VST/floyd/SeparationLogicAsLogicSoundness.vo").is_file():
            self.skipTest("requires an installed Floyd library")
        cases = [
            ("Print Assumptions VST.msl.Axioms.prop_ext.", None),
            ("Module Other. Module Axioms. Axiom prop_ext : True. End Axioms. End Other.\n"
             "Import Other.\nPrint Assumptions Other.Axioms.prop_ext.", "Unexpected Floyd assumption:"),
            ("Unset Guard Checking.\n"
             "Fixpoint probe (n : nat) := match n with O => O | S k => S (probe k) end.\n"
             "Set Guard Checking.\nPrint Assumptions probe.", "is assumed to be guarded"),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / "audit.v"
            for query, error in cases:
                with self.subTest(query=query):
                    probe.write_text("Require VST.floyd.SeparationLogicAsLogicSoundness.\n"
                                     "Set Printing Width 1000000.\n" + query + "\n")
                    result = subprocess.run(["bash", ROOT / "util/check_floyd_assumptions.sh", probe,
                                             prefix / "bin/coqtop"], cwd=tmp, capture_output=True,
                                            text=True, timeout=60)
                    self.assertEqual(result.returncode, int(error is not None), result.stderr)
                    if error:
                        self.assertIn(error, result.stderr)


class BuildTests(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("OPAM_SWITCH_PREFIX"), "run via opam exec")
    def test_unsupported_external_version_is_rejected(self):
        result = subprocess.run(["make", "-o", ".depend", "nothing", "ZLIST=platform",
                                 "BITSIZE=64", "CV2=version=99.0"], cwd=ROOT,
                                capture_output=True, text=True, timeout=60)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Unsupported external COMPCERT VERSION", result.stderr)

    @unittest.skipUnless(os.environ.get("OPAM_SWITCH_PREFIX"), "run via opam exec")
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

    @unittest.skipUnless(os.environ.get("OPAM_SWITCH_PREFIX"), "run via opam exec")
    def test_install_build_failure_precedes_copy(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp) / "VST"
            result = subprocess.run([
                "make", "install", "-o", "vst", "ZLIST=platform", "BITSIZE=64",
                f"INSTALLDIR={dest}", "INSTALL_FILES_VO=missing_required_fusion.vo"],
                cwd=ROOT, capture_output=True, text=True, timeout=60)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("missing_required_fusion.vo", result.stderr)
            self.assertFalse(dest.exists())

    @unittest.skipUnless(os.environ.get("OPAM_SWITCH_PREFIX"), "run via opam exec")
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

    @unittest.skipUnless(os.environ.get("OPAM_SWITCH_PREFIX"), "run via opam exec")
    def test_clean_preserves_nested_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            examples = work / "progs64/fusion"
            examples.mkdir(parents=True)
            for suffix in ("v", "c", "vo", "vos", "vok", "glob"):
                (examples / ("sample." + suffix)).touch()
            (examples / ".sample.aux").touch()
            cc = Path(os.environ["OPAM_SWITCH_PREFIX"]) / "lib/coq/user-contrib/compcert"
            subprocess.run(["make", "-f", str(ROOT / "Makefile"), "-o", ".depend", "clean",
                            "ZLIST=platform", "BITSIZE=64", "COMPCERT=inst_dir",
                            f"COMPCERT_INST_DIR={cc}", f"COMPCERT_INFO_PATH_REF={cc}"],
                           cwd=work, check=True, capture_output=True, timeout=60)
            self.assertEqual({p.name for p in examples.iterdir()}, {"sample.v", "sample.c"})

    @unittest.skipUnless(os.environ.get("OPAM_SWITCH_PREFIX"), "run via opam exec")
    def test_first_copy_failure_cannot_be_hidden_by_last_success(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp) / "VST"
            result = subprocess.run([
                "make", "--no-print-directory", "install", "-o", "vst", "MAKE=true",
                "ZLIST=platform", "BITSIZE=64", f"INSTALLDIR={dest}",
                "INSTALL_FILES=missing_fusion_regression.vo VERSION", "INSTALL_FILES_VO=",
                "EXTRA_INSTALL_FILES="], cwd=ROOT, capture_output=True, text=True, timeout=60)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("missing_fusion_regression.vo", result.stderr)
            self.assertFalse((dest / "VERSION").exists())

    @unittest.skipUnless((Path(os.environ.get("OPAM_SWITCH_PREFIX", "/nonexistent")) /
                          "lib/coq/user-contrib/compcert/compcert.config").is_file(),
                         "requires an official CompCert in the opam switch")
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


if __name__ == "__main__":
    unittest.main()
