"""Rebuild the local proof with no previous local oleans, then audit and compare.

Use the original project layout from this unit. No global Lake configuration
is edited. Each Lean/Lake subprocess takes and releases the shared lock, if
specified. The verifier never imports the challenge into the solution.
"""
import argparse
import graphlib
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

here = Path(__file__).resolve().parent
unit = here.parents[1]
src = unit / "output"
root = Path("ResearchAtlas/Atlas0038SixPointCompleteMonotonicity")
loops = {"one": "OneLoop", "two": "TwoLoop"}
allowed = {"propext", "Classical.choice", "Quot.sound"}


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check_input():
    for row in (here / "input.sha256").read_text().splitlines():
        expected, path = row.split("  ", 1)
        if sha(src / path) != expected:
            raise SystemExit(f"Input digest mismatch for {path}")


def order():
    deps = {}
    for file in sorted((src / "ResearchAtlas").rglob("*.lean")):
        name = ".".join(file.relative_to(src).with_suffix("").parts)
        text = file.read_text()
        if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe)\b"
                     r"|^.*import\b.*\.Challenge\b", text, re.M):
            raise SystemExit(f"Check solution source {name}")
        deps[name] = re.findall(r"^(?:public )?import (ResearchAtlas\.[\w.]+)", text, re.M)
    modules = list(graphlib.TopologicalSorter(deps).static_order())
    if set(modules) != deps.keys():
        raise SystemExit("Missing local sources")
    return modules


def copy_overrides(file, project):
    manifest = json.loads((project / "lake-manifest.json").read_text())
    pins = {p["name"]: p["rev"] for p in manifest["packages"]}
    entries = json.loads(file.read_text())["packages"]
    if {p["name"] for p in entries} != pins.keys():
        raise SystemExit("Package list differs from the pinned manifest")
    for p in entries:
        dep = Path(p["dir"])
        if p["type"] != "path" or not dep.is_absolute():
            raise SystemExit("Use absolute path overrides")
        git = ["git", "-C", str(dep)]
        head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
        if head != pins[p["name"]]:
            raise SystemExit(f"Unpinned dependency {p['name']} at {head}")
        subprocess.run([*git, "diff", "--quiet", "HEAD", "--", "."], check=True)
    (project / ".lake").mkdir(exist_ok=True)
    shutil.copyfile(file, project / ".lake/package-overrides.json")


def prepare(opts, project):
    project.mkdir(parents=True)
    shutil.copytree(src / "ResearchAtlas", project / "ResearchAtlas")
    for name in ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]:
        shutil.copyfile(src / name, project / name)
    if opts.overrides:
        copy_overrides(opts.overrides.resolve(), project)
    print(f"Fresh source tree {project}", flush=True)


def run(opts, project, cmd, name):
    # One command per lock acquisition, including dependency resolution and kernel checks.
    pre = ["/usr/bin/lockf", "-k", str(opts.lock.resolve())] if opts.lock else []
    prefix = [*pre, "/usr/bin/env", "LEAN_NUM_THREADS=1"]
    print(f"{time.strftime('%FT%TZ', time.gmtime())}  {' '.join(cmd)}", flush=True)
    log = project.parent / "record" / name
    log.parent.mkdir(exist_ok=True)
    with log.open("w") as out:
        result = subprocess.run([*prefix, *cmd], cwd=project, stdout=out, stderr=subprocess.STDOUT)
    data = log.read_text()
    if result.returncode:
        print(data[-4000:], file=sys.stderr)
        raise SystemExit(f"Exit {result.returncode}, see {log}")
    return data


def compare(opts, project, case):
    name = loops[case]
    target = project / root / name / "Challenge.lean"
    shutil.copyfile(unit / "input" / (name + ".lean"), target)
    config = here / (case + ".json")
    cmd = ["lake", "comparator", "--config", str(config), "--json"]
    if opts.no_sandbox:
        cmd.append("--inadvisably-no-sandbox")
    data = json.loads(run(opts, project, cmd, f"{case}.report.json"))
    report = data["report"]
    if data["judgement"] != "accepted" or set(report["config"]["permitted_axioms"]) != allowed:
        raise SystemExit(f"Unexpected comparator result for {case}")
    for key in ["build_challenge", "build_solution", "export_challenge", "export_solution",
                "compare_statements", "check_axioms"]:
        if report[key]["judgement"] != "success":
            raise SystemExit(f"Unexpected step {key}")
    print(f"{case} accepted, sandboxed={data['sandboxed']}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new replay directory (or existing with --resume)")
    parser.add_argument("--overrides", type=Path, help="reuse locally checked out, pinned dependencies")
    parser.add_argument("--lock", type=Path, help="shared macOS lockf file")
    parser.add_argument("--no-sandbox", action="store_true",
                        help="for trusted local code on systems without Linux bubblewrap")
    parser.add_argument("--resume", action="store_true", help="continue in the same build tree")
    parser.add_argument("--stage", choices=["all", "prepare", "build", "audit", *loops], default="all")
    opts = parser.parse_args()
    project = opts.directory.resolve() / "project"
    check_input()
    modules = order()
    if not opts.resume:
        prepare(opts, project)
        if not opts.overrides:
            run(opts, project, ["lake", "exe", "cache", "get"], "cache.log")
    for m in modules:
        f = Path(*m.split(".")).with_suffix(".lean")
        if sha(src / f) != sha(project / f):
            raise SystemExit(f"Proof source mismatch for {m}")
    for f in ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]:
        if sha(src / f) != sha(project / f):
            raise SystemExit(f"Project file mismatch for {f}")
    if opts.stage in ["all", "build"]:
        run(opts, project, ["lake", "env", "lean", "--version"], "version.log")
        for mod in modules:
            run(opts, project, ["lake", "build", "+" + mod], mod + ".log")
        run(opts, project, ["lake", "build"], "build.log")
        print(f"Built {len(modules)} local modules", flush=True)
    if opts.stage in ["all", "audit"]:
        output = run(opts, project, ["lake", "env", "lean", "-j1",
                     "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", str(here / "Audit.lean")],
                     "audit.log")
        records = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
        if len(records) != (here / "Audit.lean").read_text().count("#print axioms"):
            raise SystemExit("Audit output incomplete")
        if any(set(x.strip() for x in r.split(",")) != allowed for r in records):
            raise SystemExit("Unexpected dependency in audit output")
        print(f"Checked {len(records)} axiom lists", flush=True)
    for case in loops:
        if opts.stage in ["all", case]:
            compare(opts, project, case)


if __name__ == "__main__":
    main()
