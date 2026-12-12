"""Check the archived source and receipts without running Lean or fetching dependencies."""
import csv
import gzip
import hashlib
import json
import re
from pathlib import Path

from replay import allowed, check_input, here, order, sha, src


def require(ok, where):
    if not ok:
        raise SystemExit(f"Evidence mismatch: {where}")


def check_modules():
    with (here / "module.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    names = [r["module"] for r in rows]
    require(sorted(names) == sorted(order()), "local module list")
    for r in rows:
        path = src / Path(*r["module"].split(".")).with_suffix(".lean")
        require(sha(path) == r["source_sha256"], path)
        require(len(path.read_bytes().splitlines()) == int(r["physical_lines"]), path)
    print(f"Source files matching the recorded SHA-256 digests: {len(rows)}")
    return {r["module"] for r in rows if r["rebuilt_before_queue_change"] == "yes"}, set(names)


def check_builds(prebuilt, all_modules, solution_output):
    logs = json.loads(gzip.decompress((here / "build.log.json.gz").read_bytes()))
    pattern = r"\] Built (ResearchAtlas\.[\w.]+)\s"
    require(all("Build completed successfully" in s for s in logs.values()), "early builds")
    first = {m for s in logs.values() for m in re.findall(pattern, s)}
    last = set(re.findall(pattern, solution_output))
    require(first == prebuilt and last == all_modules - prebuilt, "isolated module coverage")
    print(f"Isolated module builds in Lake logs and comparator: {len(first)} + {len(last)}")


def check_dependencies():
    pins = json.loads((src / "lake-manifest.json").read_text())["packages"]
    dep = src / "vendor/dependency"
    receipts = json.loads((dep / "manifest.json").read_text())
    revisions = {r["package"]: r["revision"] for r in receipts}
    require({p["name"]: p["rev"] for p in pins} ==
            {k: v for k, v in revisions.items() if k != "lean4"}, "Lake dependency revisions")
    version = (here / "version.log").read_text()
    toolchain = (src / "lean-toolchain").read_text().strip().split(":v")[-1]
    require(revisions["lean4"] in version and toolchain in version, "Lean version")
    for r in receipts:
        require(sha(dep / r["file"]) == r["sha256"], r["package"])
    for key in ("moment", "commute", "dlmf"):
        folder = src / "vendor" / key
        require(sha(folder / "LICENSE") in (folder / "ORIGIN").read_text(), key)
    print(f"Lake package revisions: {len(pins)}. Local license files match.")


def check_audit(program="Audit.lean", log="audit.log"):
    lines = (here / log).read_text()
    requests = re.findall(r"^#print axioms ([\w.]+)", (here / program).read_text(), re.M)
    printed = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", lines)
    require(len(printed) == len(requests) and printed, "audit output length")
    for (name, axioms), asked in zip(printed, requests):
        require(name == asked or name.endswith("." + asked), asked)
        require(set(a.strip() for a in axioms.split(",")) == allowed, name)
    for key in (["one"] if program == "ScalarAudit.lean" else ["one", "two"]):
        target = json.loads((here / (key + ".json")).read_text())["theorem_names"][0]
        require(target in {n for n, _ in printed}, target)
    if program != "ScalarAudit.lean":
        for strong in ["TwoLoop.coefficient_gt", "TwoLoop.strict_mixed"]:
            require(any(n.endswith("." + strong) for n, _ in printed), strong)
    print(f"Recorded transitive axiom lists checked in {log}: {len(printed)}")


def check_report():
    summary = json.loads((here / "two.summary.json").read_text())
    raw = gzip.decompress((here / summary["raw_report"]).read_bytes())
    require(hashlib.sha256(raw).hexdigest() == summary["uncompressed_sha256"], "raw report")
    require(len(raw) == summary["uncompressed_bytes"], "raw report length")
    require(sha(src.parent / "input/TwoLoop.lean") ==
            summary["comparison_target_source_sha256"], "challenge file")
    data = json.loads(raw)
    for k in ["version", "judgement", "sandboxed"]:
        require(summary[k] == data[k], k)
    require(summary["config"] == data["report"]["config"], "summary config")
    report = data["report"]
    config = json.loads((here / "two.json").read_text())
    for key, expected in config.items():
        require(report["config"][key] == expected, key)
    require(config["definition_names"] == [] and len(config["theorem_names"]) == 1, "scope")
    require(summary["exit_code"] == 0, "exit code")
    require(set(config["permitted_axioms"]) == allowed, "allowed axioms")
    require(data["judgement"] == "accepted", "verdict")
    for key in ["resolve_dependencies", "build_challenge", "build_solution", "export_challenge",
                "export_solution", "compare_statements", "check_axioms"]:
        require(report[key]["judgement"] == summary["step"][key] == "success", key)
    require(report["kernel_reports"]["Lean default"]["judgement"] ==
            summary["kernel"]["Lean default"] == "success", "kernel")
    print(f"Recorded two-loop comparator judgement: accepted. Sandboxed: {data['sandboxed']}")
    return report["build_solution"]["output"]["proc"]["stdout"]


if __name__ == "__main__":
    check_input()
    early, modules = check_modules()
    check_dependencies()
    check_audit()
    check_audit("Target.lean", "target.log")
    check_audit("ScalarAudit.lean", "scalar.log")
    check_builds(early, modules, check_report())
    print("Receipt consistency only. No Lean process was launched.")
