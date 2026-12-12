"""Summarize the two solution import closures without compiling anything."""
import json
from pathlib import Path
import re

project = Path(__file__).resolve().parents[2] / "output"
root = "ResearchAtlas.Atlas0038SixPointCompleteMonotonicity"
local = {str(p.relative_to(project).with_suffix("")).replace("/", "."): p
         for p in (project / "ResearchAtlas").rglob("*.lean")}


def extract(name):
    return set(re.findall(r"^(?:public )?import (ResearchAtlas\.[\w.]+)", local[name].read_text(), re.M))


def closure(entry):
    used = set()
    pending = [root + "." + entry]
    while pending:
        name = pending.pop()
        if name in used:
            continue
        used.add(name)
        pending.extend(extract(name))
    return used


def total(names):
    return {"modules": len(names), "physical_lines": sum(
        len(local[n].read_bytes().splitlines()) for n in names)}


def select(*names):
    return {root + "." + name for name in names}


def main():
    one = closure("OneLoop.Solution")
    two = closure("TwoLoop.Solution")
    definitions = select("Definition", "OneLoop.Definition", "TwoLoop.Definition")
    inherited = select("Polylog", "Sign")
    base = definitions | inherited
    adapted = select("TwoLoop.MomentFermi", "TwoLoop.ScalarBase", "TwoLoop.Commute")
    result = {
        "definition": total(definitions),
        "inherited": total(inherited),
        "one_loop_with_shared": total(one - base),
        "two_loop_with_shared": total(two - base),
        "one_loop_only": total(one - two - base),
        "two_loop_only": total(two - one - base),
        "shared_new": total((one & two) - base),
        "new_union": total((one | two) - base),
        "mixed_adaptation_subset_of_new_union": total(adapted & (one | two)),
        "outside_both": total(local.keys() - (one | two)),
        "all_lean_in_output_library": total(local),
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
