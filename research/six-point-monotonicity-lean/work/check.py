"""Serial, incremental Lean elaboration with the existing Lake overrides.

Run work/check TwoLoop/Basic to elaborate a module and write its local olean,
work/check ../draft/.lake/Test.lean for a standalone probe, or work/check lake
build ResearchAtlas.... for a Lake target. Use Lake for final verification.
"""
import fcntl
import os
from pathlib import Path
import subprocess
import sys
import time

root = Path("ResearchAtlas/Atlas0038SixPointCompleteMonotonicity")
tmp = Path("../draft/.lake")
tmp.mkdir(parents=True, exist_ok=True)
args = sys.argv[1:]
if not args:
    raise SystemExit(__doc__)
with (tmp / "compile.lock").open("w") as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    start = time.monotonic()
    if args[0] == "lake":
        command = args
    else:
        cache = tmp / "search-path"
        if not cache.exists() or cache.stat().st_mtime < Path("lake-manifest.json").stat().st_mtime:
            result = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True)
            cache.write_text(result.strip())
        os.environ["LEAN_PATH"] = cache.read_text()
        command = ["lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
        if args[0].endswith(".lean") or args[0].startswith("-"):
            command.extend(args)
        else:
            src = root / (args[0] + ".lean")
            dst = Path(".lake/build/lib/lean") / src.with_suffix(".olean")
            dst.parent.mkdir(parents=True, exist_ok=True)
            command.extend(["-o", str(dst), str(src), *args[1:]])
    code = subprocess.call(command, pass_fds=(lock.fileno(),))
    with (tmp / "compile.log").open("a") as log:
        print(time.strftime("%FT%TZ", time.gmtime()), round(time.monotonic()-start, 2),
              code, *args, file=log)
    raise SystemExit(code)
