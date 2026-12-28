"""Rebuild the local Lean sources with a built Mathlib v4.14.0 and compare the axiom reports."""
import argparse
import concurrent.futures as cf
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

root = Path(__file__).resolve().parent
sources = {p.stem: p for p in (root / "lean").glob("*.lean")}
allowed = {"Classical.choice", "propext", "Quot.sound"}
reports = root / "logs" / "axioms.tsv"


def inventory():
    deps = {}
    for name, file in sources.items():
        text = file.read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import\s+([\w.]+)", text, re.M))
        deps[name] = {m for m in deps[name] if m.split(".")[0] not in {"Lean", "Init", "Mathlib"}}
        if deps[name] - sources.keys():
            raise ValueError(f"{name} has missing imports {deps[name] - sources.keys()}")
        if re.search(r"\b(sorry|admit|sorryAx|native_decide)\b|^\s*axiom\s+", text, re.M):
            raise ValueError(f"unapproved source construct in {name}")
    seen = set()
    while ready := {k for k in deps if k not in seen and deps[k] <= seen}:
        seen.update(ready)
    if seen != sources.keys():
        raise ValueError("cyclic imports")
    return deps


def parse(name, output):
    rows = []
    for line in output.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
        if not m:
            continue
        axioms = set(m[2].split(", ")) if m[2] else set()
        if axioms - allowed:
            raise ValueError((name, m[1], sorted(axioms)))
        rows.append((name, m[1], ", ".join(sorted(axioms)) or "-"))
    expected = len(re.findall(r"^#print axioms\s+", sources[name].read_text(encoding="utf-8"), re.M))
    if len(rows) != expected:
        raise ValueError((name, len(rows), expected))
    return rows


def table(rows):
    return "module\tdeclaration\taxioms\n" + "".join("\t".join(row) + "\n" for row in sorted(rows))


def build(lib, jobs):
    deps = inventory()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.14.0," not in version:
        raise RuntimeError(version)
    paths = [lib / ".lake/build/lib"] + sorted(lib.glob(".lake/packages/*/.lake/build/lib"))
    if not (paths[0] / "Mathlib/NumberTheory/LSeries/RiemannZeta.olean").is_file():
        raise FileNotFoundError("Provide the root of a built Mathlib v4.14.0 checkout.")
    print(version, flush=True)
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory() as work:
        dest = Path(work)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [dest, *paths])), LEAN_NUM_THREADS="2")
        for f in sources.values():
            shutil.copyfile(f, dest / f.name)

        def one(name):
            result = subprocess.run(["lean", "-s32768", "-j2", "-DwarningAsError=true",
                                     "-o", name + ".olean", name + ".lean"],
                                    cwd=dest, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError(f"{name} failed\n{result.stdout[-3000:]}")
            return parse(name, result.stdout)

        done, running, results = set(), {}, []
        heavy = {"Tiny5"}
        with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
            while len(done) < len(deps):
                for name in sorted(deps):
                    if len(running) >= jobs:
                        break
                    if name in done or name in running.values() or not deps[name] <= done:
                        continue
                    if name in heavy and heavy.intersection(running.values()):
                        continue
                    running[pool.submit(one, name)] = name
                if not running:
                    raise RuntimeError("no ready module")
                for f in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
                    name = running.pop(f)
                    results.extend(f.result())
                    done.add(name)
                    print(f"{len(done)}/{len(deps)} {name}", flush=True)
    if table(results) != reports.read_text(encoding="utf-8"):
        raise ValueError("axiom reports differ")
    print(f"PASS {len(done)} modules, {len(results)} axiom queries, {time.monotonic()-t0:.1f} seconds")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    build(args.mathlib.resolve(), args.jobs)
