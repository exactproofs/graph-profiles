"""Check the article, its proof inventory and its finite witnesses without network access."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unicodedata

if not __debug__:
    raise RuntimeError("Enable assertions")
root = Path(__file__).resolve().parent
paper = "graph-profiles"
stems = (paper, paper + "-supplement")
expected = json.loads((root / "logs/reference.json").read_text(encoding="utf-8"))


def digest(data):
    return sha256(data).hexdigest()


def manifest():
    lines = (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    declared = set()
    for line in lines:
        code, name = line.split("  ", 1)
        p = root / name
        assert root in p.resolve().parents and p.is_file() and not p.is_symlink(), name
        assert name not in declared and digest(p.read_bytes()) == code, name
        declared.add(name)
    for folder in ("lean", "logs"):
        actual = {f.relative_to(root).as_posix() for f in (root / folder).rglob("*") if f.is_file()}
        assert actual == {k for k in declared if k.startswith(folder + "/")}, folder
    print("File digests checked", len(declared), flush=True)


def check_source(stem, text):
    assert digest(text.encode()) == expected["tex"][stem], stem + " TeX changed"
    labels = re.findall(r"\\label\{([^}]+)\}", text)
    if stem.endswith("-supplement"):
        # The topic macro creates a label from its first argument.
        assert r"\label{#1}" in text
        labels.remove("#1")
        labels.extend(re.findall(r"\\topic\{([a-z]+)\}", text))
    refs = re.findall(r"\\(?:eqref|ref|pageref)\{([^}]+)\}", text)
    assert len(labels) == len(set(labels)) and set(refs) <= set(labels), stem
    bib = re.findall(r"\\bibitem(?:\[[^\]]+\])?\{([^}]+)\}", text)
    keys = [k.strip() for v in re.findall(r"\\cite(?:\[[^\]]+\])?\{([^}]+)\}", text) for k in v.split(',')]
    assert len(bib) == len(set(bib)) and set(keys) == set(bib), set(keys)-set(bib)
    assert r"\documentclass[12pt,a4paper]{article}" in text
    assert set(re.findall(r"\\hyperref\[([^\]]+)\]",text)) <= set(labels)
    for file in re.findall(r"\\id\{(\w+\.lean)\}", text):
        assert (root / "lean" / file).is_file(), file


def pdf_text(file):
    from pypdf import PdfReader
    reader = PdfReader(file)
    pages = []
    for page in reader.pages:
        text = "".join(unicodedata.normalize("NFKC", page.extract_text()).split())
        assert len(text) > 100 and "??" not in text, file.name
        pages.append(digest(text.encode()))
    return pages


def check_pdfs(rebuild):
    for stem in stems:
        tex = root / (stem + ".tex")
        check_source(stem, tex.read_text(encoding="utf-8"))
        pdf = tex.with_suffix(".pdf")
        pages = expected["pages"][stem]
        assert pdf_text(pdf) == pages, stem + " printed text changed"
        if rebuild:
            with tempfile.TemporaryDirectory() as work:
                shutil.copyfile(tex, Path(work) / tex.name)
                cmd = ["tectonic", "--only-cached", "--keep-logs", tex.name]
                p = subprocess.run(cmd, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                if p.returncode:
                    raise RuntimeError(p.stdout[-1800:])
                log = (Path(work) / (stem+".log")).read_text(errors="replace")
                for token in ("Overfull", "Missing character:", "undefined references", "undefined citations"):
                    assert token not in log, (stem, token)
                assert pdf_text(Path(work)/pdf.name) == pages, stem + " rebuild differs"
        print(stem, len(pages), "pages checked", flush=True)


def proof_inventory():
    import runpy
    check = runpy.run_path(str(root / "check_lean.py"))
    names = check["inventory"]()
    assert len(names) == expected["modules"]
    with (root / "logs/axioms.tsv").open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    for row in rows:
        assert row["module"] in names
        assert set(row["axioms"].split(", ")) <= check["allowed"] | {"-"}
    assert len(rows) == expected["queries"]
    assert len({r["declaration"] for r in rows}) == expected["distinct"]
    for file, code in expected["formulations"].items():
        assert digest((root / "lean" / file).read_bytes()) == code, file
    for target in expected["endpoints"]:
        assert any(r["declaration"] == target for r in rows), target
    print("Inventory only", len(names), "local modules,", len(rows), "recorded axiom queries", flush=True)


def finite():
    for run in ['check_finite.py', 'check_certificates.py', 'check_window.py', 'spotchecks.py', 'check_variation.py', 'verify_rows.py']:
        subprocess.run([sys.executable, "-B", *run.split()], cwd=root, check=True)


def enumerate_rows():
    with tempfile.TemporaryDirectory() as work:
        for stem in ("rows", "ten"):
            out = Path(work) / (stem + ".json")
            with out.open("wb") as stream:
                subprocess.run(["node", stem + ".mjs"], cwd=root, stdout=stream, check=True)
            assert json.loads(out.read_bytes()) == json.loads((root/"logs"/out.name).read_bytes()), stem
        subprocess.run([sys.executable, "-B", "verify_rows.py", str(Path(work)/"rows.json"),
                        str(Path(work)/"ten.json")], cwd=root, check=True)



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true", help="recompile each TeX in isolation using cached Tectonic")
    parser.add_argument("--finite", action="store_true", help="repeat finite computations")
    args = parser.parse_args()
    manifest()
    proof_inventory()
    check_pdfs(args.rebuild)
    subprocess.run([sys.executable, "-B", "combine.py", "--check"], cwd=root, check=True)
    if args.finite:
        finite()
        enumerate_rows()
    print("PASS. Use check_lean.py separately for a clean kernel build.")


if __name__ == "__main__":
    main()
