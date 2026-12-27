"""Offline smoke tests. Run with the same --root checkout as build_catalogue.py."""
import argparse
import re
import tempfile
from pathlib import Path

from build_catalogue import CUSTOM, generate, read, verified_materials
import hashlib
import json


def test_catalogue(root):
    with tempfile.TemporaryDirectory() as work:
        staging = Path(work)
        pages = generate(root, staging, None)
        papers = read(root / "website/data/publications.json")["papers"]
        assert len(pages) == len(papers) + 2
        listing = pages["papers/README.md"]
        for code, paper in papers.items():
            path = "papers/" + code + "/README.md"
            assert paper["science"]["summary"]["en"] in listing
            assert paper["publication"]["releases"][-1]["version_doi"] in pages[path]
            if code in {"P04", "P52"}:
                assert pages[path] == (root / path).read_text(encoding="utf-8")
        for path, body in pages.items():
            for href in re.findall(r"\]\(([^)]+)\)", body):
                if href.startswith("https://"):
                    continue
                target = (staging / path).parent / href
                if href.endswith("/"):
                    target = target / "README.md"
                key = target.resolve().relative_to(staging).as_posix()
                assert key in pages or (root / key).is_file(), (path, href)
        code = next(f"P{i:02}" for i in range(99, -1, -1) if f"P{i:02}" not in papers)
        draft = dict(code=code, title="Example unpublished manuscript", area="harmonic",
                     summary="Sample of an unpublished record.", formal_scope="Draft scope")
        preview = generate(root, staging, draft)
        for key in ("papers/README.md", "formal/README.md"):
            assert draft["title"] in preview[key] and draft["title"] not in pages[key]
            assert "Private preview" in preview[key]
        for output, bad in [(root, draft), (staging, dict(draft, code="P01")),
                            (staging, dict(draft, code="../example"))]:
            try:
                generate(root, output, bad)
            except ValueError:
                continue
            raise AssertionError("Invalid preview was accepted")
        # A manually supplied companion page remains intact across regeneration.
        sample = staging / "sample"
        for path in ["website/data/publications.json", "website/data/reader_pages.json",
                     "papers/P04/README.md", "papers/P52/README.md"]:
            (sample / path).parent.mkdir(exist_ok=True, parents=True)
            (sample / path).write_bytes((root / path).read_bytes())
        custom = "papers/P01/README.md"
        (sample / custom).parent.mkdir(parents=True)
        text = CUSTOM + "\n" + pages[custom] + "\nEditorial note\n"
        (sample / custom).write_text(text, encoding="utf-8")
        assert generate(sample, staging, None)[custom] == text
        bundle = staging / "papers" / code
        bundle.mkdir(parents=True)
        pdf = b"%PDF-1.7 synthetic test"
        record = {"version_doi": "sample", "pdf": {"filename": "test.pdf", "size_bytes": len(pdf),
                  "md5": hashlib.md5(pdf, usedforsecurity=False).hexdigest()}}
        manifest = {"version_doi": "sample", "files": []}
        for filename, data in [("test.pdf", pdf), ("test.tex", b"sample")]:
            (bundle / filename).write_bytes(data)
            manifest["files"].append(dict(path=filename, label=filename, bytes=len(data),
                                          sha256=hashlib.sha256(data).hexdigest()))
        (bundle / "materials.json").write_text(json.dumps(manifest))
        assert len(verified_materials(staging, code, record)) == 2
        (bundle / "test.tex").write_bytes(b"edited")
        try:
            verified_materials(staging, code, record)
        except ValueError:
            pass
        else:
            raise AssertionError("A changed TeX source passed verification")
        print(f"PASS: {len(papers)} publication records, navigation, preview isolation and custom pages")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    test_catalogue(parser.parse_args().root.resolve())
