"""Verify the P01 release offline. This is a file check, not a Lean compiler."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent
RELEASE = "P01-Lean-1.0.0"


def require(condition, reason):
    if not condition:
        raise SystemExit("Failed: " + reason)


def check():
    manifest = ROOT / "SHA256SUMS"
    require(not manifest.is_symlink(), "manifest link")
    files = {"SHA256SUMS": manifest.read_bytes()}
    for line in files["SHA256SUMS"].decode("utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([a-zA-Z0-9_./-]+)", line)
        require(match, "checksum format")
        digest, name = match.groups()
        path = ROOT / name
        require(name not in files and path.is_file() and path.resolve() == path
                and ROOT in path.parents and path.relative_to(ROOT).as_posix() == name,
                "invalid path " + name)
        files[name] = path.read_bytes()
        require(hashlib.sha256(files[name]).hexdigest() == digest, name)
    require(len(files) == 216, "file count")
    modules = {name for name in files if name.startswith("CF/") and name.endswith(".lean")}
    require(len(modules) == 198 and modules == {
        p.relative_to(ROOT).as_posix() for p in (ROOT / "CF").rglob("*.lean")
    }, "proof module set")
    require(files["CF.lean"] == b"import CF.P01\n", "project entry point")
    require(files["lean-toolchain"].strip() == b"leanprover/lean4:v4.35.0", "Lean version")
    packages = json.loads(files["lake-manifest.json"])["packages"]
    require([p["rev"] for p in packages if p["name"] == "mathlib"]
            == ["f0b4c8150aa0dbc758aff1291410c5ae335aff3a"], "Mathlib revision")
    require(files["LICENSE"] == files["CF/P01/External/Diaz/LICENSE"]
            and b"license: Apache-2.0" in files["CITATION.cff"], "licence")
    data = json.loads(files["statements.json"])
    require([e["verbatim_blocks"] for e in data["editions"]] == [0, 17, 17]
            and data["article"] == "10.5281/zenodo.24300033", "article editions")
    rows = data["statements"]
    require(len(rows) == len({row["label"] for row in rows}) == 17, "statement count")
    targets = set()
    for row in rows:
        require(row["targets"], row["label"])
        for target in row["targets"]:
            name, number, decl = (target[k] for k in ("path", "line", "declaration"))
            require(name in modules, name)
            lines = files[name].decode("utf-8").splitlines()
            require(1 <= number <= len(lines) and
                    re.search(r"\b(?:theorem|lemma|def)\s+" + re.escape(decl) + r"\b",
                              lines[number - 1]), decl)
            targets.add((name, number, decl))
    require(len(targets) == 32, "declaration count")
    print("PASS 198 modules, 17 article statements, 32 declaration locations and 215 file hashes")
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zip", type=Path, help="write a reproducible source archive to a new file")
    args = parser.parse_args()
    files = check()
    if args.zip:
        with ZipFile(args.zip, "x") as archive:
            for name in sorted(files):
                info = ZipInfo(RELEASE + "/" + name, (2026, 12, 18, 0, 0, 0))
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                archive.writestr(info, files[name])
        print(hashlib.sha256(args.zip.read_bytes()).hexdigest(), args.zip.name)


if __name__ == "__main__":
    main()
