#!/usr/bin/env python3
"""Generate legacy site views from the one authoritative publications.json v3.

Source of truth: website/data/publications.json.
Generated (untracked): website/data/papers.json and data/scholarly/part-NN.json.
Only already published Zenodo versions belong in the public source.
"""
from __future__ import annotations

import argparse
import json
import re
from datetime import date
from pathlib import Path
from urllib.parse import urlsplit

DOI = re.compile(r"10\.5281/zenodo\.([1-9][0-9]*)\Z")
CODE = re.compile(r"P[0-9]{2}\Z")
MD5 = re.compile(r"[0-9a-f]{32}\Z")
PDF = re.compile(r"P[0-9]{2}(?:v[1-9][0-9]*|_[A-Za-z0-9][A-Za-z0-9._-]*)?\.pdf\Z")
FILE = re.compile(r"P[0-9]{2}(?:v[1-9][0-9]*\.pdf|(?:_[A-Za-z0-9][A-Za-z0-9._-]*)?\.(?:pdf|zip))\Z")
AREA = {"extremal", "transport", "algebra", "harmonic", "statistics"}
MAX_PDF = 64 * 1024 * 1024
BATCH = 6
SITE = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def nonempty(value):
    return isinstance(value, str) and bool(value.strip())


def checked_date(value, description):
    require(nonempty(value), description + ": missing stored date")
    try:
        parsed = date.fromisoformat(value)
    except (TypeError, ValueError) as exc:
        raise ValueError(description + ": invalid stored ISO date") from exc
    require(parsed.isoformat() == value, description + ": noncanonical date")
    return parsed


def checked_doi(value, description, record_id=None):
    require(isinstance(value, str), description + ": DOI missing")
    match = DOI.fullmatch(value)
    require(match is not None, description + ": DOI format invalid")
    if record_id is not None:
        require(type(record_id) is int and record_id > 0,
                description + ": record_id must be positive integer")
        require(int(match.group(1)) == record_id,
                description + ": DOI and record_id disagree")


def bilingual(value, description):
    require(isinstance(value, dict) and set(value) == {"en", "ru"},
            description + ": expected exact en/ru pair")
    for language in ("en", "ru"):
        require(nonempty(value[language]),
                description + ": " + language + " text must be nonempty")


def unique_strings(value, description):
    require(isinstance(value, list) and bool(value),
            description + ": nonempty list expected")
    require(all(nonempty(item) for item in value),
            description + ": empty or nonstring item")
    require(len(value) == len(set(value)),
            description + ": duplicate item")


def checked_editorial_context(context, code, curated_on):
    require(isinstance(context, dict) and
            set(context) == {"as_of", "text", "sources"},
            code + ": invalid editorial context")
    checked = checked_date(context["as_of"], code + ": context as_of")
    require(checked <= checked_date(curated_on, "curated_on"),
            code + ": context is newer than catalogue verification")
    bilingual(context["text"], code + ": context text")
    sources = context["sources"]
    require(isinstance(sources, list) and bool(sources),
            code + ": context needs sources")
    for source in sources:
        require(isinstance(source, dict) and set(source) == {"label", "url"}
                and nonempty(source["label"]) and nonempty(source["url"]),
                code + ": invalid context source")
        url = source["url"]
        parsed = urlsplit(url)
        require(parsed.scheme == "https" and parsed.hostname and
                parsed.username is None and parsed.password is None and
                not any(char.isspace() for char in url),
                code + ": context source must be a public HTTPS URL")


def checked_pdf(pdf, code):
    """Validate optional historical or mandatory latest PDF metadata."""
    require(isinstance(pdf, dict), code + ": PDF metadata missing")
    name = pdf.get("filename")
    require(isinstance(name, str) and PDF.fullmatch(name) and
            name.startswith(code),
            code + ": invalid PDF basename")
    require(isinstance(pdf.get("md5"), str) and MD5.fullmatch(pdf["md5"]),
            code + ": PDF MD5 required")
    require(type(pdf.get("size_bytes")) is int and
            1000 < pdf["size_bytes"] <= MAX_PDF,
            code + ": PDF size invalid")
    return pdf


def checked_release_files(files, pdf, code):
    """Validate an exact published file manifest, with the main PDF pinned twice."""
    require(isinstance(files, list) and bool(files), code + ": empty file manifest")
    seen, main = set(), []
    for entry in files:
        require(isinstance(entry, dict) and
                set(entry) == {"role", "filename", "md5", "size_bytes"},
                code + ": invalid file manifest entry")
        role, name = entry["role"], entry["filename"]
        require(role in {"main", "supplement", "reproducibility"},
                code + ": unknown publication file role")
        require(isinstance(name, str) and FILE.fullmatch(name) and
                (name.startswith(code + "_") or (role == "main" and name.startswith(code) and PDF.fullmatch(name))),
                code + ": unsafe or cross-paper filename")
        require(name not in seen, code + ": duplicate release file")
        seen.add(name)
        require((role == "reproducibility") == name.endswith(".zip"),
                code + ": incompatible publication role and extension")
        require(isinstance(entry["md5"], str) and MD5.fullmatch(entry["md5"]),
                code + ": invalid file MD5")
        require(type(entry["size_bytes"]) is int and
                1000 < entry["size_bytes"] <= MAX_PDF,
                code + ": invalid publication file size")
        if role == "main":
            main.append(entry)
    require(len(main) == 1, code + ": exactly one main PDF required")
    require(isinstance(pdf, dict) and
            all(main[0][key] == pdf.get(key)
                for key in ("filename", "md5", "size_bytes")),
            code + ": main file and primary PDF metadata disagree")


def project(publications):
    """Return the exact legacy shapes as deterministic derived views.

    Dates first_published_on/last_version_on are author-curated STORED values,
    never synthesized from a release list. Release dates only validate them.
    """
    require(isinstance(publications, dict) and
            publications.get("schema") == "cf-publications/v3",
            "Expected publications schema v3")
    require(nonempty(publications.get("source_repo")), "source_repo missing")
    checked_date(publications.get("curated_on"), "curated_on")
    require(isinstance(publications.get("editorial_policy"), dict),
            "editorial_policy missing")
    require(nonempty(publications.get("scholarly_verified_scope")),
            "scholarly_verified_scope missing")
    all_papers = publications.get("papers")
    require(isinstance(all_papers, dict) and bool(all_papers),
            "No canonical papers")

    rows, detailed = [], {}
    all_concepts, all_versions, all_record_ids = set(), set(), set()
    for code, paper in all_papers.items():
        require(isinstance(code, str) and CODE.fullmatch(code),
                "Invalid P-ID: " + str(code))
        require(isinstance(paper, dict), code + ": invalid record")
        identity = paper.get("identity")
        science = paper.get("science")
        pub = paper.get("publication")
        require(all(isinstance(v, dict) for v in (identity, science, pub)),
                code + ": identity/science/publication blocks required")

        title = identity.get("title")
        require(nonempty(title), code + ": published title missing")
        display_title = identity.get("catalogue_title", title)
        require(nonempty(display_title), code + ": catalogue title invalid")
        require(identity.get("area") in AREA, code + ": unknown science area")
        unique_strings(identity.get("topics"), code + ": topics")
        unique_strings(identity.get("keywords"), code + ": keywords")
        require(nonempty(identity.get("title_ru")) and re.search(r"[А-Яа-яЁё]", identity["title_ru"]),
                code + ": Russian title required")
        for field in ("topics", "keywords"):
            unique_strings(identity.get(field + "_ru"), code + ": " + field + " in Russian")
            require(len(identity[field + "_ru"]) == len(identity[field]),
                    code + ": bilingual " + field + " count differs")
        bilingual(science.get("summary"), code + ": summary")
        require(nonempty(science.get("abstract_html")),
                code + ": approved abstract missing")
        require(nonempty(science.get("abstract_html_ru")) and
                re.search(r"[А-Яа-яЁё]", science["abstract_html_ru"]),
                code + ": complete Russian abstract required")
        featured = science.get("selected_result")
        if featured is not None:
            require(isinstance(featured, dict) and set(featured) == {"title", "text", "formula"},
                    code + ": invalid selected result")
            bilingual(featured["title"], code + ": selected result title")
            bilingual(featured["text"], code + ": selected result text")
            require(nonempty(featured["formula"]), code + ": selected result formula missing")
        if "editorial_context" in paper:
            checked_editorial_context(paper["editorial_context"], code,
                                      publications["curated_on"])
        results = science.get("results")
        require(isinstance(results, list) and len(results) == 3,
                code + ": exactly three checked scientific results required")
        for i, item in enumerate(results):
            require(isinstance(item, dict) and nonempty(item.get("evidence")),
                    code + ": evidence label missing for result " + str(i+1))
            bilingual({"en": item.get("en"), "ru": item.get("ru")},
                      code + ": result " + str(i+1))
        source_id = science.get("results_source_record_id")
        require(type(source_id) is int and source_id > 0,
                code + ": results source must reference a published version")

        require(pub.get("status") == "published",
                code + ": drafts must never enter public catalogue")
        concept = pub.get("concept_doi")
        checked_doi(concept, code + ": concept DOI")
        require(concept not in all_concepts, code + ": duplicate concept DOI")
        all_concepts.add(concept)

        first = checked_date(pub.get("first_published_on"),
                             code + ": stored first_published_on")
        last = checked_date(pub.get("last_version_on"),
                            code + ": stored last_version_on")
        require(first <= last, code + ": stored dates reversed")
        releases = pub.get("releases")
        require(isinstance(releases, list) and bool(releases),
                code + ": published release history missing")
        index = pub.get("version_index")
        require(type(index) is int and index == len(releases),
                code + ": release history must match verified version_index")
        require(nonempty(pub.get("version_index_evidence")),
                code + ": version_index_evidence missing")
        require(isinstance(pub.get("changes"), list),
                code + ": changes must be a list")
        source_path = pub.get("source_path")
        if source_path is not None:
            require(isinstance(source_path, str) and
                    re.fullmatch(r"papers/[A-Za-z0-9][A-Za-z0-9/_-]*", source_path) and
                    ".." not in source_path,
                    code + ": invalid public source path")

        dates, release_ids = [], set()
        for i, version in enumerate(releases):
            require(isinstance(version, dict),
                    code + ": malformed release")
            rec_id = version.get("record_id")
            checked_doi(version.get("version_doi"),
                        code + ": version DOI", rec_id)
            when = checked_date(version.get("published_on"),
                                code + ": release date")
            if "record_created_on" in version:
                checked_date(version["record_created_on"],
                             code + ": Zenodo record creation date")
            dates.append(when)
            require(rec_id not in release_ids and rec_id not in all_record_ids,
                    code + ": repeated published record ID")
            require(version["version_doi"] not in all_versions,
                    code + ": repeated Version DOI")
            release_ids.add(rec_id)
            all_record_ids.add(rec_id)
            all_versions.add(version["version_doi"])
            if "pdf" in version:
                checked_pdf(version["pdf"], code)
                name = version["pdf"]["filename"]
                if name.startswith(code + "v"):
                    require(name == f"{code}v{i+1}.pdf",
                            code + ": PDF version differs from release index")
            if "files" in version:
                checked_release_files(version["files"], version.get("pdf"), code)
        require(dates == sorted(dates),
                code + ": releases must be ordered by publication date")
        require(dates[0] == first and dates[-1] == last,
                code + ": stored first/last dates differ from verified history")
        require(source_id in release_ids,
                code + ": results must cite a published record in this lineage")

        latest = releases[-1]
        abstract_source_id = science.get("abstract_source_record_id",
                                         latest["record_id"])
        require(type(abstract_source_id) is int and
                abstract_source_id in release_ids,
                code + ": abstract must cite a published record in this lineage")
        history = [{key: version[key]
                    for key in ("version_doi", "published_on", "record_created_on")
                    if key in version} for version in releases]
        pdf = checked_pdf(latest.get("pdf"), code)
        name = pdf["filename"]
        require(nonempty(latest.get("license")),
                code + ": latest license missing")

        # Front-end fields are generated, never independently edited.
        row = {
            "code": code,
            "title": display_title,
            "title_ru": identity["title_ru"],
            "summary": science["summary"],
            "topics": identity["topics"],
            "topics_ru": identity["topics_ru"],
            "status": pub["status"],
            "version_doi": latest["version_doi"],
            "concept_doi": concept,
            "changes": pub["changes"],
            "area": identity["area"],
            "highlights": results,
            "highlights_source_doi": "10.5281/zenodo." + str(source_id),
            # Explicitly copied from stored fields, not derived.
            "first_published_on": pub["first_published_on"],
            "last_version_on": pub["last_version_on"],
            "published_on": pub["last_version_on"],
            "version_index": index,
            "version_index_evidence": pub["version_index_evidence"],
            "published_version_dois": [v["version_doi"] for v in releases],
            "releases": history,
        }
        if featured is not None:
            row["selected_result"] = featured
        if "record_created_on" in latest:
            row["record_created_on"] = latest["record_created_on"]
        if "editorial_context" in paper:
            row["editorial_context"] = paper["editorial_context"]
        if source_path:
            row["source_path"] = source_path
        else:
            row["record_url"] = "https://zenodo.org/records/" + str(latest["record_id"])
            row["pdf_filename"] = name
        rows.append(row)
        detailed[code] = {
            "title": title,
            "title_ru": identity["title_ru"],
            "description_html": science["abstract_html"],
            "description_html_ru": science["abstract_html_ru"],
            "description_source_doi": "10.5281/zenodo." + str(abstract_source_id),
            "keywords": identity["keywords"],
            "keywords_ru": identity["keywords_ru"],
            "publication_date": pub["last_version_on"],
            "version_doi": latest["version_doi"],
            "concept_doi": concept,
            "pdf_filename": name,
            "pdf_md5": pdf["md5"],
            "pdf_size": pdf["size_bytes"],
            "files": latest.get("files", [{
                "role": "main", "filename": name,
                "md5": pdf["md5"], "size_bytes": pdf["size_bytes"]
            }]),
            "license": latest["license"],
            "record_id": latest["record_id"],
            "releases": history,
        }
        if "record_created_on" in latest:
            detailed[code]["record_created_on"] = latest["record_created_on"]

    catalog = {
        "schema": "cf-publications-public/v1",
        "source_repo": publications["source_repo"],
        "last_curated_on": publications["curated_on"],
        "papers": rows,
        "highlights_editorial_policy": publications["editorial_policy"],
    }
    parts = [
        {
            "schema": 1,
            "verified_scope": publications["scholarly_verified_scope"],
            "papers": dict(list(detailed.items())[i:i + BATCH]),
        }
        for i in range(0, len(detailed), BATCH)
    ]
    return catalog, parts


def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def materialize(source, root):
    publications = json.loads(source.read_text(encoding="utf-8"))
    catalog, parts = project(publications)  # validate all before touching files
    data = root / "data"
    target = data / "scholarly"
    target.mkdir(parents=True, exist_ok=True)
    (data / "papers.json").write_bytes(encode(catalog))
    filenames = set()
    for i, part in enumerate(parts, start=1):
        name = f"part-{i:02d}.json"
        filenames.add(name)
        (target / name).write_bytes(encode(part))
    for stale in target.glob("part-*.json"):
        if stale.name not in filenames:
            stale.unlink()
    return len(catalog["papers"]), len(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path,
                        default=SITE / "data/publications.json")
    parser.add_argument("--destination", type=Path, default=SITE)
    parser.add_argument("--check-only", action="store_true",
                        help="Validate the canonical source without writing views")
    args = parser.parse_args()
    if args.check_only:
        n, parts = project(json.loads(args.source.read_text(encoding="utf-8")))
        print(f"Canonical v3 valid: {len(n['papers'])} published papers; {len(parts)} derived shards")
    else:
        count, shards = materialize(args.source, args.destination)
        print(f"Materialized {count} published papers and {shards} transient scholarly shards")


if __name__ == "__main__":
    main()
