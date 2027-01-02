#!/usr/bin/env python3
"""Regression and adversarial checks for the single publication source."""
import copy
import json
from datetime import date, timedelta
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import materialize_publications as publications


class CanonicalCatalogueTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = ROOT / "data/publications.json"
        cls.doc = json.loads(cls.source.read_text(encoding="utf-8"))
        cls.catalog, cls.parts = publications.project(cls.doc)
        cls.scholar = {}
        for part in cls.parts:
            cls.scholar.update(part["papers"])

    def test_only_one_source_has_all_published_data(self):
        self.assertEqual(self.doc["schema"], "cf-publications/v3")
        self.assertGreaterEqual(len(self.doc["papers"]), 18)
        self.assertEqual(len(self.catalog["papers"]), len(self.doc["papers"]))
        self.assertEqual(len(self.parts), (len(self.doc["papers"]) + 5) // 6)
        self.assertEqual(set(self.doc["papers"]), set(self.scholar))
        self.assertEqual(sum(len(x["science"]["results"]) for x in
                             self.doc["papers"].values()), 3 * len(self.doc["papers"]))
        self.assertEqual({p["status"] for p in self.catalog["papers"]},
                         {"published"})
        self.assertEqual(len({p["concept_doi"] for p in
                              self.catalog["papers"]}), len(self.doc["papers"]))
        self.assertEqual(len({p["version_doi"] for p in
                              self.catalog["papers"]}), len(self.doc["papers"]))
        self.assertNotEqual(self.doc["papers"]["P01"]["identity"]["title"],
                            self.doc["papers"]["P01"]["identity"]["catalogue_title"])

    def test_all_published_papers_have_complete_russian_copy(self):
        for code, paper in self.doc["papers"].items():
            identity, science = paper["identity"], paper["science"]
            self.assertRegex(identity["title_ru"],r"[А-Яа-яЁё]")
            self.assertEqual(len(identity["keywords"]),len(identity["keywords_ru"]))
            self.assertEqual(len(identity["topics"]),len(identity["topics_ru"]))
            self.assertRegex(science["abstract_html_ru"],r"[А-Яа-яЁё]")
            self.assertNotEqual(science["abstract_html"],science["abstract_html_ru"])
        for owner,field in (("identity","title_ru"),("identity","keywords_ru"),
                            ("identity","topics_ru"),("science","abstract_html_ru")):
            bad=copy.deepcopy(self.doc)
            del bad["papers"]["P10"][owner][field]
            with self.subTest(field=field), self.assertRaises(ValueError):
                publications.project(bad)

    def test_stored_dates_are_not_synthesized(self):
        for code, p in self.doc["papers"].items():
            pub = p["publication"]
            self.assertEqual(pub["first_published_on"],
                             pub["releases"][0]["published_on"], code)
            self.assertEqual(pub["last_version_on"],
                             pub["releases"][-1]["published_on"], code)
            legacy = next(x for x in self.catalog["papers"]
                          if x["code"] == code)
            self.assertEqual(legacy["first_published_on"],
                             pub["first_published_on"])
            self.assertEqual(legacy["last_version_on"],
                             pub["last_version_on"])
        for field in ("first_published_on", "last_version_on"):
            bad = copy.deepcopy(self.doc)
            bad["papers"]["P01"]["publication"][field] = "2026-09-29"
            with self.subTest(field=field), self.assertRaises(ValueError):
                publications.project(bad)

    def test_release_lineage_and_results_provenance(self):
        for code in ("P01", "P02", "P03"):
            paper = self.doc["papers"][code]
            self.assertGreaterEqual(paper["publication"]["version_index"], 2)
            self.assertGreaterEqual(len(paper["publication"]["releases"]), 2)
            self.assertEqual(paper["publication"]["releases"][0]["record_id"],
                             {"P01": 23021780, "P02": 23022043,
                              "P03": 23022245}[code])
        for code, paper in self.doc["papers"].items():
            self.assertIn(paper["science"]["results_source_record_id"],
                          {r["record_id"] for r in
                           paper["publication"]["releases"]}, code)

    def test_rejects_draft_swapped_doi_and_corrupt_pdf(self):
        for mutation in ("draft", "doi", "pdf", "results", "source"):
            bad = copy.deepcopy(self.doc)
            paper = bad["papers"]["P12"]
            if mutation == "draft":
                paper["publication"]["status"] = "draft"
            elif mutation == "doi":
                paper["publication"]["releases"][-1]["version_doi"] = (
                    "10.5281/zenodo.99999999")
            elif mutation == "pdf":
                paper["publication"]["releases"][-1]["pdf"]["md5"] = "bad"
            elif mutation == "results":
                paper["science"]["results"] = []
            else:
                paper["science"]["results_source_record_id"] = 99999999
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                publications.project(bad)

    def test_abstract_provenance_must_stay_within_published_lineage(self):
        for source_id in (True, 99999999, 23355597):
            bad = copy.deepcopy(self.doc)
            bad["papers"]["P01"]["science"]["abstract_source_record_id"] = source_id
            with self.subTest(source_id=source_id), self.assertRaises(ValueError):
                publications.project(bad)
        # Existing entries need no invented source migration: the default is
        # their current published description, independent of older results.
        doc = copy.deepcopy(self.doc)
        doc["papers"]["P01"]["science"].pop("abstract_source_record_id", None)
        _, parts = publications.project(doc)
        detail = next(part["papers"]["P01"] for part in parts
                      if "P01" in part["papers"])
        self.assertEqual(detail["description_source_doi"], detail["version_doi"])

    def test_record_creation_date_is_optional_and_separate(self):
        doc = copy.deepcopy(self.doc)
        latest = doc["papers"]["P01"]["publication"]["releases"][-1]
        latest.pop("record_created_on", None)
        catalog, parts = publications.project(doc)
        row = next(p for p in catalog["papers"] if p["code"] == "P01")
        detail = next(part["papers"]["P01"] for part in parts
                      if "P01" in part["papers"])
        self.assertNotIn("record_created_on", row)
        self.assertNotIn("record_created_on", detail)
        self.assertEqual(row["published_on"], latest["published_on"])
        for invalid in ("2026-11-31", "2026-1-7", "2026-11-27T19:02:01Z", None):
            latest["record_created_on"] = invalid
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                publications.project(doc)

    def test_generated_views_match_canonical_source(self):
        path = ROOT / "data/papers.json"
        self.assertTrue(path.is_file(), "Run materialize_publications.py first")
        site = json.loads(path.read_text(encoding="utf-8"))
        self.assertEqual(site, self.catalog)
        for n, part in enumerate(self.parts, 1):
            out = ROOT / f"data/scholarly/part-{n:02d}.json"
            self.assertEqual(json.loads(out.read_text(encoding="utf-8")), part)
        with tempfile.TemporaryDirectory() as temp:
            dest = Path(temp)
            count, shards = publications.materialize(self.source, dest)
            self.assertEqual((count, shards),
                             (len(self.doc["papers"]), len(self.parts)))
            self.assertEqual(json.loads(
                (dest / "data/papers.json").read_text(encoding="utf-8")),
                self.catalog)
            stale = dest / "data/scholarly/part-99.json"
            stale.write_text("{}", encoding="utf-8")
            publications.materialize(self.source, dest)
            self.assertFalse(stale.exists())

    def test_p12_public_version_and_files_remain_unchanged(self):
        history = self.doc["papers"]["P12"]["publication"]["releases"]
        old = next(r for r in history if r["record_id"] == 23355669)
        self.assertEqual(old["pdf"]["filename"], "P12_CF_V6_S8.pdf")
        self.assertEqual(old["pdf"]["size_bytes"], 485042)
        self.assertEqual(old["pdf"]["md5"],
                         "1590c32efb3165b4dabfe9daf856aede")
        self.assertEqual(self.doc["papers"]["P12"]["publication"]
                         ["first_published_on"], "2026-10-14")

    def test_new_version_retains_previous_verified_pdf(self):
        # Synthetic local record only: no Zenodo write or public catalogue edit.
        doc = copy.deepcopy(self.doc)
        pub = doc["papers"]["P12"]["publication"]
        synthetic_id = 1000000 + max(
            r["record_id"] for p in doc["papers"].values()
            for r in p["publication"]["releases"])
        synthetic_date = (date.fromisoformat(pub["last_version_on"]) +
                          timedelta(days=1)).isoformat()
        pub["releases"].append({
            "record_id": synthetic_id,
            "version_doi": "10.5281/zenodo." + str(synthetic_id),
            "published_on": synthetic_date,
            "license": "cc-by-4.0",
            "pdf": {
                "filename": "P12_CF_V8_R1.pdf",
                "md5": "a" * 32,
                "size_bytes": 4567,
            },
        })
        pub["last_version_on"] = synthetic_date
        pub["version_index"] = len(pub["releases"])
        pub["version_index_evidence"] = "Synthetic unit-test lineage"
        catalog, parts = publications.project(doc)
        p12 = next(p for p in catalog["papers"] if p["code"] == "P12")
        self.assertEqual(p12["version_doi"],
                         "10.5281/zenodo." + str(synthetic_id))
        self.assertEqual(p12["first_published_on"], "2026-10-14")
        self.assertEqual(p12["last_version_on"], synthetic_date)
        self.assertEqual(pub["releases"][0]["pdf"]["md5"],
                         "1590c32efb3165b4dabfe9daf856aede")
        self.assertEqual(len(parts), (len(self.doc["papers"]) + 5) // 6)
        # Historical PDF checksums remain evidence and must still be valid.
        pub["releases"][0]["pdf"]["md5"] = "bad"
        with self.assertRaises(ValueError):
            publications.project(doc)

    def test_synthetic_next_paper_scales_shards(self):
        # Use a currently unused P-ID so this test remains valid after P21.
        doc = copy.deepcopy(self.doc)
        code = next(f"P{i:02d}" for i in range(21, 100)
                    if f"P{i:02d}" not in doc["papers"])
        n = len(doc["papers"])
        fake = copy.deepcopy(doc["papers"]["P20"])
        rec_id, concept_id = 90000000 + n, 80000000 + n
        fake["identity"]["title"] = "Test-only synthetic new publication"
        fake["science"]["results_source_record_id"] = rec_id
        fake["publication"].update({
            "concept_doi": "10.5281/zenodo." + str(concept_id),
            "first_published_on": "2026-10-16",
            "last_version_on": "2026-10-16",
            "version_index": 1,
            "version_index_evidence": "Synthetic unit-test first version",
            "releases": [{
                "record_id": rec_id,
                "version_doi": "10.5281/zenodo." + str(rec_id),
                "published_on": "2026-10-16",
                "license": "cc-by-4.0",
                "pdf": {
                    "filename": code + "_CF_V8_R1.pdf",
                    "md5": "b" * 32,
                    "size_bytes": 5678,
                },
            }],
        })
        doc["papers"][code] = fake
        catalog, parts = publications.project(doc)
        self.assertEqual(len(catalog["papers"]), n + 1)
        self.assertEqual(len(parts), (n + 1 + 5) // 6)
        self.assertIn(code, parts[-1]["papers"])
        self.assertNotIn(code, self.doc["papers"])  # never alter source

    def test_published_october_release_evidence_in_v3(self):
        expected={
            "P12":(23406562,"2026-10-15","P12_CF_V7_R40.pdf",
                   563225,"5e34c689836a76c34d6c94541988f985"),
            "P21":(23406541,"2026-10-16","P21_CF_V7_R40.pdf",
                   396375,"fe5af3670f5c90739598a1a5e593c99e"),
            "P22":(23406545,"2026-10-16","P22_CF_V7_R40.pdf",
                   433198,"a5f5ce0aec29faf3660ddca7bb171f96"),
            "P27":(23406555,"2026-10-16","P27_CF_V7_R40.pdf",
                   472077,"13630a19f1bd509fcaa0c54b3f3dbb1a"),
        }
        self.assertGreaterEqual(len(self.doc["papers"]),21)
        self.assertGreaterEqual(len(self.doc["papers"]["P12"]["publication"]["releases"]),2)
        for code,(record,date,filename,size,checksum) in expected.items():
            paper=self.doc["papers"][code]
            releases=paper["publication"]["releases"]
            version=next(item for item in releases if item["record_id"]==record)
            self.assertEqual(version["version_doi"],f"10.5281/zenodo.{record}")
            self.assertEqual(version["published_on"],date)
            self.assertEqual(version["pdf"]["filename"],filename)
            self.assertEqual(version["pdf"]["size_bytes"],size)
            self.assertEqual(version["pdf"]["md5"],checksum)
            self.assertEqual(version["license"],"cc-by-4.0")
            self.assertEqual(len(paper["science"]["results"]),3)
            self.assertTrue(all(x["evidence"] for x in paper["science"]["results"]))
            self.assertTrue(paper["science"]["abstract_html"].startswith("<p>"))
            self.assertGreaterEqual(len(paper["identity"]["keywords"]),8)
        self.assertEqual(self.doc["papers"]["P12"]["publication"]
                         ["first_published_on"],"2026-10-14")
        self.assertGreaterEqual(self.doc["papers"]["P12"]["publication"]
                                ["last_version_on"],"2026-10-15")
        for code in ("P21","P22","P27"):
            self.assertEqual(self.doc["papers"][code]["publication"]
                             ["first_published_on"],"2026-10-16")

    def test_november_p04_and_p52_public_release_and_file_roles(self):
        p04 = self.doc["papers"]["P04"]
        pub = p04["publication"]
        self.assertGreaterEqual(pub["version_index"], 3)
        self.assertEqual([v["record_id"] for v in pub["releases"][:3]],
                         [23356092, 23427282, 24293935])
        last = pub["releases"][2]
        self.assertEqual(last["published_on"], "2026-11-17")
        self.assertEqual(last["pdf"]["filename"], "P04.pdf")
        self.assertEqual(last["pdf"]["size_bytes"], 501657)
        self.assertEqual(last["pdf"]["md5"], "99e409ba0d68d112aa545c3e9b2df21d")
        self.assertEqual([f["role"] for f in last["files"]],
                         ["main", "supplement", "reproducibility"])
        self.assertEqual([f["filename"] for f in last["files"]],
                         ["P04.pdf", "P04_GHZ_Companion.pdf",
                          "P04_Supplementary_Material.zip"])
        if pub["releases"][-1].get("files"):
            self.assertEqual(self.scholar["P04"]["files"], pub["releases"][-1]["files"])
        p52 = self.doc["papers"]["P52"]
        self.assertEqual(p52["publication"]["releases"][0]["record_id"], 24293937)
        self.assertEqual(p52["publication"]["concept_doi"],
                         "10.5281/zenodo.24293936")
        self.assertEqual(p52["publication"]["releases"][0]["pdf"]["md5"],
                         "4c53045f5a9be0e36ebd122ec63e5a32")
        self.assertIn("not a proof of the Riemann hypothesis",
                      p52["science"]["abstract_html"])
        for changed in ("md5", "filename", "role"):
            doc = copy.deepcopy(self.doc)
            f = doc["papers"]["P04"]["publication"]["releases"][2]["files"][0]
            if changed == "md5":
                f["md5"] = "a" * 32
            elif changed == "filename":
                f["filename"] = "P02.pdf"
            else:
                f["role"] = "supplement"
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                publications.project(doc)

    def test_p01_third_release_preserves_history_and_source_identity(self):
        p01 = self.doc["papers"]["P01"]
        pub = p01["publication"]
        self.assertEqual([v["record_id"] for v in pub["releases"][:3]],
                         [23021780, 23355587, 24300033])
        self.assertGreaterEqual(pub["version_index"], 3)
        self.assertEqual(pub["first_published_on"], "2026-09-28")
        third, latest = pub["releases"][2], pub["releases"][-1]
        self.assertEqual(third["published_on"], "2026-11-17")
        self.assertEqual(third["record_created_on"], "2026-11-27")
        self.assertEqual(third["pdf"], {
            "filename": "P01.pdf",
            "md5": "02e1ae3bb3b1df4e91aa225ddcf96fe6",
            "size_bytes": 373904,
        })
        self.assertEqual([f["filename"] for f in third["files"]],
                         ["P01.pdf", "P01_Source_and_Reproducibility.zip"])
        row = next(p for p in self.catalog["papers"] if p["code"] == "P01")
        detail = self.scholar["P01"]
        science = p01["science"]
        self.assertEqual(detail["description_source_doi"], "10.5281/zenodo." + str(
            science.get("abstract_source_record_id", latest["record_id"])))
        self.assertEqual(row["highlights_source_doi"], "10.5281/zenodo."
                         + str(science["results_source_record_id"]))
        for view in (row, detail):
            self.assertEqual(view.get("record_created_on"), latest.get("record_created_on"))
        self.assertEqual(len(detail["releases"]), len(pub["releases"]))

    def test_versioned_pdf_names_match_paper_and_release(self):
        for code,version,record in (("P01",4,25673753),("P53",1,25673778),("P13",2,25673762)):
            release=self.doc["papers"][code]["publication"]["releases"][version-1]
            self.assertEqual(release["record_id"],record)
            self.assertEqual(release["pdf"]["filename"],f"{code}v{version}.pdf")
            self.assertEqual(release["files"],[dict(role="main",**release["pdf"])])
        for name in ("P01v3.pdf","P01v0.pdf","P01v04.pdf","P02v4.pdf",
                     "P01v4.zip","P01v4.pdf.exe","P01v4/../x.pdf"):
            bad=copy.deepcopy(self.doc)
            release=bad["papers"]["P01"]["publication"]["releases"][3]
            release["pdf"]["filename"]=release["files"][0]["filename"]=name
            with self.subTest(name=name), self.assertRaises(ValueError):
                publications.project(bad)

    def test_json_schema_documents_stored_date_contract(self):
        schema = json.loads((ROOT / "data/publications.schema.json")
                            .read_text(encoding="utf-8"))
        self.assertEqual(schema["properties"]["schema"]["const"],
                         "cf-publications/v3")
        pub = schema["$defs"]["publication"]
        self.assertIn("first_published_on", pub["required"])
        self.assertIn("last_version_on", pub["required"])
        for name in ("first_published_on", "last_version_on"):
            self.assertIn("Stored", pub["properties"][name]["description"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
