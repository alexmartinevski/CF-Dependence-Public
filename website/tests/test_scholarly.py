#!/usr/bin/env python3
"""Regression suite for static scientific indexing; no network is needed."""
import hashlib
from html.parser import HTMLParser
import importlib.util
import json
from pathlib import Path
import re
import shutil
import tempfile
import unittest

ROOT=Path(__file__).resolve().parents[1]
REPO=ROOT.parent
spec=importlib.util.spec_from_file_location("scholar_build",ROOT/"tools/build_scholarly_pages.py")
scholar=importlib.util.module_from_spec(spec)
spec.loader.exec_module(scholar)


class Tags(HTMLParser):
    def __init__(self):
        super().__init__()
        self.tags=[]
    def handle_starttag(self,tag,attrs):
        self.tags.append((tag,dict(attrs)))


class ScholarlyIndexingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.papers,cls.metadata=scholar.load_data(ROOT)
        cls.temp=tempfile.TemporaryDirectory()
        cls.dest=Path(cls.temp.name)/"site"
        (cls.dest/"assets").mkdir(parents=True)
        for filename in ("site.css","scholar.js"):
            shutil.copyfile(ROOT/"assets"/filename,cls.dest/"assets"/filename)
        # No public network access and no fallback to older, unverified PDFs.
        scholar.build(ROOT,cls.dest,repo_root=Path(cls.temp.name)/"none",
                      fetch_pdfs=False)

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def test_runtime_language_switch(self):
        import subprocess
        subprocess.run(["node", str(ROOT/"tests/test_scholar_language.js")],check=True)

    def test_every_paper_has_unique_crawlable_html(self):
        self.assertGreaterEqual(len(self.papers),18)
        codes=set()
        for paper in self.papers:
            code=paper["code"];codes.add(code)
            source=self.metadata[code]
            path=self.dest/"publications"/code/"index.html"
            self.assertTrue(path.is_file(),code)
            text=path.read_text(encoding="utf-8")
            tags=Tags();tags.feed(text)
            metas={v["name"]:v["content"] for k,v in tags.tags
                   if k=="meta" and v.get("name")}
            self.assertEqual(metas["citation_title"],source["title"])
            self.assertEqual(metas["citation_author"],"Alexandr Martinevski")
            self.assertEqual(metas["citation_author_orcid"],
                             "https://orcid.org/0009-0000-4230-4414")
            self.assertEqual(metas["citation_doi"],source["version_doi"])
            self.assertEqual(metas["citation_publication_date"],
                             source["publication_date"].replace("-","/"))
            self.assertEqual(metas["citation_abstract_html_url"],
                             f"https://math.a-martinevski.com/publications/{code}/")
            self.assertNotIn("citation_pdf_url",metas)
            self.assertEqual(metas["robots"],"index,follow")
            self.assertIn('rel="canonical" href="https://math.a-martinevski.com/publications/'+code+'/"',text)
            self.assertIn('<h1 class="scholar-title">'+scholar.localized(source["title"],source["title_ru"])+"</h1>",text)
            self.assertIn('<div data-show-lang="ru" lang="ru" hidden>',text)
            self.assertIn(scholar.sanitized_abstract(source["description_html_ru"])[0],text)
            self.assertIn('data-ru="Все статьи"',text)
            self.assertIn('data-ru="Автор и ORCID"',text)
            for result in paper["highlights"]:
                self.assertIn(scholar.localized(result["en"],result["ru"],tag="li"),text)
            for en,ru in zip(source["keywords"],source["keywords_ru"],strict=True):
                self.assertIn(scholar.localized(en,ru,tag="li"),text)
            self.assertIn('class="scholar-author citation_author"',text)
            self.assertIn('id="abstract"',text)
            # Native MathML is emitted before crawling, without JS or CDNs.
            if 'class="math inline"' in source["description_html"]:
                self.assertIn("<math",text)
                self.assertNotIn('class="math inline">\\(',text)
            self.assertIn(scholar.sanitized_abstract(source["description_html"])[0],text)
            self.assertEqual(text.count("<h1"),1)
            self.assertIn("https://doi.org/"+source["version_doi"],text)
            self.assertIn("https://github.com/alexmartinevski/CF-Dependence-Public/tree/main/papers/"+code,text)
            self.assertIn("https://doi.org/"+source["concept_doi"],text)
            self.assertIn("https://orcid.org/0009-0000-4230-4414",text)
            self.assertIn('"@type":"ScholarlyArticle"',text)
            self.assertIn('"@id":"https://math.a-martinevski.com/author/#researcher"',text)
            self.assertIn("https://zenodo.org/records/"+str(source["record_id"])+"/files/",text)
            self.assertNotIn('Main contributions, ranked by scientific significance',text)
            self.assertNotIn('<script src="../../assets/site.js',text)
            self.assertIn("scholar.js?v=",text)
            self.assertIn("BibTeX",text)
            self.assertNotIn("journalTitle",text)
        self.assertEqual(len(codes),len(self.papers))
        self.assertNotIn("P05",codes)
        self.assertTrue({"P10","P54","P60"} <= set(codes))

    def test_external_context_does_not_rewrite_the_published_article(self):
        page=(self.dest/"publications/P52/index.html").read_text(encoding="utf-8")
        self.assertLess(page.index('id="research-context"'),page.index('id="abstract"'))
        self.assertIn("formally verified Lean proof",page)
        self.assertIn("формально проверенное доказательство",page)
        self.assertIn('href="https://leanprover-community.github.io/blog/posts/riemann-hypothesis/"',page)
        article=next(json.loads(value) for value in re.findall(
            r'<script type="application/ld\+json">(.*?)</script>',page,re.S)
            if json.loads(value).get("@type")=="ScholarlyArticle")
        self.assertEqual(article["datePublished"],self.metadata["P52"]["publication_date"])
        self.assertEqual(article["description"],
                         scholar.sanitized_abstract(self.metadata["P52"]["description_html"])[1])
        self.assertNotIn("Alpöge",article["description"])
        self.assertNotIn('id="research-context"',
                         (self.dest/"publications/P02/index.html").read_text(encoding="utf-8"))

    def test_p01_lean_companion_preserves_all_published_editions(self):
        page=(self.dest/"publications/P01/index.html").read_text(encoding="utf-8")
        self.assertLess(page.index('id="research-context"'),page.index('id="abstract"'))
        context=page.split('id="research-context"',1)[1].split('</aside>',1)[0]
        self.assertIn("17 statements in P01 v3",context)
        self.assertIn("17 утверждений P01 v3",context)
        self.assertIn("match verbatim in the TeX sources of v2 and v3",context)
        self.assertIn("дословно совпадают в исходниках TeX версий v2 и v3",context)
        self.assertIn("No separate correspondence is claimed for v1",context)
        self.assertIn("отдельное соответствие с кодом Lean не заявлено",context)
        self.assertRegex(context,r'href="https://github[.]com/alexmartinevski/CF-Dependence-Public/tree/[0-9a-f]{40}/formal/P01"')
        self.assertIn('href="https://math.a-martinevski.com/software/P01-Lean-1.0.0.zip"',context)
        for record in ("23021780","23355587","24300033"):
            self.assertIn('href="https://doi.org/10.5281/zenodo.'+record+'"',context)
        article=next(json.loads(value) for value in re.findall(
            r'<script type="application/ld\+json">(.*?)</script>',page,re.S)
            if json.loads(value).get("@type")=="ScholarlyArticle")
        self.assertEqual(article["datePublished"],self.metadata["P01"]["publication_date"])
        self.assertEqual(article["identifier"]["value"],self.metadata["P01"]["version_doi"])
        self.assertEqual(article["description"],
                         scholar.sanitized_abstract(self.metadata["P01"]["description_html"])[1])
        index=(self.dest/"publications/index.html").read_text(encoding="utf-8")
        self.assertIn('href="P01/#research-context"',index)

    def test_earlier_publication_in_index_and_author_but_not_zenodo_pxx_count(self):
        historical=json.loads((ROOT/"data/earlier_publications.json").read_text(encoding="utf-8"))["works"][0]
        bibliography=(self.dest/"publications/index.html").read_text(encoding="utf-8")
        author=(self.dest/"author/index.html").read_text(encoding="utf-8")
        for page in (bibliography,author):
            self.assertIn("earlier-publications",page)
            self.assertIn(historical["title"],page)
            self.assertIn("A. V. Martinevskii; Yu. S. Kharin.",page)
            self.assertNotIn("Yu. S. Kharin; A. V. Martinevskii.",page)
            self.assertIn(historical["source_url"],page)
            self.assertIn("not full chapter",page)
        self.assertEqual(bibliography.count('class="scholar-list-item"'),len(self.papers))
        self.assertEqual(author.count("<li><a"),len(self.papers))
        self.assertNotIn("P2002",self.metadata)

    def test_publication_index_and_author_identity_without_js(self):
        directory=(self.dest/"publications/index.html").read_text(encoding="utf-8")
        author=(self.dest/"author/index.html").read_text(encoding="utf-8")
        self.assertEqual(directory.count('class="scholar-list-item"'),len(self.papers))
        self.assertEqual(author.count("<li><a"),len(self.papers))
        self.assertIn('<h1 class="scholar-title">',directory)
        self.assertIn("0009-0000-4230-4414",author)
        self.assertIn("Alexandr Martinevski",author)
        self.assertIn('"@type":"Person"',author)
        self.assertNotIn('"worksFor"',author)
        self.assertIn('"sameAs":"https://orcid.org/0009-0000-4230-4414"',author)
        self.assertIn("mailto:math@a-martinevski.com",author)
        self.assertNotIn("citation_title",author)
        self.assertNotIn("citation_title",directory)
        for paper in self.papers:
            self.assertIn(paper["code"]+"/",directory)
            self.assertIn("publications/"+paper["code"]+"/",author)

    def test_sitemap_only_canonical_static_pages(self):
        sitemap=(self.dest/"sitemap.xml").read_text(encoding="utf-8")
        source_sitemap=(ROOT/"sitemap.xml").read_text(encoding="utf-8")
        locations=re.compile(r"<loc>([^<]+)</loc>")
        self.assertLessEqual(set(locations.findall(source_sitemap)),
                             set(locations.findall(sitemap)),
                             "Source sitemap lists pages the build does not publish")
        self.assertEqual(sitemap.count("<loc>"),len(self.papers)+5)
        self.assertNotIn("paper.html?code=",sitemap)
        self.assertIn("<loc>https://math.a-martinevski.com/publications/</loc>",sitemap)
        self.assertIn("<loc>https://math.a-martinevski.com/author/</loc>",sitemap)
        for paper in self.papers:
            self.assertIn("<loc>https://math.a-martinevski.com/publications/"
                          +paper["code"]+"/</loc>",sitemap)

    def test_live_home_links_and_legacy_urls(self):
        home=(ROOT/"index.html").read_text(encoding="utf-8")
        old=(ROOT/"paper.html").read_text(encoding="utf-8")
        script=(ROOT/"assets/site.js").read_text(encoding="utf-8")
        self.assertIn('href="publications/"',home)
        self.assertIn('href="author/"',home)
        self.assertIn('data-scholarly-index-link',home)
        self.assertIn('data-author-profile-link',home)
        self.assertIn('pageLink("publications/"+encodeURIComponent(p.code)+"/")',script)
        self.assertIn('link.href=pageLink("publications/")',script)
        self.assertIn('link.href=pageLink("author/")',script)
        self.assertIn('<meta name="robots" content="noindex,follow">',old)
        self.assertIn('id="paper-title"',old)

    def test_descriptions_links_and_reader_sections(self):
        reader=scholar.load_reader_pages(ROOT,set(self.metadata))
        descriptions=set()
        for code in self.metadata:
            text=(self.dest/"publications"/code/"index.html").read_text(encoding="utf-8")
            tags=Tags();tags.feed(text)
            description=next(v["content"] for k,v in tags.tags
                             if k=="meta" and v.get("name")=="description")
            self.assertLessEqual(len(description),170,code)
            self.assertNotIn("\\(",description,code)
            descriptions.add(description)
            hrefs=[v.get("href","") for k,v in tags.tags if k=="a"]
            self.assertFalse([h for h in hrefs if "index.html" in h or "lang=" in h],code)
            for other in scholar.related_codes(code,reader["papers"]):
                self.assertIn(f"../{other}/",hrefs,code)
            self.assertEqual('id="in-plain-words"' in text,code in reader["papers"],code)
            self.assertLess(text.index('id="abstract"'),text.index('class="scholar-keywords"'))
        self.assertEqual(len(descriptions),len(self.metadata))
        listing=(self.dest/"publications/index.html").read_text(encoding="utf-8")
        for work in reader["cited_by"]:
            self.assertIn(work["url"],listing)
            for code in self.metadata:
                text=(self.dest/"publications"/code/"index.html").read_text(encoding="utf-8")
                self.assertEqual(work["url"] in text,code in work["papers"],code)

    def test_new_paper_without_reader_entry_still_builds(self):
        paper=self.papers[1];record=self.metadata[paper["code"]]
        page=scholar.paper_page(paper,record,{"css":"t","js":"t"},False,
                                {"papers":{},"cited_by":[]},{})
        self.assertNotIn('id="in-plain-words"',page)
        self.assertNotIn('id="related-papers"',page)
        self.assertLessEqual(len(scholar.short_description("word "*90)),160)

    def test_unsafe_description_markup_is_rejected(self):
        for value in (
            '<p>Hello</p><script>alert(1)</script>',
            '<p onclick="alert(1)">Unsafe</p>',
            '<p><code onclick="alert(1)">P01.pdf</code></p>',
            '<p><span class="other">Wrong</span></p>',
            '<p><span class="math inline">unclosed</p>',
        ):
            with self.subTest(value=value),self.assertRaises(ValueError):
                scholar.sanitized_abstract(value)

    def test_pdf_byte_check_and_same_directory_scholar_tag(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            local=root/"papers/example"/"paper.pdf"
            local.parent.mkdir(parents=True)
            payload=b"%PDF-"+b"fake-test-bytes"*90
            local.write_bytes(payload)
            base=self.metadata["P01"].copy()
            base.update(pdf_filename="P01_CF_V6_S8.pdf",pdf_size=len(payload),
                        pdf_md5=hashlib.md5(payload).hexdigest())
            p={"code":"P01","source_path":"papers/example"}
            dest=root/"site"/"publications"/"P01"
            self.assertTrue(scholar.mirror_pdf(p,base,root,dest,allow_fetch=False))
            self.assertEqual((dest/base["pdf_filename"]).read_bytes(),payload)
            paper=self.papers[0]
            full=scholar.paper_page(paper,self.metadata[paper["code"]],
                                    {"css":"test","js":"test"},has_pdf=True)
            self.assertIn('<meta name="citation_pdf_url" content="https://math.a-martinevski.com/publications/'
                          +paper["code"]+"/"+self.metadata[paper["code"]]["pdf_filename"]+'">',full)
            base["pdf_md5"]="0"*32
            self.assertFalse(scholar.file_signature(local,base))
            self.assertFalse(scholar.mirror_pdf(p,base,root,dest,allow_fetch=False))

    def test_p04_supplement_and_reproducibility_links(self):
        for code,source in self.metadata.items():
            text=(self.dest/"publications"/code/"index.html").read_text(encoding="utf-8")
            extra=[f["filename"] for f in source["files"] if f["role"]!="main"]
            self.assertEqual("Additional files" in text,bool(extra),code)
            for name in extra:
                self.assertIn(f"https://zenodo.org/records/{source['record_id']}/files/{name}",text)
        p52=(self.dest/"publications/P52/index.html").read_text(encoding="utf-8")
        self.assertIn(self.metadata["P52"]["version_doi"],p52)
        self.assertNotIn("P04_Supplementary_Material.zip",p52)

    def test_compact_versioned_pdf_mirror_and_changes(self):
        for code in ("P01","P53","P13"):
            paper=next(p for p in self.papers if p["code"]==code)
            source=self.metadata[code]
            text=(self.dest/"publications"/code/"index.html").read_text(encoding="utf-8")
            for item in paper["changes"]:
                self.assertIn(scholar.localized(item["summary"]["en"],item["summary"]["ru"]),text)
            with tempfile.TemporaryDirectory() as temp:
                root=Path(temp)
                name=source["pdf_filename"]
                local=root/"papers"/code/name
                local.parent.mkdir(parents=True)
                payload=b"%PDF-"+b"offline"*200
                check=dict(source,pdf_size=len(payload),pdf_md5=hashlib.md5(payload).hexdigest())
                for bad in (payload[:-1],b"X"+payload[1:],payload[:-1]+b"X"):
                    local.write_bytes(bad)
                    self.assertFalse(scholar.mirror_pdf(paper,check,root,root/"site",False))
                local.write_bytes(payload)
                self.assertTrue(scholar.mirror_pdf(paper,check,root,root/"site",False))
                self.assertEqual((root/"site"/name).read_bytes(),payload)

    def test_p01_citation_history_and_distinct_public_sources(self):
        source=self.metadata["P01"]
        paper=next(p for p in self.papers if p["code"]=="P01")
        text=(self.dest/"publications/P01/index.html").read_text(encoding="utf-8")
        self.assertIn('name="citation_doi" content="'+source["version_doi"]+'"',text)
        self.assertIn('name="citation_publication_date" content="'
                      +source["publication_date"].replace("-","/")+'"',text)
        abstract=text.split('<section id="abstract"',1)[1].split('</section>',1)[0]
        results=text.split('<section class="scholar-results"',1)[1].split('</section>',1)[0]
        self.assertIn("Published source for this abstract",abstract)
        self.assertNotIn('&lt;span data-en="Reproducibility archive"',text)
        self.assertIn(source["description_source_doi"],abstract)
        self.assertIn(paper["highlights_source_doi"],results)
        history=text.split('<section class="scholar-history"',1)[1].split('</section>',1)[0]
        self.assertEqual(history.count("<li>"),len(source["releases"]))
        for doi in ("23021780","23355587","24300033"):
            self.assertIn("https://doi.org/10.5281/zenodo."+doi,history)
        for code,record in self.metadata.items():
            page=(self.dest/"publications"/code/"index.html").read_text(encoding="utf-8")
            created=record.get("record_created_on")
            shown=bool(created and created!=record["publication_date"])
            self.assertEqual("Zenodo record created" in page.split("<section",1)[0],shown,code)
            if shown:
                self.assertIn(f'datetime="{created}"',page)

    def test_source_data_rejects_nonpublic_or_swapped_identities(self):
        for code in ("P01","P04","P13","P14","P20","P52","P53"):
            source=self.metadata[code]
            self.assertEqual(source["version_doi"].split(".")[-1],str(source["record_id"]))
            self.assertRegex(source["pdf_filename"],"^"+code+r"(?:v[1-9][0-9]*|_[A-Za-z0-9][A-Za-z0-9._-]{0,150})?\.pdf$")
            self.assertRegex(source["pdf_md5"],r"^[0-9a-f]{32}$")
            self.assertLessEqual(source["pdf_size"],scholar.MAX_PDF)
        self.assertEqual(len({p["version_doi"] for p in self.metadata.values()}),len(self.papers))
        self.assertEqual(len({p["concept_doi"] for p in self.metadata.values()}),len(self.papers))


if __name__=="__main__":
    unittest.main(verbosity=2)
