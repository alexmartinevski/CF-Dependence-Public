#!/usr/bin/env node
"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const ROOT = path.resolve(__dirname, "..");
const papers = JSON.parse(fs.readFileSync(path.join(ROOT,"data","papers.json"),"utf8")).papers;
const entries = JSON.parse(fs.readFileSync(path.join(ROOT,"data","news.json"),"utf8")).entries;
class FakeElement {
  constructor(tag) {
    this.tagName = tag;
    this.children = [];
    this.className = "";
    this.href = "";
    this.dateTime = "";
    this._text = "";
    this.dataset = {};
    this.value = "";
    this.classList = {toggle: () => {}};
  }
  set textContent(value) {
    this._text = String(value);
    this.children = [];
  }
  get textContent() {
    return this._text + this.children.map(c => c.textContent || "").join("");
  }
  append(...items) { this.children.push(...items); }
  appendChild(element) { this.children.push(element); return element; }
  replaceChildren(...items) { this.children = items; this._text = ""; }
}
const byCode = code => papers.find(p => p.code === code);
const elements = {
  "area-groups": new FakeElement("div"),
  "area-snapshot": new FakeElement("p"),
  "search": new FakeElement("input"),
  "paper-count": new FakeElement("span"),
  "no-matches": new FakeElement("p"),
  "news-items": new FakeElement("div"),
  "news-full-list": new FakeElement("div"),
  "paper-code": new FakeElement("span"),
  "paper-title": new FakeElement("h1"),
  "paper-summary": new FakeElement("p"),
  "paper-description": new FakeElement("p"),
  "research-context": new FakeElement("aside"),
  "paper-results": new FakeElement("ol"),
  "paper-results-source": new FakeElement("p"),
  "paper-topics": new FakeElement("div"),
  "paper-latest": new FakeElement("dd"),
  "paper-version": new FakeElement("dd"),
  "paper-first-published": new FakeElement("dd"),
  "paper-last-updated": new FakeElement("dd"),
  "paper-version-number": new FakeElement("dd"),
  "paper-record-created": new FakeElement("p"),
  "paper-downloads": new FakeElement("div"),
  "paper-history": new FakeElement("div")
};
const brandHome = new FakeElement("a");
const brandPaper = new FakeElement("a");
const brandAchievements = new FakeElement("a");
const brandNews = new FakeElement("a");
const homeLinks=[brandHome,brandPaper,brandAchievements,brandNews];
const keyLinks=["P10","P01","P04","P54","P60","P33"].map(code=>{const el=new FakeElement("a");el.dataset.keyWorkCode=code;return el;});
const document = {
  documentElement: {lang: "en"},
  getElementById: id => elements[id] || null,
  createElement: tag => new FakeElement(tag),
  querySelectorAll: selector => selector==="[data-home-link]" ? homeLinks : selector==="[data-key-work-code]" ? keyLinks : [],
  addEventListener: () => {}
};
const context = vm.createContext({
  document, location:{search:"?lang=ru",href:"https://math.a-martinevski.com/?lang=ru"}, history:{replaceState:()=>{}}, URLSearchParams, URL, __papers:papers, __news:entries,
  console,
});
const code = fs.readFileSync(path.join(ROOT,"assets","site.js"),"utf8");
vm.runInContext(code, context, {filename:"site.js"});
vm.runInContext('language="ru"; applyLanguage();',context);
for(const link of homeLinks)
  assert.equal(link.href,"./?lang=ru","Russian brand links must retain locale");
for(const link of keyLinks) assert.equal(link.href,"publications/"+link.dataset.keyWorkCode+"/?lang=ru");
vm.runInContext('language="en"; applyLanguage();',context);
for(const link of keyLinks) assert.equal(link.href,"publications/"+link.dataset.keyWorkCode+"/");
for(const link of homeLinks)
  assert.equal(link.href,"./","English brand links must retain locale");
vm.runInContext('language="ru"; papers=__papers; catalogueDate="2026-10-14"; renderAreas();', context);
let sections=elements["area-groups"].children;
assert.equal(sections.length,5,"There must be five subject areas");
const articles=sections.flatMap(group=>group.children[1].children);
assert.equal(articles.length,papers.length,"Every released paper must appear once");
for(const entry of articles){
  const code=entry.children[0].children[0].children[0].textContent;
  const paper=papers.find(x=>x.code===code);
  assert.ok(paper,"Unknown paper code "+code);
  const publicPage=entry.children[0].children[0].children[1];
  assert.equal(publicPage.href,"publications/"+paper.code+"/?lang=ru",
    "Each research article must link to the static, crawlable abstract");
  const meta=entry.children[1];
  const action=meta.children.find(x=>x.className==="area-latest-link");
  assert.ok(action,"Every publication must offer a latest-version action");
  assert.ok(meta.textContent.includes("Первая публикация"),"First publication label missing");
  assert.ok(meta.textContent.includes("Дата последней редакции"),"Latest revision label missing");
  assert.ok(meta.textContent.includes("Последняя версия"),"Version label missing");
  if(paper.first_published_on)
    assert.ok(meta.textContent.includes(paper.first_published_on),"First date missing");
  if(paper.last_version_on)
    assert.ok(meta.textContent.includes(paper.last_version_on),"Latest-version date missing");
  assert.equal(action.href,"https://doi.org/"+paper.concept_doi,
    "Current Zenodo link must be the concept DOI for "+code);
  assert.ok(entry.textContent.includes(paper.summary.ru),"Russian abstract missing for "+code);
  for(const highlight of paper.highlights) {
    assert.ok(entry.textContent.includes(highlight.ru),"Russian mathematical result missing for "+code);
  }
  assert.equal(entry.children[0].children[3].children.length,3,
    "Each paper should have exactly three visible key results");

}
assert.ok(elements["area-snapshot"].textContent.includes("Каталог"),
  "Localized metadata note not rendered");
vm.runInContext('language="en"; renderAreas();', context);
assert.ok(elements["area-snapshot"].textContent.includes("Catalogue"),
  "English switch did not rerender area index");
assert.equal(elements["area-groups"].children.length,5);
vm.runInContext('renderAreas([papers.find(p=>p.code==="P04")]);',context);
assert.equal(elements["area-groups"].children.length,1,"A filtered map should show one research area");
assert.equal(elements["area-groups"].children[0].children[1].children.length,1,"Filter must show one paper");

elements["search"].value = "105/34";
vm.runInContext('language="ru"; renderIndex();',context);
assert.ok(Number(elements["paper-count"].textContent)>=1,"Search must match a mathematical result");
assert.ok(elements["area-groups"].textContent.includes("P04"),"Results search must show P04");
elements["search"].value = "NONEXISTENT-SEARCH-TERM-zz";
vm.runInContext('renderIndex();',context);
assert.equal(elements["paper-count"].textContent,"0","No-match counter must be zero");
assert.equal(elements["area-groups"].children.length,0,"No-match search must clear subject groups");
vm.runInContext('location.search="?lang=ru&code=P04"; language="ru"; renderDetail();',context);
assert.equal(elements["paper-first-published"].textContent,"2026-10-14","Detail first date");
assert.equal(elements["paper-last-updated"].textContent,byCode("P04").last_version_on,"Detail latest date");
assert.equal(elements["paper-version-number"].textContent,"Выпуск Zenodo №"+byCode("P04").version_index,"Curated verified release ordinal");
vm.runInContext('delete papers.find(p=>p.code==="P04").version_index; renderDetail();',context);
assert.ok(elements["paper-version-number"].textContent.includes("не подтверждён"),"Unknown semantic version must not be fabricated");
vm.runInContext('papers.find(p=>p.code==="P04").version_index=1; renderDetail();',context);
assert.equal(elements["paper-version-number"].textContent,"Выпуск Zenodo №1");
vm.runInContext('papers.find(p=>p.code==="P04").version_label="0.6"; renderDetail();',context);
assert.equal(elements["paper-version-number"].textContent,"0.6");
vm.runInContext('location.search="?lang=ru&code=P01"; renderDetail();',context);
const p01=byCode("P01");
assert.equal(elements["paper-version-number"].textContent,"Выпуск Zenodo №"+p01.version_index);
assert.equal(elements["paper-last-updated"].textContent,p01.last_version_on);
if(p01.record_created_on && p01.record_created_on!==p01.last_version_on)
  assert.equal(elements["paper-record-created"].textContent,"Запись Zenodo создана: "+p01.record_created_on,
    "Record creation must remain distinct from the bibliographic revision date");
assert.ok(elements["paper-version"].textContent.includes(p01.version_doi));
assert.ok(elements["paper-results-source"].textContent.includes(p01.highlights_source_doi),
  "New release metadata must not reassign previously checked result provenance");
const companion=elements["research-context"];
assert.equal(companion.hidden,false);
assert.ok(companion.textContent.includes("17 утверждений P01 v3"));
assert.ok(companion.textContent.includes("дословно совпадают в исходниках TeX версий v2 и v3"));
assert.ok(companion.textContent.includes("v1 от 28 сентября 2026 года"));
const leanURL=papers.find(p=>p.code==="P01").editorial_context.sources[0].url;
assert.equal(companion.children[2].children[1].children[0].href,"https://math.a-martinevski.com/software/P01-Lean-1.0.0.zip");
assert.deepEqual(companion.children[2].children.slice(2).map(item=>item.children[0].href), [
  ...["24300033","23355587","23021780"].map(id=>"https://doi.org/10.5281/zenodo."+id),
  "https://hexagonmath.org/2612.03797v2",
  "https://github.com/alexmartinevski/CF-Dependence-Public/tree/P01v4/formal/ProductMoments"
]);
assert.equal(companion.children[2].children[0].children[0].href,leanURL);
vm.runInContext('language="en"; renderDetail();',context);
assert.ok(companion.textContent.includes("17 statements in P01 v3"));
assert.ok(companion.textContent.includes("match verbatim in the TeX sources of v2 and v3"));
assert.ok(companion.textContent.includes("v1 (28 September 2026)"));
assert.equal(companion.children[2].children[0].children[0].href,leanURL);
vm.runInContext('location.search="?lang=ru&code=P02"; language="ru"; renderDetail();',context);
assert.equal(elements["research-context"].hidden,true);
assert.equal(elements["research-context"].children.length,0);
vm.runInContext('location.search="?lang=ru&code=P52"; renderDetail();',context);
assert.equal(elements["research-context"].hidden,false);
assert.ok(elements["research-context"].textContent.includes("формально проверенное доказательство"));
assert.equal(elements["paper-last-updated"].textContent,byCode("P52").last_version_on,
  "An external research-context update must not change the published version date");
vm.runInContext('language="en"; renderDetail();',context);
assert.ok(elements["research-context"].textContent.includes("formally verified Lean proof"));
const translationCheck=vm.runInContext('[COPY.ru.achievementGhzExactProblem, COPY.ru.achievementGhzThreeWhy, COPY.ru.achievementMixingAnswer, COPY.ru.achievementSourcesHeading, COPY.ru.sourceRoleOur, COPY.en.sourceRolePrior]',context);
assert.equal(translationCheck.length,6);
assert.ok(translationCheck.every(x=>typeof x==="string" && x.length>10),"Explanations and sources must have meaningful localized text");
vm.runInContext('language="ru"; news=__news; newsLoaded=true; renderIndex();',context);
const expectedNews=[...entries].sort((a,b)=>b.date.localeCompare(a.date));
const latest=elements["news-items"].children;
assert.equal(latest.length,4,"The home page must show exactly four recent updates");
const kindLabels={
  site_update:["Обновление сайта","Website update"],publication_release:["Публикация","Publication"],
  research_highlight:["Научный результат","Research result"],
  collection_update:["Коллекция публикаций","Publication collection"],
  public_collection_release:["Коллекция публикаций","Publication collection"]
};
for(let i=0;i<4;i++) {
  const newsEntry=expectedNews[i];
  assert.ok(latest[i].textContent.includes(kindLabels[newsEntry.kind][0]),
    "Each update must keep the label of its kind: "+newsEntry.source);
  assert.ok(latest[i].textContent.includes(newsEntry.title.ru),
    "Newest Russian publication announcement must be visible: "+newsEntry.source);
  const target=newsEntry.source.startsWith("https://doi.org/")?newsEntry.source:
    vm.runInContext("updateSource("+JSON.stringify(newsEntry.source)+").url",context);
  assert.ok(target && latest[i].children.some(x=>x.href===target),
    "Publication news must open its published fixed Zenodo DOI");
  assert.ok(!latest[i].children.some(x=>x.href?.includes("github.com")));
}
vm.runInContext('renderNewsPage();',context);
let full=elements["news-full-list"].children;
const p04News=full.filter(item=>item.children.some(x=>x.href==="https://doi.org/10.5281/zenodo.24293935"));
assert.ok(p04News.some(item=>item.textContent.includes("Публикация")),"P04 version must retain its publication-release label");
assert.ok(full.some(item=>item.textContent.includes("Научный результат")), "Original GHZ research highlight must remain in the historical archive");
assert.equal(full.length,entries.length,
  "Every curated event appears exactly once; P12 history must not double-announce");
assert.ok(full.some(item=>item.children.some(x=>x.href==="achievements.html?lang=ru#ghz-exact")),
  "Scientific achievements update must remain discoverable");
assert.ok(full.some(item=>item.children.some(x=>x.href==="achievements.html?lang=ru")),
  "Scientific source commentary must remain discoverable");
assert.ok(full[full.length-2].textContent.includes("CF V6"));
assert.ok(full[full.length-2].children.some(x=>x.href==="publications/?lang=ru"),
  "Collection announcement should link the complete catalogue");
assert.ok(full[full.length-1].children.some(x=>x.href==="publications/?lang=ru"),
  "Original manuscript collection should open the bibliography");
vm.runInContext('language="en"; renderUpdates(document.getElementById("news-items"),true); renderNewsPage();',context);
assert.equal(elements["news-items"].children.length,4);
assert.ok(elements["news-items"].children[0].textContent.includes(kindLabels[expectedNews[0].kind][1]),"Latest update must retain its English label");
full=elements["news-full-list"].children;
assert.ok(full.some(item=>item.textContent.includes("Research result")), "Historical scientific result must retain its English label");
assert.equal(full.length,entries.length);
for(let i=0;i<4;i++){
  assert.ok(elements["news-items"].children[i].textContent.includes(expectedNews[i].title.en),
    "Newest English release title must be visible");
}
assert.ok(full.some(item=>item.children.some(x=>x.href==="achievements.html#ghz-exact")),
  "English locale for existing mathematical achievements must remain intact");
assert.ok(full[full.length-1].children.some(x=>x.href==="publications/"));
assert.ok(full[full.length-1].textContent.includes("Initial public manuscript"),"Oldest item stays visible");
const previous=elements["news-items"].children[0];
const previousHistory=elements["news-full-list"].children[0];
vm.runInContext('newsLoaded=false; renderIndex(); renderNewsPage();',context);
assert.equal(elements["news-items"].children[0],previous,
  "Keep recent updates visible if the optional feed fails");
assert.equal(elements["news-full-list"].children[0],previousHistory,
  "Keep the full history visible if the optional feed fails");
assert.equal(vm.runInContext('updateSource("https://evil.example/test")',context),null);
assert.equal(vm.runInContext('updateSource("https://github.com/unknown/repo/pull/12")',context),null);
assert.equal(vm.runInContext('updateSource("https://github.com/alexmartinevski/CF-Dependence-Public/pull/12")',context),null);
assert.equal(vm.runInContext('updateSource("RELEASE_NOTES.md")',context),null);
assert.equal(vm.runInContext('updateSource("https://doi.org/10.5281/zenodo.23355731").internal',context),false);
assert.equal(vm.runInContext('updateSource("achievements.html#ghz-exact").internal',context),true);
console.log("PASS: reader-facing localized news destinations, no GitHub PRs, four latest news, full history and article catalogue.");
