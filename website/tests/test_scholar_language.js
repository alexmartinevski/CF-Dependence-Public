"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const vm=require("node:vm");
class Element {
  constructor(attrs={}){this.attrs=attrs;this.textContent="";this.hidden=false;}
  getAttribute(k){return this.attrs[k]??null;}
  setAttribute(k,v){this.attrs[k]=v;}
  addEventListener(_,fn){this.click=fn;}
}
const title=new Element({"data-en":"The price of agreement","data-ru":"Цена согласования"});
const facts=new Element({"data-en":"English result","data-ru":"Русский результат"});
const nav=new Element({"data-en":"All papers","data-ru":"Все статьи"});
const en=new Element({"data-show-lang":"en"}), ru=new Element({"data-show-lang":"ru"});
const link=new Element({"data-base-href":"../../publications/"});
const button=new Element();
const document={documentElement:{},baseURI:"https://math.a-martinevski.com/publications/P10/",
  querySelectorAll(q){return ({"[data-en][data-ru]":[title,facts,nav],"[data-show-lang]":[en,ru],"[data-preserve-lang]":[link],"[data-lang-toggle]":[button]})[q]||[];},
  querySelector(){return title;}};
const window={location:{href:document.baseURI+"?lang=ru",search:"?lang=ru"}};
const history={replaceState(_a,_b,url){window.location.href=url;}};
vm.runInNewContext(fs.readFileSync(path.join(__dirname,"../assets/scholar.js"),"utf8"),{document,window,history,URL,URLSearchParams});
assert.equal(document.documentElement.lang,"ru");assert.equal(title.textContent,"Цена согласования");
assert.equal(facts.textContent,"Русский результат");assert.equal(nav.textContent,"Все статьи");
assert.equal(en.hidden,true);assert.equal(ru.hidden,false);assert.equal(link.href,"https://math.a-martinevski.com/publications/?lang=ru");
assert.equal(document.title,"Цена согласования — CF Dependence");
button.click();assert.equal(document.documentElement.lang,"en");assert.equal(title.textContent,"The price of agreement");
assert.equal(en.hidden,false);assert.equal(ru.hidden,true);assert.equal(link.href,"https://math.a-martinevski.com/publications/");
console.log("Scholar EN/RU runtime regression passed");
