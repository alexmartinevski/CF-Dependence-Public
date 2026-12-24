"use strict";
/* Progressive enhancement only. Scientific abstracts and citation metadata
   remain visible in the original HTML, without JavaScript. */
(() => {
  let language=new URLSearchParams(window.location.search).get("lang")==="ru"?"ru":"en";
  // English pages live at the canonical address; only Russian adds a parameter.
  function setLanguage(url) {
    if(language==="ru")url.searchParams.set("lang","ru");
    else url.searchParams.delete("lang");
  }
  function applyLanguage() {
    document.querySelectorAll("[data-en][data-ru]").forEach(el=>{
      el.textContent=el.getAttribute(language==="ru"?"data-ru":"data-en");
      el.setAttribute("lang",language);
    });
    document.querySelectorAll("[data-preserve-lang]").forEach(el=>{
      const href=el.getAttribute("data-base-href");
      if(!href)return;
      const url=new URL(href,document.baseURI);
      setLanguage(url);
      el.href=url.href;
    });
    document.querySelectorAll("[data-lang-toggle]").forEach(button=>{
      button.textContent=language==="ru"?"English":"Русский";
      button.setAttribute("aria-label",language==="ru"?"Switch interface to English":"Переключить интерфейс на русский");
    });
  }
  document.querySelectorAll("[data-lang-toggle]").forEach(button=>{
    button.addEventListener("click",()=>{
      language=language==="ru"?"en":"ru";
      const url=new URL(window.location.href);
      setLanguage(url);
      history.replaceState(null,"",url.href);
      applyLanguage();
    });
  });
  applyLanguage();
})();
