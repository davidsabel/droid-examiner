"""The Droid Examiner als Webspiel bauen (pygbag) und in die GitHub-Pages-Seite legen.

    ../losspiele/.venv/bin/python web_bauen.py

Ergebnis: web/ (eigenes Repo davidsabel/droid-examiner, GitHub Pages; hochladen: git -C web push).
"""
import json
import os
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
NAME = "droid_examiner"
ZIEL = os.path.join(HERE, "build", NAME)
SEITE = os.path.join(HERE, "web")   # eigenes Git-Repo davidsabel/droid-examiner (GitHub Pages)

MAIN = '''# Webfassung (pygbag) – erzeugt von web_bauen.py
import asyncio
import pygame          # muss hier direkt stehen, damit pygbag pygame lädt
import traceback


def melden(text):
    print(text)
    try:
        import platform
        platform.window.console.log("LOS: " + text)
    except Exception:
        pass


async def main():
    try:
        import spiel
        alt = spiel.App.schritt
        zaehler = [0]

        def schritt(self, dt):
            alt(self, dt)
            zaehler[0] += 1
            if zaehler[0] == 200:
                melden("läuft: 200 Bilder ohne Fehler")
        spiel.App.schritt = schritt
        melden("Hauptschleife")
        await spiel.main()
    except BaseException:
        melden("FEHLER " + traceback.format_exc())
        raise

asyncio.run(main())
'''

STIL = """<style>
html, body { background: #000 !important; overflow: hidden; }
canvas.emscripten#canvas {
    width: min(100vw, calc(100vh * var(--seite, 1.7778))) !important;
    height: min(100vh, calc(100vw / var(--seite, 1.7778))) !important;
    top: 50% !important; left: 50% !important; right: auto !important; bottom: auto !important;
    transform: translate(-50%, -50%);
}
</style>
<meta name="theme-color" content="#1b1f3a">
<style>
#vollbild{position:fixed;right:10px;bottom:10px;z-index:99999;font:bold 16px sans-serif;color:#fff;
background:rgba(47,111,220,.85);border:2px solid #fff;border-radius:12px;padding:10px 14px;cursor:pointer}
</style>
<script>
// Vollbild-Knopf: Vollbild + (wo erlaubt, z. B. Android-Chrome) Querformat sperren
function vollbild_an(){
  var d=document.documentElement, f=d.requestFullscreen||d.webkitRequestFullscreen;
  var p=f?f.call(d,{navigationUI:"hide"}):null;
  var quer=function(){try{screen.orientation.lock("landscape").catch(function(){});}catch(e){}};
  if(p&&p.then){p.then(quer).catch(quer);}else{quer();}
}
function vollbild_knopf(){
  var k=document.createElement("button"); k.id="vollbild"; k.textContent="\u26F6 Vollbild";
  k.addEventListener("click",function(e){e.stopPropagation();vollbild_an();});
  k.addEventListener("touchend",function(e){e.preventDefault();e.stopPropagation();vollbild_an();});
  document.body.appendChild(k);
  var zeigen=function(){k.style.display=(document.fullscreenElement||document.webkitFullscreenElement)?"none":"block";};
  document.addEventListener("fullscreenchange",zeigen); document.addEventListener("webkitfullscreenchange",zeigen);
  if(!(document.documentElement.requestFullscreen||document.documentElement.webkitRequestFullscreen)){k.style.display="none";}
}
window.addEventListener("load",vollbild_knopf);
// Bildschirm wach halten (z. B. beim Intro, wo man nichts antippt); nach App-Wechsel neu anfordern
var droid_wach=null;
function wach_halten(){
  try{ if(navigator.wakeLock&&document.visibilityState==="visible"&&!droid_wach){
    navigator.wakeLock.request("screen").then(function(l){droid_wach=l; l.addEventListener("release",function(){droid_wach=null;});}).catch(function(){});
  } }catch(e){}
}
window.addEventListener("load",wach_halten);
document.addEventListener("visibilitychange",wach_halten);
["click","touchend","keydown"].forEach(function(ev){document.addEventListener(ev,wach_halten,true);});
// Hintergrundmusik als HTML-Audio: wird erst geladen, wenn sie gebraucht wird (nicht im Startpaket)
window.droid_audio=null; window.droid_audio_vol=0.3; window.droid_audio_pause=false;
// iPad/iPhone: Audio-Kontexte (Effekte über pygame/SDL) starten "suspended" und müssen nach einer Berührung fortgesetzt werden
(function(){var alle=[]; ["AudioContext","webkitAudioContext"].forEach(function(n){var K=window[n]; if(!K)return;
  var W=function(o){var c=new K(o); alle.push(c); return c;}; W.prototype=K.prototype; window[n]=W;});
  function weiter(){alle.forEach(function(c){if(c.state!=="running"){try{c.resume();}catch(e){}}});}
  ["touchstart","touchend","click","keydown"].forEach(function(ev){document.addEventListener(ev,weiter,true);});
  setInterval(weiter,2000);})();
// Spielfläche in die tatsächlich sichtbare Fläche einpassen (iOS: 100vh/100vw stimmen im Vollbild oft nicht)
(function(){function fit(){var c=document.getElementById("canvas"); if(!c)return;
  var vv=window.visualViewport, bw=vv?vv.width:window.innerWidth, bh=vv?vv.height:window.innerHeight;
  var r=parseFloat(getComputedStyle(document.documentElement).getPropertyValue("--seite"))||1.7778;
  var w=Math.min(bw,bh*r), h=w/r;
  c.style.setProperty("width",w+"px","important"); c.style.setProperty("height",h+"px","important");}
  ["resize","orientationchange","fullscreenchange","webkitfullscreenchange"].forEach(function(e){window.addEventListener(e,fit);});
  if(window.visualViewport){window.visualViewport.addEventListener("resize",fit);}
  setInterval(fit,700);})();
// iOS gibt ein Audio-Element nur frei, wenn es einmal während einer Berührung startet: beim ersten Tippen
// zwei Elemente stumm anspielen; jeder Musikwechsel nimmt dann abwechselnd eines davon (Überblenden bleibt möglich)
window.droid_pool=[]; var STILLE="data:audio/wav;base64,UklGRmQGAABXQVZFZm10IBAAAAABAAEAQB8AAIA+AAACABAAZGF0YUAGAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA";
(function(){var fertig=false; function frei(){if(fertig)return; fertig=true;
  for(var k=0;k<2;k++){(function(){var a=new Audio(); a.src=STILLE;    // stille Datei, NICHT stumm: zählt als Freigabe
    var p=a.play(); if(p&&p.catch){p.catch(function(){});}
    window.droid_pool.push(a);})();}}
  ["touchend","click","keydown"].forEach(function(ev){document.addEventListener(ev,frei,true);});})();
window.droid_musik=function(url,vol,schleife){
  window.droid_musik_stopp();                       // alte Musik ausblenden statt hart anhalten (kein Knacken)
  var a=null, alt=window.droid_alt;
  for(var k=0;k<window.droid_pool.length;k++){var c=window.droid_pool[k]; if(c!==alt){a=c; break;}}   // freigeschaltetes Element
  if(a){a.muted=false; a.src=url; try{a.currentTime=0;}catch(e){}}else{a=new Audio(url);}
  a.loop=!!schleife; a.preload="auto"; a.volume=0;
  window.droid_audio=a; window.droid_audio_vol=vol;
  var n=0, iv=setInterval(function(){n++; if(window.droid_audio!==a){clearInterval(iv);return;}
    a.volume=Math.max(0,Math.min(1,window.droid_audio_vol*n/10)); if(n>=10){clearInterval(iv);}},40);   // 0,4 s einblenden
  if(!window.droid_audio_pause){var p=a.play(); if(p&&p.catch){p.catch(function(){});}}
};
window.droid_musik_stopp=function(){var a=window.droid_audio; window.droid_audio=null; if(!a)return; window.droid_alt=a;
  var v=a.volume, n=0, iv=setInterval(function(){if(window.droid_audio===a){clearInterval(iv);return;} n++; a.volume=Math.max(0,v*(1-n/24)); if(n>=24){clearInterval(iv); a.pause();}},50);};  // weich ausblenden (1,2 s), kein Knacken
window.droid_musik_vol=function(v){window.droid_audio_vol=v; if(window.droid_audio){window.droid_audio.volume=Math.max(0,Math.min(1,v));}};
window.droid_musik_pause=function(an){window.droid_audio_pause=an; var a=window.droid_audio; if(!a)return;
  if(an){a.pause();}else{var p=a.play(); if(p&&p.catch){p.catch(function(){});}}};
// Browser erlauben Ton erst nach einer Berührung: dann ggf. nachstarten
["click","touchend","keydown"].forEach(function(ev){document.addEventListener(ev,function(){
  var a=window.droid_audio; if(a&&a.paused&&!window.droid_audio_pause&&!window.droid_video_offen){var p=a.play(); if(p&&p.catch){p.catch(function(){});}}
},true);});
document.addEventListener("visibilitychange",function(){var a=window.droid_audio; if(!a)return;
  if(document.hidden){a.pause();}else if(!window.droid_audio_pause){var p=a.play(); if(p&&p.catch){p.catch(function(){});}}});
// Eingebettetes Video über dem Spiel (statt Popup): Spiel pausiert, solange droid_video_offen gesetzt ist
window.droid_video_offen=false;
// Songs sind deutsch gesungen, der deutsche Text ist eingebrannt. Auf Englisch liegt ein englischer Kasten genau darüber.
window.droid_untertitel=/*UNTERTITEL*/{};
window.droid_video=function(url,sprache){
  var en=sprache==="en", ut=en?window.droid_untertitel[url.replace(/^.*droiden-/,"").replace(/\.mp4.*$/,"")]:null;
  var d=document.createElement("div"); d.id="droid_video";
  d.style.cssText="position:fixed;inset:0;z-index:100000;background:rgba(0,0,0,.92);display:flex;align-items:center;justify-content:center";
  var r=document.createElement("div"); r.style.cssText="position:relative;line-height:0";
  var v=document.createElement("video"); v.src=url; v.controls=true; v.autoplay=true; v.playsInline=true;
  v.style.cssText="max-width:96vw;max-height:88vh;border-radius:10px;background:#000";
  var knopf=function(text,farbe,rechts){var x=document.createElement("button"); x.textContent=text;
    x.style.cssText="position:fixed;top:10px;right:"+rechts+"px;font:bold 18px sans-serif;color:#fff;background:"+farbe+";border:2px solid #fff;border-radius:12px;padding:10px 16px"; return x;};
  var x=knopf(en?"\u2715 Close":"\u2715 Schlie\u00dfen","#d33",10), offen=true;
  var voll=function(){return document.fullscreenElement||document.webkitFullscreenElement||null;};
  var zu=function(e){if(e){e.preventDefault();e.stopPropagation();} offen=false; v.pause();
    if(voll()===d){(document.exitFullscreen||document.webkitExitFullscreen).call(document);}
    d.remove(); window.droid_video_offen=false;};
  x.addEventListener("click",zu); x.addEventListener("touchend",zu);
  r.appendChild(v); d.appendChild(r); d.appendChild(x);
  if(ut){
    var k=document.createElement("div"), t=document.createElement("span"), regung=0, nr=-2, eng=1;
    k.id="droid_untertitel";
    k.style.cssText="position:absolute;left:50%;transform:translateX(-50%);display:none;align-items:center;justify-content:center;box-sizing:border-box;white-space:nowrap;pointer-events:none;background:#1c1a1a;color:#fff;font-family:'Noto Sans','Segoe UI',Roboto,Arial,sans-serif;font-weight:700;line-height:1";
    k.appendChild(t); r.appendChild(k);
    // Im Vollbild des Browsers (auch iPhone) ist nur das Video zu sehen: dort zeigt eine echte Untertitelspur den Text
    var spur=null, Cue=window.VTTCue;
    if(Cue&&v.addTextTrack){spur=v.addTextTrack("subtitles","English","en"); spur.mode="hidden";
      ut.zeilen.forEach(function(z,i){var bis=i+1<ut.zeilen.length?ut.zeilen[i+1][0]:ut.ende; if(bis>z[0]){var c=new Cue(z[0],bis,z[1]); try{c.snapToLines=false; c.line=90.5;}catch(e){} spur.addCue(c);}});}
    var nativ=false;
    v.addEventListener("webkitbeginfullscreen",function(){nativ=true;}); v.addEventListener("webkitendfullscreen",function(){nativ=false;});
    ["pointermove","pointerdown","touchstart"].forEach(function(n){d.addEventListener(n,function(){regung=Date.now();},true);});
    if(d.requestFullscreen||d.webkitRequestFullscreen){                        // eigener Vollbildknopf nimmt den Kasten mit
      v.setAttribute("controlsList","nofullscreen");
      var g=knopf("\u26f6","#334",130); g.title="Full screen";
      g.addEventListener("click",function(e){e.stopPropagation(); if(voll()){(document.exitFullscreen||document.webkitExitFullscreen).call(document);}
        else{var p=(d.requestFullscreen||d.webkitRequestFullscreen).call(d); if(p&&p.catch){p.catch(function(){});}}});
      d.appendChild(g);}
    var bild=function(){if(!offen)return; requestAnimationFrame(bild);
      var gross=voll()===d, w=v.clientWidth, h=v.clientHeight, s=v.currentTime, n=-1;
      v.style.maxWidth=gross?"100vw":"96vw"; v.style.maxHeight=gross?"100vh":"88vh"; v.style.width=gross?"min(100vw,177.78vh)":"";
      if(spur){var m=(nativ||voll()===v)?"showing":"hidden"; if(spur.mode!==m)spur.mode=m;}
      if(s<ut.ende){for(var i=0;i<ut.zeilen.length&&ut.zeilen[i][0]<=s;i++)n=i;}
      k.style.display=n<0?"none":"flex"; if(n<0){nr=n; return;}
      if(n!==nr){nr=n; t.textContent=ut.zeilen[n][1];}
      var f=w/960*18*0.97; k.style.fontSize=f+"px"; var tb=t.offsetWidth;        // zu lange Zeilen etwas kleiner
      if(tb>w*0.94){f*=w*0.94/tb; k.style.fontSize=f+"px"; tb=w*0.94;}
      k.style.width=Math.min(w,Math.max(ut.zeilen[n][2]*w+w*0.008,tb+w*0.04))+"px"; k.style.height=h*0.074+"px"; k.style.borderRadius=w*0.007+"px";
      // solange die Bedienleiste zu sehen ist, rückt der Kasten darüber
      k.style.bottom=(v.paused||Date.now()-regung<3200?Math.max(h*0.023,86):h*0.023)+"px";};
    requestAnimationFrame(bild);
  }
  document.body.appendChild(d);
  window.droid_video_offen=true;
  var p=v.play(); if(p&&p.catch){p.catch(function(){});}
};
</script>
"""


def main():
    shutil.rmtree(ZIEL, ignore_errors=True)
    os.makedirs(ZIEL)
    for m in ("spiel.py", "aufgaben.py", "welten.py", "erklaerungen.py", "begriffe.py", "sprache.py", "englisch_texte.py"):
        shutil.copy2(os.path.join(HERE, m), ZIEL)
    shutil.copytree(os.path.join(HERE, "assets"), os.path.join(ZIEL, "assets"),
                    ignore=shutil.ignore_patterns("musik"))       # Musik nicht ins Startpaket: lädt die Seite bei Bedarf
    with open(os.path.join(ZIEL, "main.py"), "w", encoding="utf-8") as f:
        f.write(MAIN)
    r = subprocess.run([sys.executable, "-m", "pygbag", "--build", "--no_opt", "--disable-sound-format-error",
                        "--ume_block", "0", "--title", "The Droid Examiner", ZIEL], capture_output=True, text=True)
    aus = os.path.join(ZIEL, "build", "web")
    if not os.path.exists(os.path.join(aus, "index.html")):
        print(r.stdout[-2000:], r.stderr[-2000:])
        raise SystemExit("pygbag-Build fehlgeschlagen")
    if not os.path.isdir(os.path.join(SEITE, ".git")):  # nie in ein fremdes Repo bauen
        raise SystemExit(f"{SEITE} ist kein eigenes Git-Repo (git clone git@github.com:davidsabel/droid-examiner.git web)")
    for n in os.listdir(SEITE):                         # nur Bauergebnisse ersetzen, .git/README bleiben
        if n.endswith((".tar.gz", ".apk")) or n in ("index.html", "favicon.png"):
            os.remove(os.path.join(SEITE, n))
    for n in ("favicon.png", NAME + ".tar.gz"):
        shutil.copy2(os.path.join(aus, n), SEITE)
    os.makedirs(os.path.join(SEITE, "musik"), exist_ok=True)   # Musik einzeln neben das Spiel (nur bei Änderung kopieren)
    for n in os.listdir(os.path.join(HERE, "assets", "musik")):
        q, z = os.path.join(HERE, "assets", "musik", n), os.path.join(SEITE, "musik", n)
        if not os.path.exists(z) or os.path.getsize(z) != os.path.getsize(q):
            shutil.copy2(q, z)
    html = open(os.path.join(aus, "index.html"), encoding="utf-8").read()
    v = str(int(time.time()))
    html = html.replace(f'"{NAME}.apk"', f'"{NAME}.apk?v={v}"').replace(f'"{NAME}.tar.gz"', f'"{NAME}.tar.gz?v={v}"')
    with open(os.path.join(SEITE, "index.html"), "w", encoding="utf-8") as f:
        texte = json.dumps(json.load(open(os.path.join(HERE, "untertitel_en.json"), encoding="utf-8")), ensure_ascii=False, separators=(",", ":"))
        f.write(html.replace("</head>", STIL.replace("/*UNTERTITEL*/{}", texte) + "</head>", 1))
    mb = sum(os.path.getsize(os.path.join(SEITE, n)) for n in os.listdir(SEITE) if os.path.isfile(os.path.join(SEITE, n))) / 1e6
    print(f"→ {os.path.normpath(SEITE)} ({mb:.1f} MB)")


if __name__ == "__main__":
    main()
