"""Prüft die Lösungen der Spielaufgaben mit Lean 4 + Mathlib.

Für jeden Aufgabentyp werden mit festem Startwert zufällige Aufgaben erzeugt; lean_saetze.py übersetzt ihre Daten in
Lean-Sätze, die genau dann beweisbar sind, wenn die Lösung im Spiel stimmt. Lean rechnet dabei selbst: Grundlage sind die
Definitionen aus der Formalisierung des Skripts (lean/Chapter02 bis 07) und lean/PruefVorspann.lean.
Erlaubt sind nur die drei Standardaxiome von Lean; sorry, eigene Axiome und native_decide führen zum Fehler.

Aufruf:  python lean_pruefen.py [--anzahl 20] [--saat 0] [--typ A2_tafel …] [--prozesse 8]
  LEAN_PROJEKT  Lean-Projekt mit fertig gebautem Mathlib (Standard: lean_projekt/, einmalig dort  lake exe cache get)
"""
import argparse
import filecmp
import os
import random
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor

import aufgaben as A
import lean_saetze as L

HIER = os.path.dirname(os.path.abspath(__file__))
PROJEKT = os.environ.get("LEAN_PROJEKT", os.path.join(HIER, "lean_projekt"))
GEBAUT = os.path.isdir(os.path.join(PROJEKT, ".lake", "packages", "mathlib", ".lake", "build"))
BAU = os.path.join(os.environ.get("TMPDIR", "/tmp"), "dsrun_lean")
AXIOME = {"propext", "Classical.choice", "Quot.sound"}
KOPF = """import PruefVorspann
set_option maxRecDepth 100000
set_option linter.all false
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel DiskreteStrukturen.Relationen DiskreteStrukturen.Beweise
open DiskreteStrukturen.Algebra DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph Pruef
"""
# Am Ende jeder Datei: von welchen Axiomen hängen die Sätze p0, p1, … ab?
AXIOM_KONTROLLE = """
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut alle : Array Name := #[]
  for i in [0:ANZAHL] do
    let n := Name.mkSimple s!"p{i}"
    unless env.contains n do throwError "Satz {n} fehlt"
    for a in (← Lean.collectAxioms n) do
      unless alle.contains a do alle := alle.push a
  logInfo m!"Sätze p0 bis pLETZTER vorhanden. Verwendete AXIOME {alle.toList}"
"""


class Umgebung:
    """Lean-Programm und Suchpfad; baut beim ersten Mal die Skript-Kapitel und den Vorspann."""

    def __init__(self):
        if not GEBAUT:
            raise SystemExit(f"Kein gebautes Mathlib unter {PROJEKT}: dort einmalig  lake exe cache get  ausführen "
                             "(oder LEAN_PROJEKT auf ein anderes Lean-Projekt mit Mathlib v4.32.1 setzen)")
        def frage(*cmd):
            return subprocess.run(cmd, cwd=PROJEKT, capture_output=True, text=True).stdout.strip()
        self.lean = frage("elan", "which", "lean") or "lean"
        self.roh = {}                                    # Datei → (Rückgabewert, unveränderte Ausgabe von Lean)
        self.umg = dict(os.environ, LEAN_PATH=f"{frage('lake', 'env', 'printenv', 'LEAN_PATH')}:{BAU}")
        os.makedirs(os.path.join(BAU, "DiskreteStrukturen"), exist_ok=True)
        kapitel = sorted(f for f in os.listdir(os.path.join(HIER, "lean")) if re.match(r"Chapter0[2-7]_.*\.lean$", f))
        neu = False
        for f in [os.path.join("DiskreteStrukturen", k) for k in kapitel] + ["PruefVorspann.lean"]:
            quelle, ziel = os.path.join(HIER, "lean", os.path.basename(f)), os.path.join(BAU, f)
            olean = ziel[:-5] + ".olean"
            if not neu and os.path.exists(olean) and os.path.exists(ziel) and filecmp.cmp(ziel, quelle, shallow=False):
                continue
            neu = True                                   # ab hier alles neu bauen: spätere Dateien hängen davon ab
            shutil.copy(quelle, ziel)
            if os.path.exists(olean):
                os.remove(olean)
            erg = self.starte(f, "-o", olean)
            if erg.returncode:
                raise SystemExit(f"FEHLER in {f}:\n{erg.stdout}{erg.stderr}")

    def starte(self, datei, *args):
        return subprocess.run([self.lean, "-R", BAU, *args, datei], cwd=BAU, env=self.umg, capture_output=True, text=True)

    def datei_pruefen(self, name, saetze):
        """Sätze [(Aussage, Beweis)] prüfen → ({Nummer: Fehlermeldung}, Axiome)."""
        zeilen, start = KOPF.count("\n"), []
        teile = [KOPF]
        for i, (aus, bew) in enumerate(saetze):
            text = f"theorem p{i} : {aus} :=\n  {bew}\n"
            start.append(zeilen + 1)
            teile.append(text)
            zeilen += text.count("\n")
        teile.append(AXIOM_KONTROLLE.replace("ANZAHL", str(len(saetze))).replace("LETZTER", str(len(saetze) - 1)))
        with open(os.path.join(BAU, name), "w") as f:
            f.write("".join(teile))
        erg = self.starte(name)
        aus = erg.stdout + erg.stderr
        self.roh[name] = (erg.returncode, aus)
        fehler, rest = {}, []
        for m in re.finditer(r"^\S+\.lean:(\d+):\d+: error(?:\([^)]*\))?:(.*(?:\n(?!\S+\.lean:\d+:).*)*)", aus, re.M):
            z = int(m[1])
            if z > zeilen or z < start[0]:
                rest.append(m[2].strip())
            else:
                fehler.setdefault(max(i for i, s in enumerate(start) if s <= z), m[2].strip())
        m = re.search(r"AXIOME \[(.*?)\]", aus, re.S)
        axiome = {x.strip() for x in m[1].split(",") if x.strip()} if m else None
        if not fehler and (erg.returncode or axiome is None):
            raise SystemExit(f"FEHLER in {name}: " + ("\n".join(rest) or aus[:3000] or f"Abbruch {erg.returncode}"))
        return fehler, axiome or set()

    def pruefen(self, saetze, prozesse=8, name="Pruefung"):
        """Viele Sätze, verteilt auf mehrere Dateien → ({Satz: Fehlermeldung}, Axiome)."""
        saetze = list(dict.fromkeys(saetze))
        k = max(1, min(prozesse, len(saetze)))
        teile = [saetze[i::k] for i in range(k)]
        with ThreadPoolExecutor(k) as pool:
            erg = list(pool.map(lambda i: self.datei_pruefen(f"{name}{i}.lean", teile[i]), range(k)))
        return ({teile[i][j]: m for i, (f, _) in enumerate(erg) for j, m in f.items()}, set().union(*(a for _, a in erg)))


def aufgaben_ziehen(typen, anzahl, saat):
    """[(Typ, Startwert, Aufgabe, Sätze oder None)]"""
    out = []
    for gid in typen:
        for i in range(anzahl):
            sw = f"{saat}/{gid}/{i}"
            a = A.erzeuge(gid, random.Random(sw))
            try:
                out.append((gid, sw, a, L.PRUEFER[gid](a)))
            except L.NichtPruefbar:
                out.append((gid, sw, a, None))
    return out


ZIEHUNGEN = 2000


def alle_varianten(gid, saat):
    """Typen mit wenigen Varianten: so lange ziehen, bis nichts Neues mehr kommt → (Sätze, Anzahl Varianten, vollständig?)"""
    saetze, gesehen, letzte = [], set(), 0
    for i in range(ZIEHUNGEN):
        try:
            neu = tuple(L.PRUEFER[gid](A.erzeuge(gid, random.Random(f"{saat}/{gid}/alle/{i}"))))
        except L.NichtPruefbar:
            continue
        if frozenset(neu) not in gesehen:                # ohne Reihenfolge der Optionen
            gesehen.add(frozenset(neu))
            saetze += neu
            letzte = i
    return saetze, len(gesehen), letzte < ZIEHUNGEN // 2


def ablegen(o, umg, n):
    """Belege für Dritte: die Dateien, die Lean geprüft hat, und was Lean dazu wörtlich ausgegeben hat."""
    os.makedirs(o.ablage, exist_ok=True)
    for alt in os.listdir(o.ablage):
        if re.fullmatch(r"Pruefung\d+\.lean|LEAN_AUSGABE\.txt", alt):
            os.remove(os.path.join(o.ablage, alt))
    version = subprocess.run([umg.lean, "--version"], capture_output=True, text=True).stdout.strip()
    with open(os.path.join(o.ablage, "LEAN_AUSGABE.txt"), "w", encoding="utf-8") as f:
        f.write(f"Aufruf: python lean_pruefen.py --anzahl {o.anzahl} --saat {o.saat}" + (f" --typ {' '.join(o.typ)}" if o.typ else "")
                + f"\n{version}\n{n} verschiedene Sätze in {len(umg.roh)} Dateien.\n"
                "Je Datei: Rückgabewert von Lean (0 = ohne Fehler) und die Ausgabe von Lean, unverändert.\n")
        for name in sorted(umg.roh, key=lambda x: int(re.sub(r"\D", "", x) or 0)):
            rc, aus = umg.roh[name]
            shutil.copy(os.path.join(BAU, name), os.path.join(o.ablage, name))
            f.write(f"\n$ lean {name}\nRückgabewert: {rc}\n{aus.rstrip()}\n")


def main(argv=None):
    p = argparse.ArgumentParser(description="Lösungen der Spielaufgaben mit Lean prüfen")
    p.add_argument("--anzahl", type=int, default=20, help="Aufgaben pro Typ")
    p.add_argument("--saat", default="0", help="Startwert")
    p.add_argument("--typ", nargs="*", help="nur diese Typen (Anfang genügt)")
    p.add_argument("--prozesse", type=int, default=min(8, os.cpu_count() or 1))
    p.add_argument("--ablage", help="Ordner: erzeugte Lean-Dateien und die unveränderte Ausgabe von Lean dort ablegen")
    o = p.parse_args(argv)
    t0 = time.time()
    L.liste_pruefen()
    typen = [g for g in A.GEN if g in L.PRUEFER and (not o.typ or g.startswith(tuple(o.typ)))]
    gezogen = aufgaben_ziehen(typen, o.anzahl, o.saat)
    with ProcessPoolExecutor(o.prozesse) as pool:
        wenige = [g for g in typen if g in L.WENIGE]
        varianten = dict(zip(wenige, pool.map(alle_varianten, wenige, [o.saat] * len(wenige))))
    extra = [(f"alle Varianten von {g}", "", None, v[0]) for g, v in varianten.items()]          # (Art, Startwert, Aufgabe, Sätze)
    if not o.typ:
        extra += [(art, "", None, [(aus, bew)]) for art, aus, bew in L.zusatz()]
        for gid in ("L1_satz_formel", "L1_formel_satz"):
            for i in range(o.anzahl):
                sw = f"{o.saat}/{gid}/{i}"
                a = A.erzeuge(gid, random.Random(sw))
                extra.append((f"falsche Optionen in {gid}", sw, a, L.zusatz_satz(a)))
    alle = list(dict.fromkeys(s for *_, saetze in gezogen + extra for s in saetze or []))
    umg = Umgebung()
    fehler, axiome = umg.pruefen(alle, o.prozesse)
    if o.ablage:
        ablegen(o, umg, len(alle))

    faelle = [(g, sw, a, [(s, fehler[s]) for s in saetze or [] if s in fehler]) for g, sw, a, saetze in gezogen + extra]
    faelle = [f for f in faelle if f[3]]
    for g, sw, a, f in faelle[:40]:
        print(f"\nABGELEHNT  {g}  Startwert „{sw}“")
        if a:
            print("  Frage:  " + a["frage"].replace("\n", "\n          "))
            print(f"  Lösung im Spiel: {a['optionen'][a['loesung']] if a.get('optionen') and a['typ'] == 'mc' else a['loesung']}")
        for (aus, _b), m in f[:3]:
            print(f"  Lean-Aussage: {aus}\n  Meldung: {m[:600]}")
    print(f"\n{'Typ':24}{'geprüft':>8}{'verschieden':>13}  Umfang")
    n_auf = 0
    for g in typen:
        teil = [x for x in gezogen if x[0] == g]
        gut = [x for x in teil if x[3] is not None]
        n_auf += len(gut)
        offen = f", {len(teil) - len(gut)} Aufgaben nicht formalisiert" if len(gut) < len(teil) else ""
        schlecht = sum(f[0] == g for f in faelle)
        print(f"{g:24}{len(gut):8}{len({x[2]['frage'] for x in gut}):13}  "
              + (f"alle {varianten[g][1]} Varianten" if g in varianten and varianten[g][2] else "Stichprobe")
              + (", Sätze allgemein bewiesen" if g in L.ALLGEMEIN else "") + offen + (f"   {schlecht} ABGELEHNT" if schlecht else ""))
    for art in dict.fromkeys(x[0] for x in extra if not x[0].startswith("alle Varianten")):
        print(f"zusätzlich: {art}: {sum(x[0] == art for x in extra)}")
    for beh, grund in L.AUSNAHMEN.items():
        print(f"bewusst ausgenommen: „{beh}“ – {grund}")
    if not o.typ:
        print(f"\n{len(typen)} von {len(A.GEN)} Typen geprüft. Nicht geprüft:")
        for g, grund in L.NICHT_GEPRUEFT.items():
            print(f"  {g:20} {grund}")
    fremd = axiome - AXIOME
    print(f"\nAxiome: {', '.join(sorted(axiome)) or 'keine'}" + (f"   NICHT ERLAUBT: {', '.join(sorted(fremd))}" if fremd else ""))
    ok = not faelle and not fremd
    print(f"{n_auf} Aufgaben, {len(alle)} verschiedene Sätze, {len(fehler)} abgelehnt ({time.time() - t0:.0f} s)")
    print("Alle Sätze bewiesen." if ok else "PRÜFUNG FEHLGESCHLAGEN")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
