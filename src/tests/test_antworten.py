"""Minispiele, die selbst Antworten oder Paare bilden: Genau die richtigen werden akzeptiert.

Jede Antwort wird hier unabhängig vom Spielcode nachgerechnet, alles mit festen Startwerten."""
import itertools
import random
import re
import unittest

import pygame

from tests import hilfe
import aufgaben
import begriffe
import spiel
import welten


def level(art):
    return [lv[0] for _w, lv in welten.alle_level() if lv[5:6] == (art,)]


def durchfahren(rn, spur):
    """Spur wählen → Hat das Spiel die Antwort als richtig gewertet?"""
    vorher = rn.fehler
    rn.herzen = 99
    rn.durchfahren(spur)
    return rn.fehler == vorher


# ---------------------------------------------------------------- Formeln der Memory-Karten auswerten
def formel(text):
    """Formel (¬ ∧ ∨ → ↔, ∀x/∃x mit P(x), auch ∩ ∪) → Funktion Belegung → bool; ∩/∪ werden elementweise gelesen."""
    toks = re.findall(r"∀x|∃x|P\(x\)|[A-C()¬∧∨→↔∩∪]", text)
    assert "".join(toks) == text.replace(" ", ""), text
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def weiter():
        pos[0] += 1
        return toks[pos[0] - 1]

    def atom():
        t = weiter()
        if t == "¬":
            f = atom()
            return lambda b: not f(b)
        if t in ("∀x", "∃x"):
            f, q = atom(), all if t == "∀x" else any
            return lambda b: q(f({**b, "x": x}) for x in range(3))
        if t == "(":
            f = stufe(0)
            assert weiter() == ")"
            return f
        if t == "P(x)":
            return lambda b: b["P"][b["x"]]
        return lambda b: b[t]

    OPS = [{"↔": lambda x, y: x == y}, {"→": lambda x, y: not x or y}, {"∨": lambda x, y: x or y, "∪": lambda x, y: x or y},
           {"∧": lambda x, y: x and y, "∩": lambda x, y: x and y}]

    def stufe(k):
        if k == len(OPS):
            return atom()
        f = stufe(k + 1)
        while peek() in OPS[k]:
            op, l, r = OPS[k][weiter()], f, stufe(k + 1)
            f = (lambda op, l, r: lambda b: op(l(b), r(b)))(op, l, r)
        return f
    f = stufe(0)
    assert pos[0] == len(toks), text
    return f


BELEGUNGEN = [dict(A=a, B=b, C=c, P=p) for a, b, c in itertools.product((False, True), repeat=3) for p in itertools.product((False, True), repeat=3)]


def aequivalent(s, t):
    menge = [any(z in x for z in "∩∪") for x in (s, t)]
    return menge[0] == menge[1] and all(formel(s)(b) == formel(t)(b) for b in BELEGUNGEN)


class Rennspiele(unittest.TestCase):
    def test_genau_eine_spur_ist_richtig(self):
        app = hilfe.neue_app()
        for art, klasse in (("rennen", spiel.Rennen), ("tunnel", spiel.Tunnel)):
            for lid in level(art):
                rn = klasse(app, lid)
                for _ in range(40):
                    rn.neue_frage()
                    a = rn.a
                    self.assertEqual(len(set(rn.opts)), len(rn.opts), a["frage"])
                    if a["typ"] == "zahl":
                        richtig = [i for i, o in enumerate(rn.opts) if int(o) in {a["loesung"], *a.get("gueltig", ())}]
                    elif a["typ"] == "wf":
                        richtig = [rn.opts.index("wahr" if a["loesung"] else "falsch")]
                    else:
                        richtig = [a["loesung"]]
                    stand = rn.a, rn.opts, rn.ok
                    akzeptiert = []
                    for i in range(len(rn.opts)):
                        rn.a, rn.opts, rn.ok = stand
                        if durchfahren(rn, i):
                            akzeptiert.append(i)
                    self.assertEqual(akzeptiert, richtig, a["frage"])

    def test_flappy_naechstes_folgenglied(self):
        app = hilfe.neue_app()
        (lid,) = level("flappy")
        fl = spiel.Flappy(app, lid)
        for _ in range(300):
            fl.neue_frage()
            regel, rest = fl.a["frage"].split("\n")
            bekannt = [int(x) for x in re.findall(r"\d+", rest)]
            rek = regel.split("aₙ₊₁ = ")[-1] if "aₙ₊₂" not in regel else None
            if regel == "aₙ = n²":
                self.assertEqual(bekannt, [1, 4, 9, 16])
                z = 25
            elif rek is None:
                z = bekannt[-1] + bekannt[-2]
            else:
                z = eval(rek.replace("·", "*").replace("aₙ", str(bekannt[-1])))
            self.assertEqual([o for o in fl.opts if int(o) == z], [fl.opts[fl.ok]], fl.a["frage"])
            self.assertEqual(len(set(fl.opts)), 3)

    def test_siebformel_luecken(self):
        app = hilfe.neue_app()
        (lid,) = level("sieb")
        for _ in range(60):
            s = spiel.SiebRennen(app, lid)
            zahl = {t.rsplit(": ", 1)[0]: int(t.rsplit(": ", 1)[1]) for t in s.liste if t}
            kurz = {m[1]: t for t in zahl for m in [re.search(r"\((\w)\)$", t)] if m}
            name = {k: t.rsplit(" (", 1)[0] for k, t in kurz.items()}
            for luecke in s.namen:
                teile = luecke.strip("|").split("∩")
                soll = zahl["alle drei"] if len(teile) == 3 else zahl[kurz[teile[0]]] if len(teile) == 1 else \
                    next(z for t, z in zahl.items() if t in (f"{name[teile[0]]} und {name[teile[1]]}", f"{name[teile[1]]} und {name[teile[0]]}"))
                self.assertEqual([o for o in s.opts if int(o) == soll], [s.opts[s.ok]], (luecke, s.liste))
                self.assertTrue(durchfahren(s, s.ok))
                if len(s.eingetragen) < s.TORE:
                    s.neue_frage()
            a, b, c, ab, ac, bc, t = s.werte                      # die sieben Flächen des Venn-Diagramms
            flaechen = [a - ab - ac + t, b - ab - bc + t, c - ac - bc + t, ab - t, ac - t, bc - t, t]
            self.assertTrue(all(f >= 0 for f in flaechen), s.liste)
            self.assertEqual(s.ergebnis(), sum(flaechen))

    def test_produktformel(self):
        app = hilfe.neue_app()
        (lid,) = level("produkt")
        for _ in range(60):
            s = spiel.ProduktRennen(app, lid)
            zahlen = [int(x) for x in re.findall(r"\d+", s.text)]
            for soll in zahlen:
                self.assertEqual([o for o in s.opts if int(o) == soll], [s.opts[s.ok]], s.text)
                durchfahren(s, s.ok)
                if len(s.eingetragen) < s.TORE:
                    s.neue_frage()
            self.assertEqual(s.ergebnis(), zahlen[0] * zahlen[1] * zahlen[2] * zahlen[3])


class Fallspiele(unittest.TestCase):
    def test_mengen_shooter(self):
        app = hilfe.neue_app()
        sh = spiel.Shooter(app, level("shooter")[0])
        for _ in range(300):
            sh.neue_welle()
            drin = {"∪": lambda x: x in sh.A or x in sh.B, "∩": lambda x: x in sh.A and x in sh.B, "\\": lambda x: x in sh.A and x not in sh.B}[sh.op]
            werte = [z[2] for z in sh.zahlen]
            self.assertEqual(len(set(werte)), len(werte))
            for z in sh.zahlen:
                self.assertEqual(z[5], drin(z[2]), (sh.A, sh.op, sh.B, z[2]))
            self.assertEqual({x for x in range(1, 13) if drin(x)}, {z[2] for z in sh.zahlen if z[5]})

    def test_teiler_fangen(self):
        app = hilfe.neue_app()
        f = spiel.Fangen(app, level("fangen")[0])
        for _ in range(300):
            f.neue_welle()
            werte = [z[2] for z in f.zahlen]
            self.assertEqual(len(set(werte)), len(werte))
            for z in f.zahlen:
                self.assertEqual(z[5], f.n_ziel % z[2] == 0, (f.n_ziel, z[2]))


class Beamspiele(unittest.TestCase):
    def test_memory_paare_sind_genau_die_aequivalenten(self):
        app = hilfe.neue_app()
        for _ in range(150):
            m = spiel.FormelMemory(app, lambda b: None)
            for i, j in itertools.combinations(range(len(m.karten)), 2):
                a, b = m.karten[i], m.karten[j]
                self.assertEqual(a[1] == b[1], aequivalent(a[0], b[0]), (a[0], b[0]))
            for k in m.karten:
                self.assertEqual(sum(x[1] == k[1] for x in m.karten), 2)

    def test_memory_deckt_richtige_paare_auf(self):
        app = hilfe.neue_app()
        for _ in range(10):
            for i, j in itertools.combinations(range(8), 2):
                m = spiel.FormelMemory(app, lambda b: None)
                for k in (i, j):
                    app.ein.tipps[:] = [m.rect(k).center]
                    m.update(0.01)
                app.ein.tipps.clear()
                self.assertEqual(m.karten[i][2] and m.karten[j][2], aequivalent(m.karten[i][0], m.karten[j][0]))

    def test_blitz_wahrheit(self):
        app = hilfe.neue_app()
        b = spiel.BlitzWahrheit(app, lambda x: None)
        for _ in range(600):
            b.neu()
            f = b.frage
            if "∈" in f:
                soll = int(f.split(" ∈ ")[0]) in eval(f.split(" ∈ ")[1])
            elif "⊆" in f:
                l, r = map(eval, f.split(" ⊆ "))
                soll = all(x in r for x in l)
            elif "|" in f:
                l, r = map(int, f.split(" | "))
                soll = any(l * k == r for k in range(1, r + 1))
            else:
                l, op, r = f.split()
                soll = {"∧": "ww", "∨": "ww wf fw", "→": "ww fw ff", "↔": "ww ff"}[op].split().count(l + r) == 1
            self.assertIs(b.wert, soll, f)

    def test_begriffe_blitz(self):
        app = hilfe.neue_app()
        for welt in {b[0] for b in begriffe.BEGRIFFE}:            # eine Beschreibung gehört zu genau einem Begriff
            besch = [b[2] for b in begriffe.BEGRIFFE if b[0] == welt]
            self.assertEqual(len(set(besch)), len(besch), welt)
        b = spiel.BegriffeBlitz(app, lambda x: None)
        for _ in range(500):
            b.neu()
            self.assertEqual(len(set(b.opts)), 3)
            richtig = {n for _w, n, t in begriffe.BEGRIFFE if t == b.besch}
            self.assertEqual([o for o in b.opts if o in richtig], [b.opts[b.ok]])
            for k in begriffe.KONFLIKTE:
                self.assertLessEqual(len(k & set(b.opts)) if b.name in k else 0, 1, b.opts)

    def test_socken_schubfach(self):
        app = hilfe.neue_app()
        for _ in range(60):
            s = spiel.SockenSchubfach(app, lambda x: None)
            beste = min(max(v) for v in itertools.product(range(s.n + 1), repeat=s.k) if sum(v) == s.n) if s.k == 3 else -(-s.n // s.k)
            self.assertEqual(beste, 4)                            # unter 4 geht es nie, 4 ist erreichbar


class Graphenspiele(unittest.TestCase):
    def test_eulerweg_laufen(self):
        app = hilfe.neue_app()
        g = spiel.GraphLauf(app, level("graphlauf")[0])
        r = random.Random(5)
        for _ in range(60):
            g.neuer_graph()
            ung = [v for v in range(g.n) if sum(v in e for e in g.E) % 2]
            self.assertIn(len(ung), (0, 2))
            for _versuch in range(6):                             # zufällig laufen, bis es nicht weitergeht
                g.neu_starten()
                g.meldung, g.ende, g.herzen, g.runde = None, None, 99, 0
                v, frei = r.randrange(g.n), set(g.E)
                g.pfad = [v]
                while True:
                    moeglich = [e for e in frei if v in e]
                    if not moeglich:
                        break
                    self.assertIsNone(g.meldung)
                    e = r.choice(sorted(moeglich))
                    frei.discard(e)
                    v = e[0] if e[1] == v else e[1]
                    g.benutzt.add(e)
                    g.pfad.append(v)
                    g.pruefen()
                self.assertEqual(g.meldung[3] == spiel.GRUEN, not frei)       # richtig ↔ jede Kante genau einmal

    def test_graphen_zeichnen_akzeptiert_genau_die_richtigen(self):
        app = hilfe.neue_app()
        z = spiel.GraphZeichnen(app, level("zeichnen")[0])

        def eig(n, E):
            grad = sorted((sum(v in e for e in E) for v in range(n)), reverse=True)
            klassen = list(range(n))
            for a, b in E:
                klassen = [klassen[a] if k == klassen[b] else k for k in klassen]
            return grad, len(set(klassen)) == 1
        SOLL = {  # Text → Bedingung(Grade, zusammenhängend, Kanten)
            "K₄": lambda g, z, E: len(E) == 6,
            "Kreis C₅": lambda g, z, E: z and g == [2] * 5,
            "Weg P₄": lambda g, z, E: z and g == [2, 2, 1, 1],
            "K₂,₃": lambda g, z, E: z and g == [3, 3, 2, 2, 2] and not any(all(sum(v in e for e in E) == 3 for v in k) for k in E),
            "Baum mit 5": lambda g, z, E: z and len(E) == 4,
            "(3, 2, 2, 1, 0)": lambda g, z, E: g == [3, 2, 2, 1, 0],
            "(2, 2, 2, 2, 2, 2)": lambda g, z, E: g == [2] * 6,
            "Eulertour": lambda g, z, E: z and len(E) == 6 and all(x % 2 == 0 for x in g),
            "K₁,₄": lambda g, z, E: g == [4, 1, 1, 1, 1],
            "genau 4 Kanten": lambda g, z, E: z and len(E) == 4}
        for text, _h, n, test in z.AUFGABEN:
            (soll,) = [f for k, f in SOLL.items() if k in text]
            z.n, z.test = n, test
            paare = list(itertools.combinations(range(n), 2))
            treffer = 0
            for m in range(2 ** len(paare)):
                E = [p for i, p in enumerate(paare) if m >> i & 1]
                z.kanten = {frozenset(p) for p in E}
                ok = bool(z.ok())
                treffer += ok
                self.assertEqual(ok, bool(soll(*eig(n, E), E)), (text, E))
            self.assertGreater(treffer, 0, text)

    def test_gruppen_sudoku(self):
        app = hilfe.neue_app()
        g = spiel.GruppenSudoku(app, level("sudoku")[0])
        for lauf in range(60):
            g.runde = lauf % 4
            g.neue_tafel()
            n = int("₀₁₂₃₄₅₆₇₈₉".index(g.name[1]))
            soll = {(i, j): (a + b if g.op == "+" else a * b) % n for i, a in enumerate(g.el) for j, b in enumerate(g.el)}
            for z in itertools.chain([None], g.eingabe):
                g.meldung = g.ende = None
                g.runde, g.herzen = 0, 99
                g.eingabe = {k: soll[k] for k in g.eingabe}
                if z is not None:                                 # ein Feld falsch
                    g.eingabe[z] = next(x for x in g.el if x != soll[z])
                g.pruefen()
                self.assertEqual(g.runde == 1, z is None, (g.name, z))


class Joker(unittest.TestCase):
    def test_joker_streichen_nie_die_richtige_antwort_und_falsch_geraten_ist_falsch(self):
        app = hilfe.neue_app()
        app.sp.d["anruf"] = app.sp.d["joker"] = 10 ** 6
        for gid in aufgaben.im_spiel():
            for i in range(12):
                a = aufgaben.erzeuge(gid, random.Random(i))
                o = spiel.Aufgabe(app, a, lambda *x: None, (0, 0, 0), "T")
                if a["typ"] == "mc":
                    o.joker()
                    self.assertNotIn(a["loesung"], o.weg)
                if a["typ"] in ("mc", "wf", "zahl"):
                    o.turi_anrufen()
                    text = o.anruf[0]
                    richtig = text.startswith("Klarer Fall")
                    if a["typ"] == "zahl":
                        zahl = int(re.search(r"(-?\d+)", text)[1])
                        self.assertEqual(zahl in {a["loesung"], *a.get("gueltig", ())}, richtig, (a["frage"], text))
                    elif a["typ"] == "wf":
                        self.assertEqual(bool(re.search(r"\bwahr\b", text)) == a["loesung"], richtig, text)
                    else:
                        self.assertEqual(a["optionen"][a["loesung"]] in text, richtig) if len(
                            [x for x in a["optionen"] if x in text]) == 1 else None


class Spielstand(unittest.TestCase):
    def test_alter_spielstand_mit_entferntem_typ(self):
        app = hilfe.neue_app()
        app.sp.d.update(box={"G1_gradsumme": 3, "G4_gradfolge": 1, "G1_grad": 2}, stat={"G1_gradsumme": [5, 2], "G4_gradfolge": [1, 1]})
        app.sp.umstellen()
        self.assertEqual(app.sp.d["box"], {"G4_gradfolge": 3, "G1_grad": 2})
        self.assertEqual(app.sp.d["stat"], {"G4_gradfolge": [6, 3]})
        app.sp.umstellen()                                        # zweimal schadet nicht
        self.assertEqual(app.sp.d["stat"], {"G4_gradfolge": [6, 3]})
        for art in ("training", "endlos", "pruefung"):
            q = spiel.Quiz(app, art)
            for _ in range(5):
                q.naechste()
        self.assertGreater(app.sp.bereitschaft(), 0)

    def test_level_verweisen_nur_auf_vorhandene_typen(self):
        for w in welten.WELTEN:
            for g in itertools.chain(welten.boss_gids(w), *(lv[2] for lv in w["level"])):
                self.assertIn(g, aufgaben.GEN)


class Schrift(unittest.TestCase):
    def test_schrift_kennt_alle_zeichen(self):
        """Alle Zeichen aus Aufgaben, Begriffen und Leveln, dazu alle tiefgestellten, sind in beiden Textschriften vorhanden."""
        hilfe.neue_app()
        zeichen = set("₀₁₂₃₄₅₆₇₈₉ₘₙₚ")
        for gid in aufgaben.GEN:
            for i in range(40):
                a = aufgaben.erzeuge(gid, random.Random(i))
                zeichen |= set(" ".join([a["frage"], str(a.get("erklaerung")), *map(str, a.get("optionen", []))]))
        zeichen |= set(str(begriffe.BEGRIFFE)) | set(str(welten.WELTEN))
        for art in ("text", "fett"):
            f = spiel.font(30, art)
            leer = pygame.image.tobytes(f.render("\U0010ffff", True, (0, 0, 0)), "RGBA")      # Kästchen für unbekannte Zeichen
            fehlt = [z for z in sorted(zeichen) if not z.isspace() and
                     (f.metrics(z)[0] is None or pygame.image.tobytes(f.render(z, True, (0, 0, 0)), "RGBA") == leer)]
            self.assertEqual(fehlt, [], art)


if __name__ == "__main__":
    unittest.main()
