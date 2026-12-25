"""Englische Fassung: alles übersetzt, nichts bleibt deutsch stehen, und auf Deutsch ändert sich nichts."""
import random
import unittest

from tests import hilfe  # noqa: F401
import aufgaben
import englisch_bauen
import englisch_texte
import sprache

# Texte im Programm, die in beiden Sprachen gleich sind (Namen, Formeln, Lean-Ausdrücke, Tastatur, interne Schlüssel)
GLEICH = ("prefers-color", "factorial", "QWERTZ", "ASDFG", "YXCV", "data:image", "Draußen", "Die", "Das", "Es", "Generatoren", "distM", "([ℤKC])",
          "AEVRK", "AEK", "ABC", "ABB", "MOONWALK", "BREAKDANCE", "HEADBANGING", "DISCO FEVER", "FREESTYLE", "BULL", "DING", "Konami", "TUT",
          "Gamified Exam Training", "für Deutsch", "document.createElement")


class Englisch(unittest.TestCase):
    def setUp(self):
        sprache.AN[0] = True

    def tearDown(self):
        sprache.AN[0] = False

    def test_aufgaben(self):
        r, rest = random.Random(7), {}
        for g in aufgaben.GEN:
            for _ in range(25):
                a = aufgaben.erzeuge(g, r)
                texte = [a["frage"], a.get("erklaerung", ""), a.get("gegenbeispiel", ""), *a.get("optionen", []), *a.get("schritte", [])]
                for v in a.get("vorab", []):
                    texte += [v["frage"], v.get("hinweis", ""), *v["optionen"]]
                for s in texte:
                    if isinstance(s, str) and not sprache.sauber(sprache.T(s)):
                        rest.setdefault(g, (s, str(sprache.T(s))))
        self.assertEqual(rest, {})

    def test_programmtexte(self):
        """Neuer Text im Programm? Dann fehlt eine Zeile in englisch.tsv (siehe englisch_bauen.py --fehlend)."""
        fehlt = {s: wo for s, wo in englisch_bauen.fehlend().items()
                 if not any(g in s for g in GLEICH) and not sprache.sauber(sprache.T(s.replace("{}", "3").replace("⦃", "{").replace("⦄", "}")))}
        self.assertEqual(fehlt, {})

    def test_texte_aktuell(self):
        self.assertEqual(englisch_texte.TEXTE, {d.replace("⏎", "\n"): e.replace("⏎", "\n") for d, e in englisch_bauen.paare()})

    def test_nicht_doppelt(self):
        e = sprache.T("Seien v und w Knoten. Gilt  {v, w} ∈ E ?")
        self.assertIs(sprache.T(e), e)
        self.assertIsInstance(e[:5], sprache.En)

    def test_wahrheitswerte(self):
        """w/f wird überall t/f, auch in Ausdrücken, die das Programm selbst zusammensetzt."""
        import spiel
        for z, name, sprich, f, merk in spiel.JUNKTOREN:
            for x in "wf":
                for y in "wf":
                    aus = f"¬{x}" if z == "¬" else f"{x} {z} {y}"
                    for s in (aus, f"{aus}  ✓", f"{aus}  ist w!", f"Richtig: {aus} = w.  {merk}", f"Nicht ganz: {aus} = f.  {merk}"):
                        self.assertNotRegex(sprache.T(s), r"(?<![A-Za-z])w(?![A-Za-z])", s)
        self.assertEqual(sprache.T("Richtig: w ∧ f = f.  "), "Correct: t ∧ f = f.  ")
        self.assertEqual(sprache.T("{v, w}"), "{v, w}")                      # Knoten w bleibt w

    def test_deutsch_bleibt(self):
        sprache.AN[0] = False
        s = "Richtig!"
        self.assertIs(sprache.T(s), s)


    def test_untertitel(self):
        """Jeder Song der Welten hat englische Untertitel mit aufsteigenden Zeiten, und die JSON-Datei ist aktuell."""
        import json, os, re
        import untertitel_bauen as u
        daten, texte = json.load(open(u.ZIEL, encoding="utf-8")), u.lesen()
        quelle = open(os.path.join(u.HERE, "welten.py"), encoding="utf-8").read()
        songs = set(re.findall(r'"(\d\d-[a-z0-9_-]+)"', quelle))
        self.assertGreater(len(songs), 15)
        self.assertLessEqual(songs, set(daten))
        for name, d in daten.items():
            self.assertEqual([z[1] for z in d["zeilen"]], texte[name], name)
            zeiten = [z[0] for z in d["zeilen"]]
            self.assertEqual(zeiten, sorted(zeiten), name)
            self.assertLess(zeiten[-1], d["ende"])
            self.assertTrue(all(0.1 < z[2] < 1 for z in d["zeilen"]), name)


if __name__ == "__main__":
    unittest.main()
