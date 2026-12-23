import itertools
import random
import unittest

from tests import hilfe  # noqa: F401  (Pfad)
import aufgaben as A

V = lambda x: ("var", x)  # noqa: E731


class Formeln(unittest.TestCase):
    def test_text_klammert_innen(self):
        f = ("imp", ("and", V("A"), V("B")), ("not", V("C")))
        self.assertEqual(A.text(f), "(A ∧ B) → ¬C")

    def test_implikation_semantik(self):
        f = ("imp", V("A"), V("B"))
        self.assertFalse(A.wert(f, {"A": True, "B": False}))
        for a, b in [(False, False), (False, True), (True, True)]:
            self.assertTrue(A.wert(f, {"A": a, "B": b}))

    def test_aequivalenz_de_morgan_und_kontraposition(self):
        self.assertTrue(A.aequivalent(("not", ("and", V("A"), V("B"))), ("or", ("not", V("A")), ("not", V("B")))))
        self.assertTrue(A.aequivalent(("imp", V("A"), V("B")), ("imp", ("not", V("B")), ("not", V("A")))))
        self.assertFalse(A.aequivalent(("imp", V("A"), V("B")), ("imp", V("B"), V("A"))))


class RaetselUndSchaltungen(unittest.TestCase):
    def test_raetsel_haben_genau_eine_loesung_und_die_schritte_stimmen(self):
        r = random.Random(3)
        for gid in ("L4_detektiv", "L4_detektiv_schritte"):
            for _ in range(200):
                a = A.erzeuge(gid, r)
                drei, aussagen = a["daten"]["drei"], a["daten"]["aussagen"]
                ok = [w for w in range(3) if all(s == w or (p == w) == ja for s, p, ja in aussagen)]
                self.assertEqual([drei[w] for w in ok], [a["optionen"][a["loesung"]]])
                if "vorab" in a:
                    s, p, ja = aussagen[0]
                    f = a["vorab"][0]
                    self.assertEqual(f["optionen"][f["loesung"]], f"¬{drei[s][0]} → {'' if ja else '¬'}{drei[p][0]}")
                    self.assertEqual(len(a["vorab"][1]["optionen"]), len(set(a["vorab"][1]["optionen"])))
                    self.assertTrue(a["vorab"][1]["optionen"][a["vorab"][1]["loesung"]].startswith("nein"))

    def test_schaltung_hat_je_variable_einen_schalter(self):
        import spiel
        app, r, doppelt = hilfe.neue_app(), random.Random(3), 0
        for _ in range(60):
            a = A.erzeuge("L4_schaltung", r)
            o = spiel.Aufgabe(app, a, lambda *x: None, (0, 0, 0), "x")
            pos, ein, _lampe = o.schaltung_geo()
            self.assertEqual(sorted(v for v, _ in ein), sorted(a["vars"]))
            doppelt += len(pos) == 7
        self.assertGreater(doppelt, 5)

    def test_schaltung_nimmt_jede_aequivalente_loesung_und_nur_die(self):
        import spiel
        app = hilfe.neue_app()
        plan = ("gatter", 2, ("ein", 0, "A"), ("ein", 1, "B"))
        a = {"typ": "schaltung", "frage": "x", "plan": plan, "soll": ["", "", "and"], "vars": ["A", "B"], "loesung": "ok",
             "formel": A.schaltung_formel(plan, ["", "", "and"]), "erklaerung": "", "gen": "L4_gatter"}
        for plaetze in itertools.product(("", "not"), ("", "not"), ("and", "or")):
            o = spiel.Aufgabe(app, a, lambda *x: None, (0, 0, 0), "x")
            o.plaetze = list(plaetze)
            o.schaltung_pruefen()
            for _ in range(100):
                o.update(0.1)
            self.assertEqual(o.ergebnis is True, plaetze == ("", "", "and"), plaetze)


class AlleGeneratoren(unittest.TestCase):
    def test_struktur(self):
        r = random.Random(7)
        for gid in A.GEN:
            for _ in range(150):
                a = A.erzeuge(gid, r)
                with self.subTest(gid=gid):
                    self.assertIn(a["typ"], ("mc", "wf", "zahl", "tabelle", "belegung", "ordnen", "venn", "schaltung"))
                    self.assertTrue(a["frage"].strip())
                    self.assertEqual(a["gen"], gid)
                    if a["typ"] == "mc":
                        self.assertTrue(2 <= len(a["optionen"]) <= 4)
                        self.assertEqual(len(set(a["optionen"])), len(a["optionen"]), "doppelte Optionen")
                        self.assertTrue(0 <= a["loesung"] < len(a["optionen"]))

    def test_deterministisch_bei_gleichem_seed(self):
        for gid in A.GEN:
            self.assertEqual(A.erzeuge(gid, random.Random(3))["frage"], A.erzeuge(gid, random.Random(3))["frage"])


class NurStoffAusDemSkript(unittest.TestCase):
    VERBOTEN = ["Δ", "△", "symmetrische Differenz",        # nicht im Skript
                "antisymmetrisch", "asymmetrisch", "irreflexiv",
                "Wörter über", "0-1-Folgen", "g ∘ f", "|B|^|A|"]  # Relationen: nur reflexiv/symmetrisch/transitiv

    def test_keine_fremden_begriffe(self):
        import welten
        r = random.Random(5)
        for gid in A.GEN:
            for _ in range(100):
                a = A.erzeuge(gid, r)
                txt = a["frage"] + " ".join(map(str, a.get("optionen", []))) + a.get("erklaerung", "")
                for v in self.VERBOTEN:
                    self.assertNotIn(v, txt, gid)
        for w, lv in welten.alle_level():
            for v in self.VERBOTEN:
                self.assertNotIn(v, " ".join(lv[3]), lv[0])


class Darstellung(unittest.TestCase):
    def test_keine_zeile_beginnt_mit_betragsstrich(self):
        r = random.Random(9)
        for gid in A.GEN:
            for _ in range(100):
                for z in A.erzeuge(gid, r)["frage"].split("\n"):
                    if z.startswith("|"):
                        self.assertTrue(z.startswith("|  "), f"{gid}: {z}")


class Quantoren(unittest.TestCase):
    def test_nur_vorkommende_mengen_quantifiziert(self):
        r = random.Random(4)
        for _ in range(300):
            kopf, gesetz = A.erzeuge("M3_gesetz", r)["frage"].split("\n", 1)
            for m in "ABC":
                self.assertEqual(m in kopf.replace("Mengen", ""), m in gesetz, kopf + " | " + gesetz)


class Uebersetzen(unittest.TestCase):
    def test_satz_formel_loesung_passt(self):
        r = random.Random(1)
        for _ in range(300):
            a = A.erzeuge("L1_satz_formel", r)
            richtig = a["optionen"][a["loesung"]]
            # die richtige Option ist nicht äquivalent zu einer falschen (sonst wären zwei Antworten korrekt)
            self.assertEqual(a["optionen"].count(richtig), 1)

    def test_satzmuster(self):
        th = A.THEMEN_SAETZE[0]
        for seed in range(200):
            satz, f = A._satz_formel(random.Random(seed), th, 2)
            if satz.startswith("Weder"):
                self.assertEqual(f[0], "and")
                self.assertEqual(f[1][0], "not")
            if satz.startswith("Wenn"):
                self.assertEqual(f[0], "imp")
            if "genau dann, wenn" in satz:
                self.assertEqual(f[0], "eq")

    def test_formel_satz_genau_eine_richtig(self):
        r = random.Random(2)
        for _ in range(200):
            a = A.erzeuge("L1_formel_satz", r)
            self.assertEqual(len(set(a["optionen"])), len(a["optionen"]))


class Folgerung(unittest.TestCase):
    def test_kein_komma_in_der_frage(self):
        for seed in range(100):
            self.assertNotIn(",", A.erzeuge("L4_folgerung", random.Random(seed))["frage"])


class Begriffe(unittest.TestCase):
    def test_wissensfrage(self):
        a = A.erzeuge("L0_begriff", random.Random(0))
        self.assertEqual(a["typ"], "mc")
        self.assertTrue(a["frage"].endswith("…"))


if __name__ == "__main__":
    unittest.main()
