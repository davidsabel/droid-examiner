"""Lean-Prüfung: Listen vollständig, und Gegenprobe – verfälschte Lösungen muss Lean ablehnen (je Aufgabentyp)."""
import copy
import os
import random
import unittest
from unittest import mock

from tests import hilfe  # noqa: F401
import aufgaben
import lean_pruefen
import lean_saetze as L


def verfaelschen(a):
    """Kopie der Aufgabe mit falscher Lösung."""
    a = copy.deepcopy(a)
    if "gueltig" in a:                                   # eine richtige Antwort würde nicht mehr akzeptiert
        a["gueltig"] = list(a["gueltig"])[:-1]
    elif a["typ"] == "wf":
        a["loesung"] = not a["loesung"]
    elif a["typ"] == "zahl":
        a["loesung"] += 1
    elif a["typ"] == "tabelle":
        a["werte"] = [list(sp) for sp in a["werte"]]
        a["werte"][-1][0] = not a["werte"][-1][0]
    elif a["typ"] == "schaltung":
        a["soll"][-1] = {"and": "or", "or": "and"}[a["soll"][-1]]
    elif a["typ"] == "venn":
        a["loesung"] = set(a["loesung"]) ^ {1}
    else:
        a["loesung"] = (a["loesung"] + 1) % len(a["optionen"])
    return a


class Listen(unittest.TestCase):
    def test_jeder_typ_steht_in_genau_einer_liste(self):
        L.liste_pruefen()

    def test_neuer_typ_ohne_eintrag_faellt_auf(self):
        with mock.patch.dict(aufgaben.GEN, {"X9_neu": None}):
            self.assertRaisesRegex(L.Abweichung, "X9_neu", L.liste_pruefen)

    def test_unbekannte_behauptung_bricht_ab(self):
        for liste in ("INDUKTIONSBEWEISE", "INDUKTIONS_BEWEISE"):
            eintrag = ("Für alle n gilt etwas Neues.",) + tuple(getattr(aufgaben, liste)[0][1:])
            with mock.patch.object(aufgaben, liste, [eintrag]):
                self.assertRaisesRegex(L.Abweichung, "etwas Neues", L.zusatz)


@unittest.skipUnless(lean_pruefen.GEBAUT, "kein gebautes Mathlib (lean_projekt/: lake exe cache get)")
class Gegenprobe(unittest.TestCase):
    def test_lean_lehnt_verfaelschte_loesungen_ab(self):
        faelle = []
        for gid in L.PRUEFER:
            gefunden = 0
            for i in range(40):
                a = aufgaben.erzeuge(gid, random.Random(f"gegenprobe/{gid}/{i}"))
                try:
                    L.PRUEFER[gid](a)
                except L.NichtPruefbar:
                    continue
                faelle.append((gid, i, a, L.PRUEFER[gid](verfaelschen(a))))
                gefunden += 1
                if gefunden == 2:
                    break
            self.assertEqual(gefunden, 2, gid)
        fehler, _ = lean_pruefen.Umgebung().pruefen([s for *_, saetze in faelle for s in saetze], name="Gegenprobe")
        durch = [(gid, i, a["frage"]) for gid, i, a, saetze in faelle if not any(s in fehler for s in saetze)]
        self.assertEqual(durch, [], "Lean hat falsche Lösungen akzeptiert")


if __name__ == "__main__":
    unittest.main()
