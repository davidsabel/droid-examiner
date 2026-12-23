"""Jeder Aufgabentyp gehört zu einem Abschnitt des Skripts (skript_abschnitte.py)."""
import os
import random
import re
import unittest

from tests import hilfe
import aufgaben
import skript_abschnitte as S
import spiel
import welten

SKRIPT = os.path.join(os.path.dirname(os.path.abspath(S.__file__)), "..", "ressourcen", "skins", "droiden", "referenzen", "skript")


class Skriptabschnitte(unittest.TestCase):
    def test_jeder_typ_hat_einen_eintrag(self):
        self.assertEqual(sorted(set(aufgaben.GEN) - set(S.ABSCHNITT) - set(S.OHNE_ABSCHNITT)), [], "Typ ohne Skriptabschnitt")
        self.assertEqual(sorted((set(S.ABSCHNITT) | set(S.OHNE_ABSCHNITT)) - set(aufgaben.GEN)), [], "Typ gibt es nicht mehr")
        self.assertEqual(sorted(set(S.ABSCHNITT) & set(S.OHNE_ABSCHNITT)), [])

    def test_typen_ohne_abschnitt_kommen_in_keinem_level_vor(self):
        with open(welten.__file__, encoding="utf-8") as f:
            text = f.read()
        for g in S.OHNE_ABSCHNITT:
            self.assertNotIn(f'"{g}"', text)

    def test_typen_ohne_abschnitt_kommen_in_keinem_quiz_vor(self):
        self.assertEqual(set(aufgaben.NICHT_IM_SPIEL), set(S.OHNE_ABSCHNITT))
        app = hilfe.neue_app()
        for art in ("training", "speed", "endlos", "bossrush", "pruefung"):
            q = spiel.Quiz(app, art)
            self.assertEqual(set(q.gids + getattr(q, "plan", [])) & set(S.OHNE_ABSCHNITT), set(), art)

    def test_tiefgestellt(self):
        self.assertEqual(aufgaben.tiefstellen("K_5, K_3,3, C_6, (ℤ_12, +), ℤ_n, ℤ_9*"), "K₅, K₃,₃, C₆, (ℤ₁₂, +), ℤₙ, ℤ₉*")
        for g in aufgaben.GEN:
            for i in range(30):
                a = aufgaben.erzeuge(g, random.Random(i))
                self.assertNotRegex(" ".join([a["frage"], str(a.get("erklaerung")), *map(str, a.get("optionen", []))]), "[ℤKC]_", g)

    @unittest.skipUnless(os.path.isdir(SKRIPT), "Skriptquellen liegen nicht vor")
    def test_abschnitte_gibt_es_im_skript(self):
        for kap in S.KAPITEL:
            with open(os.path.join(SKRIPT, f"chapter-{kap}.tex"), encoding="utf-8", errors="replace") as f:
                titel = set(re.findall(r"\\(?:sub)?section\*?\{([^}]*)\}", f.read()))
            for g, (k, abschnitt) in S.ABSCHNITT.items():
                if k == kap:
                    self.assertIn(abschnitt, titel, g)


if __name__ == "__main__":
    unittest.main()
