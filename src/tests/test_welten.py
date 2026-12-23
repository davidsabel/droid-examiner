import unittest

from tests import hilfe  # noqa: F401
import aufgaben
import welten


class Welten(unittest.TestCase):
    def test_schrift_in_der_spiegelwelt_ist_lesbar(self):
        """Die Welt ist gespiegelt, das Fragezeichen auf dem Terminal aber nicht."""
        import pygame
        import spiel
        for lid in sorted(spiel.SPIEGEL_LEVEL):
            app = hilfe.neue_app()
            lv = spiel.Level(app, lid)
            st = lv.stationen[0]
            lv.kamera = st["x"] - 500
            lv.gegner, lv.flieger, lv.begleiter, lv.partikel, lv.cameo, lv.px = [], [], [], [], None, st["x"] + 3000
            bild = pygame.Surface((spiel.W, spiel.H))
            lv.welt(bild)
            im = spiel.txt("?", 46, spiel.WEISS, "fett")
            r = im.get_rect(center=(spiel.W - 1 - 500, st.get("y", lv.boden_y) - 130))      # Spiegeln: x → W − 1 − x
            maske = pygame.mask.from_surface(im, 250)
            soll = [(x, y) for x in range(r.width) for y in range(r.height) if maske.get_at((x, y))]
            weiss = sum(bild.get_at((r.x + x, r.y + y))[:3] == spiel.WEISS[:3] for x, y in soll)
            self.assertGreater(len(soll), 50)
            self.assertGreater(weiss / len(soll), 0.95, lid)
            self.assertFalse(spiel.SPIEGELSCHRIFT[0])

    def test_level_ids_eindeutig(self):
        ids = [lv[0] for w, lv in welten.alle_level()]
        self.assertEqual(len(ids), len(set(ids)))

    def test_alle_generatoren_existieren(self):
        for w, lv in welten.alle_level():
            for g in lv[2]:
                self.assertIn(g, aufgaben.GEN, f"{lv[0]}: {g}")

    def test_boss_listen_existieren(self):
        for w in welten.WELTEN:
            for g in welten.boss_gids(w):
                self.assertIn(g, aufgaben.GEN, f"{w['id']}: {g}")

    def test_logik_boss_klausurnah(self):
        w = next(w for w in welten.WELTEN if w["id"] == "logik")
        b = welten.boss_gids(w)
        for g in ("L1_satz_formel", "L4_klasse", "L0_aussage"):
            self.assertIn(g, b)
        self.assertNotIn("L3_anzahl", b)

    def test_kein_stoff_ausserhalb_der_vorlesung(self):
        for g in ("R2_anzahl", "B6_woerter", "R1_relationen_zahl", "R2_komposition", "B2_sqrt2", "A4_rsa", "A2_phi"):                            # Funktionen abzählen: nicht im Skript
            self.assertNotIn(g, aufgaben.GEN)

    def test_merkzettel_nicht_leer(self):
        for w, lv in welten.alle_level():
            self.assertTrue(lv[3], lv[0])


if __name__ == "__main__":
    unittest.main()
