"""Spiel-Logik kopflos: Steuerung, Sprung, Grundkurs, Merkzettel-Layout."""
import os
import unittest
from unittest import mock

import pygame

from tests import hilfe
import spiel


def finger(t, x, y, f=1):
    pygame.event.post(pygame.event.Event(t, x=x / 1280, y=y / 720, finger_id=f, dx=0, dy=0, touch_id=0))


def echt(app, n):                        # Touch-Erkennung braucht echte Zeit
    for _ in range(n):
        app.schritt(1 / 60)
        pygame.time.wait(16)


class Steuerung(unittest.TestCase):
    def setUp(self):
        self.app = hilfe.neue_app()
        self.app.ein.touch = True
        self.app.sp.d["steuerung"] = "wischen"
        self.L = spiel.Level(self.app, "L1")
        self.app.wechsel(self.L)
        self.L.stationen, self.L.gegner = [], []
        echt(self.app, 10)

    def test_god_code_nur_als_pruefwert(self):
        """Der God-Mode-Code steht nicht im Quelltext; GEHEIMNISSE.md nennt ihn, und er funktioniert weiterhin."""
        import re
        quelle = open(spiel.__file__, encoding="utf-8").read()
        geheim = os.path.join(os.path.dirname(spiel.__file__), "GEHEIMNISSE.md")
        if not os.path.exists(geheim):
            self.skipTest("GEHEIMNISSE.md fehlt (öffentliche Fassung)")
        codes = [c for c in re.findall(r"\b\w{7}\b", open(geheim, encoding="utf-8").read()) if spiel.ist_god_code(c)]
        self.assertEqual(len(set(codes)), 1)
        self.assertNotIn(codes[0], quelle)
        self.assertFalse(spiel.ist_god_code("1234567"))

    def test_halten_rechts_laeuft(self):
        x0 = self.L.px
        finger(pygame.FINGERDOWN, 1100, 500)
        echt(self.app, 30)
        self.assertGreater(self.L.px - x0, 100)

    def test_tipp_mit_zweitem_finger_springt_aus_dem_lauf(self):
        finger(pygame.FINGERDOWN, 1100, 500, 1)
        echt(self.app, 30)
        x0, hoch = self.L.px, self.L.py
        finger(pygame.FINGERDOWN, 300, 500, 2)
        echt(self.app, 4)
        finger(pygame.FINGERUP, 300, 500, 2)
        for _ in range(50):
            echt(self.app, 1)
            hoch = min(hoch, self.L.py)
        self.assertGreater(self.L.boden_y - hoch, 150, "zu niedrig gesprungen")
        self.assertGreater(self.L.px - x0, 250, "beim Sprung abgebremst")


class Grundkurs(unittest.TestCase):
    def test_angebot_nach_zwei_grundfehlern_und_durchlauf(self):
        app = hilfe.neue_app()
        app.sp.d["grundkurs_angeboten"] = False
        app.sp.d["basis_fehler"] = 0
        L = spiel.Level(app, "L0")
        app.wechsel(L)
        L.gids = ["L0_junktor"]
        for _ in range(2):
            L.station_oeffnen(L.stationen[0])
            o = app.overlay[-1]
            o.antwort("sicher-falsch")
            o.schliessen()
            L.unverwundbar = 0
            hilfe.schritte(app, 3)
        self.assertIsInstance(app.overlay[-1], spiel.Angebot)
        app.overlay[-1].start()
        hilfe.schritte(app, 1)
        g = app.szene
        for _ in range(100):
            if not isinstance(app.szene, spiel.Grundkurs):
                break
            g.antwort(g.loesung)
        self.assertIsInstance(app.szene, spiel.GrundkursFertig)

    def test_junktor_tabellen(self):
        f = {z: fn for z, _, _, fn, _ in spiel.JUNKTOREN}
        self.assertFalse(f["→"](True, False))
        self.assertTrue(f["→"](False, False))
        self.assertTrue(f["↔"](False, False))
        self.assertFalse(f["∧"](True, False))


class Layout(unittest.TestCase):
    def test_stichpunkte_passen_in_box(self):
        hilfe.neue_app()
        import welten
        s = pygame.Surface((1280, 720))
        for w, lv in welten.alle_level():
            r = pygame.Rect(180, 230, 720, 300)
            with self.subTest(lv=lv[0]):
                self.assertLessEqual(spiel.stichpunkte(s, lv[3], r, 28), r.height + 20)


class Szenen(unittest.TestCase):
    def test_alle_merkzettel_und_level_starten(self):
        import welten
        app = hilfe.neue_app()
        for w, lv in welten.alle_level():
            app.wechsel(spiel.Merkzettel(app, lv[0]))
            hilfe.schritte(app, 2)
            app.wechsel(spiel.Level(app, lv[0]))
            hilfe.schritte(app, 2)


class Kontakt(unittest.TestCase):
    def test_knopf_auf_dem_startschirm_oeffnet_die_homepage(self):
        app = hilfe.neue_app()
        app.sp.d["urkunden"] = {"gesamtsieg": "1.1.2026"}          # mit Siegerehrung: voller Startschirm
        app.wechsel(spiel.Titel(app))
        k = next(k for k in app.szene.knoepfe if "davidsabel.de" in k.text)
        self.assertTrue(pygame.Rect(0, 0, spiel.W, spiel.H).contains(k.rect))
        self.assertFalse([x.text for x in app.szene.knoepfe if x is not k and x.rect.colliderect(k.rect)])
        with mock.patch("webbrowser.open") as auf:
            app.ein.tipps.append(k.rect.center)
            app.schritt(1 / 60)
            hilfe.schritte(app, 20)
        auf.assert_called_once_with("https://www.cs.hs-rm.de/~sabel/")


if __name__ == "__main__":
    unittest.main()
