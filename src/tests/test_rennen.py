import random
import unittest

from tests import hilfe
import aufgaben
import spiel
import welten


def renn_level():
    return [lv for _w, lv in welten.alle_level() if lv[5:6] in (("rennen",), ("tunnel",))]


def szene(app, lv):
    return (spiel.Tunnel if lv[5] == "tunnel" else spiel.Rennen)(app, lv[0])


class TestRennen(unittest.TestCase):
    def test_es_gibt_rennlevel(self):
        self.assertTrue(renn_level())

    def test_aufgaben_passen_aufs_tor(self):
        app = hilfe.neue_app()
        for lv in renn_level():
            rn = szene(app, lv)
            r = random.Random(3)
            for gid in lv[2]:
                ok = sum(rn.passt(aufgaben.erzeuge(gid, r)) for _ in range(40))
                self.assertGreater(ok, 15, gid)

    def test_ziel_und_niederlage(self):
        for lv, richtig in [(lv, x) for lv in renn_level() for x in (True, False)]:
            app = hilfe.neue_app()
            rn = szene(app, lv)
            app.wechsel(rn)
            for _ in range(5000):
                if not isinstance(app.szene, spiel.Rennen):
                    break
                if rn.ende is None and rn.meldung is None:
                    rn.ziel_spur = rn.ok if richtig else (rn.ok + 1) % len(rn.opts)
                    rn.spur = rn.ziel_spur
                    rn.tor_x = min(rn.tor_x, rn.AUTO_X + 200)
                    rn.losgefahren = True
                app.schritt(1 / 30)
            self.assertIsInstance(app.szene, spiel.Ergebnis)
            self.assertEqual(app.szene.geschafft, richtig)
            if richtig:
                self.assertEqual(rn.tor_nr, spiel.Rennen.TORE)
                self.assertEqual(app.sp.d["sterne"][rn.lid], 3)


    def test_zeichnen_vor_erstem_update(self):
        """Nach dem Knopfdruck wird die neue Szene im selben Bild gezeichnet, bevor update lief."""
        import pygame
        app = hilfe.neue_app()
        for lv in renn_level():
            szene(app, lv).zeichnen(pygame.Surface((spiel.W, spiel.H)))


if __name__ == "__main__":
    unittest.main()


class TestLueckenRennen(unittest.TestCase):
    def test_sieb_und_produkt_autopilot(self):
        import pygame
        for lid in ("M5S", "M4P"):
            app = hilfe.neue_app()
            m = spiel.Merkzettel(app, lid)
            app.wechsel(m)
            app.schritt(1 / 30)
            m.knoepfe[0].aktion()
            g = app.szene
            g.zeichnen(pygame.Surface((spiel.W, spiel.H)))
            for _ in range(5000):
                if isinstance(app.szene, spiel.Ergebnis):
                    break
                g.ziel_spur = g.ok
                app.schritt(1 / 30)
            self.assertIsInstance(app.szene, spiel.Ergebnis, lid)
            self.assertEqual(g.eingetragen, g.werte)
            self.assertEqual(g.fehler, 0)


class TestGenauEineRichtigeSpur(unittest.TestCase):
    def test_keine_zweite_richtige_antwort_auf_den_spuren(self):
        """Aufgaben mit mehreren richtigen Antworten („gueltig“): nur eine Spur darf richtig sein."""
        app = hilfe.neue_app()
        for lv in renn_level():
            rn = szene(app, lv)
            rn.r = random.Random(7)
            for _ in range(60):
                rn.neue_frage()
                g = rn.a.get("gueltig")
                if rn.a["typ"] == "zahl" and g:
                    treffer = [o for o in rn.opts if int(o) in set(g)]
                    self.assertEqual(treffer, [rn.opts[rn.ok]], (lv[0], rn.a["frage"]))
