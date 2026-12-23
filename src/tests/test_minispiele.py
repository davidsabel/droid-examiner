import unittest

import pygame

from tests import hilfe
import spiel


def taste(app):
    app.ein.tasten.append(pygame.event.Event(pygame.KEYDOWN, key=pygame.K_SPACE, unicode=" "))


class TestBeam(unittest.TestCase):
    def test_teleporter_fuehrt_ins_minispiel_und_zurueck(self):
        app = hilfe.neue_app()
        for _ in range(60):
            lv = spiel.Level(app, "M2")
            if lv.teleporter:
                break
        self.assertIsNotNone(lv.teleporter)
        app.wechsel(lv)
        lv.px, lv.py = lv.teleporter[0], lv.boden_y - 1
        for _ in range(5):
            app.schritt(1 / 30)
        self.assertTrue(app.overlay and isinstance(app.overlay[-1], (spiel.Dosenwerfen, spiel.Minispiel)))
        for i in range(3000):
            if not app.overlay:
                break
            if i == 2500 and hasattr(app.overlay[-1], "beenden"):   # Spiele ohne festes Ende (z. B. Memory) abbrechen
                app.overlay[-1].beenden()
            if i % 25 == 10:
                taste(app)
                if isinstance(app.overlay[-1], spiel.SockenSchubfach):
                    app.ein.tipps.append(app.overlay[-1].kiste(0).center)
            app.schritt(1 / 30)
        self.assertFalse(app.overlay)
        self.assertIs(app.szene, lv)

    def test_volltreffer_unten_mitte_wirft_obere_mit(self):
        app = hilfe.neue_app()
        d = spiel.Dosenwerfen(app, lambda b: None)
        unten_mitte = next(x for x in d.dosen if x[7] == 0 and x[8] == 1)
        d.treffer(unten_mitte[0], unten_mitte[1] + 30)
        self.assertEqual(d.gefallen(), 4)                # die Dose selbst, die zwei darüber und die Spitze
        self.assertEqual(d.bits, 20)



class TestShooter(unittest.TestCase):
    def test_autopilot_schafft_den_shooter(self):
        app = hilfe.neue_app()
        sh = spiel.Shooter(app, "M2S")
        sh.zeichnen(pygame.Surface((spiel.W, spiel.H)))         # zeichnen vor erstem update
        app.wechsel(sh)
        sh.herzen = 99                                   # Autopilot trifft evtl. eine falsche Zahl auf dem Weg
        for _ in range(6000):
            if not isinstance(app.szene, spiel.Shooter):
                break
            ziel = [z for z in sh.zahlen if z[4] is None and z[5] and z[1] > 0]
            if ziel:
                sh.x = ziel[0][0]
                taste(app)
            app.schritt(1 / 30)
        self.assertIsInstance(app.szene, spiel.Ergebnis)
        self.assertTrue(app.szene.geschafft)

    def test_falscher_treffer_kostet_herz(self):
        app = hilfe.neue_app()
        sh = spiel.Shooter(app, "M2S")
        falsch = next(z for z in sh.zahlen if not z[5])
        falsch[1] = 300
        sh.schuesse.append([falsch[0], 300])
        h = sh.herzen
        sh.update(1 / 60)
        self.assertEqual(sh.herzen, h - 1)



class TestWeiterePerspektiven(unittest.TestCase):
    def test_zeichnen_vor_update(self):
        app = hilfe.neue_app()
        for cls, lid in ((spiel.GraphLauf, "G2L"), (spiel.Fangen, "B3F"), (spiel.Flappy, "B6F"), (spiel.GruppenSudoku, "A2S")):
            cls(app, lid).zeichnen(pygame.Surface((spiel.W, spiel.H)))

    def test_graphlauf_ist_immer_loesbar_und_sackgasse_kostet_herz(self):
        app = hilfe.neue_app()
        g = spiel.GraphLauf(app, "G2L")
        for _ in range(20):
            g.neuer_graph()
            ungerade = [v for v in range(g.n) if g.grad(v) % 2]
            self.assertIn(len(ungerade), (0, 2))                 # es gibt immer einen Eulerweg
            nb = {v: set() for v in range(g.n)}
            for a, b in g.E:
                nb[a].add(b); nb[b].add(a)
            gesehen, stapel = {0}, [0]
            while stapel:
                v = stapel.pop()
                for u in nb[v] - gesehen:
                    gesehen.add(u); stapel.append(u)
            self.assertEqual(len(gesehen), g.n)                  # zusammenhängend

    def test_fangen_und_flappy_autopilot(self):
        app = hilfe.neue_app()
        f = spiel.Fangen(app, "B3F")
        app.wechsel(f)
        f.herzen = 99
        for _ in range(9000):
            if not isinstance(app.szene, spiel.Fangen):
                break
            ziel = [z for z in f.zahlen if z[4] is None and z[5]]
            if ziel:
                f.x = max(ziel, key=lambda z: z[1])[0]
            app.schritt(1 / 30)
        self.assertIsInstance(app.szene, spiel.Ergebnis)
        app = hilfe.neue_app()
        fl = spiel.Flappy(app, "B6F")
        app.wechsel(fl)
        for _ in range(9000):
            if not isinstance(app.szene, spiel.Flappy):
                break
            ziel, _ = fl.spur_y(fl.ok)
            if fl.y > ziel + 10 and fl.vy > -100:
                taste(app)
            app.schritt(1 / 30)
        self.assertIsInstance(app.szene, spiel.Ergebnis)
        self.assertTrue(app.szene.geschafft)



class TestWeitereMinispiele(unittest.TestCase):
    def test_alle_beam_spiele_enden_und_geben_bits(self):
        for cls in (spiel.Darts, spiel.HauDenLukas, spiel.Ballons, spiel.Dosenwerfen, spiel.WhacABug, spiel.BlitzWahrheit, spiel.SockenSchubfach, spiel.BegriffeBlitz):
            app = hilfe.neue_app()
            app.wechsel(spiel.Karte(app))
            erg = []
            m = cls(app, erg.append)
            m.zeichnen(pygame.Surface((spiel.W, spiel.H)))       # zeichnen vor erstem update
            app.ueberlagern(m)
            for i in range(3000):
                if not app.overlay:
                    break
                if i % 25 == 10:
                    taste(app)
                    if isinstance(m, spiel.SockenSchubfach):
                        app.ein.tipps.append(m.kiste(i % m.k).center)
                app.schritt(1 / 30)
            self.assertFalse(app.overlay, cls.__name__)
            self.assertEqual(len(erg), 1, cls.__name__)
            self.assertGreaterEqual(erg[0], 0)

    def test_darts_wertung(self):
        d = spiel.Darts(hilfe.neue_app(), lambda b: None)
        self.assertEqual(d.wertung(d.mx, d.my)[0], 50)
        self.assertEqual(d.wertung(d.mx, d.my - d.R * 0.4)[0], 20)          # oben = 20
        self.assertEqual(d.wertung(d.mx, d.my - d.R * 0.58)[0], 60)         # Dreifach-20
        self.assertEqual(d.wertung(d.mx + d.R * 2, d.my)[0], 0)


    def test_sudoku_richtig_und_falsch(self):
        app = hilfe.neue_app()
        g = spiel.GruppenSudoku(app, "A2S")
        g.pruefen()                                      # alles leer: falsch
        self.assertTrue(g.falsch)
        for k in g.eingabe:
            g.eingabe[k] = g.tab[k[0]][k[1]]
        g.pruefen()
        self.assertEqual(g.runde, 1)
        for zeile in g.tab:                              # lateinisches Quadrat
            self.assertEqual(sorted(zeile), sorted(g.el))


    def test_memory_paare_finden(self):
        app = hilfe.neue_app()
        app.wechsel(spiel.Karte(app))
        erg = []
        m = spiel.FormelMemory(app, erg.append)
        app.ueberlagern(m)
        for paar in sorted({kt[1] for kt in m.karten}):
            ks = [k for k, kt in enumerate(m.karten) if kt[1] == paar]
            for k in ks:
                app.ein.tipps.append(m.rect(k).center)
                app.schritt(1 / 30)
        self.assertTrue(all(kt[2] for kt in m.karten))
        for _ in range(200):
            if not app.overlay:
                break
            app.schritt(1 / 30)
        self.assertEqual(erg, [20 + 8])                  # 4 Paare à 5 + Bonus 16 - 2·4


    def test_graph_zeichnen_alle_aufgaben_loesbar(self):
        app = hilfe.neue_app()
        g = spiel.GraphZeichnen(app, "G1Z")
        loesung = {"K4": None, "C5": None, "P4": None, "K23": None, "K14": None}
        for a in g.AUFGABEN:
            g.text, g.hilfe, g.n, g.test = a
            t = a[3]
            if t[0] == "iso":
                g.kanten = set(g.ziel(t[1]))
            elif t[0] in ("baum",):
                g.kanten = {frozenset((0, i)) for i in range(1, g.n)}
            elif t == ("grad", [3, 2, 2, 1, 0]):
                g.kanten = {frozenset(k) for k in ((0, 1), (0, 2), (0, 3), (1, 2))}
            elif t[0] == "grad":
                g.kanten = {frozenset((i, (i + 1) % g.n)) for i in range(g.n)}
            elif t[0] == "euler":                        # Schmetterling: zwei Dreiecke
                g.kanten = {frozenset(k) for k in ((0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0))}
            elif t[0] == "zus_kanten":
                g.kanten = {frozenset((i, (i + 1) % 4)) for i in range(4)}
            self.assertTrue(g.ok(), a[0])
            g.kanten = set()
            self.assertFalse(g.ok(), a[0])


if __name__ == "__main__":
    unittest.main()


class TestTeleporterNamen(unittest.TestCase):
    def test_alle_beam_spiele_haben_titel(self):
        import spiel
        for k in (spiel.Dosenwerfen, spiel.Darts, spiel.HauDenLukas, spiel.Ballons, spiel.WhacABug, spiel.FormelMemory,
                  spiel.BlitzWahrheit, spiel.SockenSchubfach, spiel.BegriffeBlitz):
            self.assertTrue(getattr(k, "TITEL", ""), k.__name__)


class TestMusikOhne(unittest.TestCase):
    def test_szene_ohne_musik_im_browser(self):
        """Vorspann/Outtakes haben musik = None: darf weder am Desktop noch im Browser (Stil „ruhig“) abstürzen."""
        import spiel
        k = spiel.Klang()
        k.ok, k.stil, alt = True, "ruhig", spiel.WEB
        k.js = lambda *a: None
        try:
            for web in (False, True):
                spiel.WEB = web
                k.musik_jetzt = "menu"
                k.musik(None)
                k.musik("menu")
        finally:
            spiel.WEB = alt


class TestLeiter(unittest.TestCase):
    def test_hoch_und_runter(self):
        import random
        from tests import hilfe
        import spiel
        app = hilfe.neue_app()
        for _ in range(300):
            lv = spiel.Level(app, "L1")
            if lv.leitern:
                break
        self.assertTrue(lv.leitern)
        app.wechsel(lv)
        lv.gegner, lv.cameo, lv.teleporter = [], None, None          # nichts soll den Droiden von der Leiter holen
        l = lv.leitern[0]
        lv.px, lv.py, lv.vx, lv.vy = l.centerx, lv.boden_y, 0, 0
        ein = {"v": (False,) * 5}
        lv.steuerung = lambda: ein["v"]
        for k in range(10):
            app.schritt(1 / 60)
        ein["v"] = (False, False, True, True, False)
        app.schritt(1 / 60)
        ein["v"] = (False,) * 5
        for k in range(90):
            app.schritt(1 / 60)
        self.assertAlmostEqual(lv.py, l.top, delta=2)              # oben auf der Plattform
        ein["v"] = (False, False, False, False, True)
        app.schritt(1 / 60)
        ein["v"] = (False,) * 5
        for k in range(90):
            app.schritt(1 / 60)
        self.assertAlmostEqual(lv.py, lv.boden_y, delta=2)         # wieder unten


class TestTurm(unittest.TestCase):
    def durchspielen(self, lid):
        from tests import hilfe
        import spiel
        app = hilfe.neue_app()
        lv = spiel.Turm(app, lid)
        app.wechsel(lv)
        for st in lv.stationen:
            st["geloest"] = True
        ein = {"v": (False,) * 5}
        lv.steuerung = lambda: ein["v"]

        def hin(x):                                               # zur x-Position laufen
            for _ in range(600):
                if abs(lv.px - x) < 8:
                    break
                ein["v"] = (lv.px > x, lv.px < x, False, False, False)
                app.schritt(1 / 60)
            ein["v"] = (False,) * 5
            for _ in range(20):
                app.schritt(1 / 60)
        reihe = lv.leitern if not lv.runter else lv.leitern[::-1]
        for l in reihe:
            hin(l.centerx)
            ein["v"] = (False, False, True, True, False) if not lv.runter else (False,) * 4 + (True,)
            app.schritt(1 / 60)
            ein["v"] = (False,) * 5
            for _ in range(120):
                app.schritt(1 / 60)
        hin(lv.flagge[0])
        for _ in range(30):
            app.schritt(1 / 60)
        self.assertIsInstance(app.szene, spiel.Ergebnis, lid)

    def test_hoch(self):
        self.durchspielen("M2")

    def test_runter(self):
        self.durchspielen("A4")


class TestLeiterAnspringen(unittest.TestCase):
    def test_magnet_und_anspringen(self):
        from tests import hilfe
        import spiel
        app = hilfe.neue_app()
        lv = spiel.Turm(app, "M2")
        app.wechsel(lv)
        l = lv.leitern[0]
        ein = {"v": (False,) * 5}
        lv.steuerung = lambda: ein["v"]
        lv.px, lv.py = l.centerx + 35, lv.boden_y                 # knapp neben der Leiter stehen
        for _ in range(40):
            app.schritt(1 / 60)
        self.assertLess(abs(lv.px - l.centerx), 4)                 # Magnet: an der Leiter
        lv.px, lv.py, lv.vy, lv.am_boden = l.centerx + 20, l.bottom - 120, -200, False   # im Sprung an der Leiter
        for _ in range(120):
            app.schritt(1 / 60)
        self.assertAlmostEqual(lv.py, l.top, delta=2)              # festgehalten und hochgeklettert


class TestStudioVorspann(unittest.TestCase):
    def test_laeuft_durch(self):
        app = hilfe.neue_app()
        fertig = []
        st = spiel.Studio(app, lambda: fertig.append(1))
        s = pygame.Surface((spiel.W, spiel.H))
        while not fertig:
            st.update(1 / 30)
            st.zeichnen(s)
        self.assertGreater(st.t, st.BRUELL)


class TestRallyeAuto(unittest.TestCase):
    def test_raeder_rollen_mit_der_strasse(self):
        """Räder drehen sich beim Fahren vorwärts (nie mehr als 26° je Bild) und stehen, wenn das Auto steht."""
        app = hilfe.neue_app()
        r = spiel.Rennen(app, "L1R")
        s = pygame.Surface((spiel.W, spiel.H))
        r.zeichnen(s)
        grad = [r._auto_grad if hasattr(r, "_auto_grad") else 0.0]
        for _ in range(20):
            r.t += 1 / 30
            r.weg += 15
            r.zeichnen(s)
            grad.append(r._auto_grad)
        self.assertTrue(all(0 < b - a <= 26 for a, b in zip(grad, grad[1:])))
        r.t += 1 / 30
        r.zeichnen(s)
        self.assertEqual(r._auto_grad, grad[-1])


class TestWiedereinstieg(unittest.TestCase):
    def test_nie_wieder_ins_loch(self):
        """Nach jedem Sturz steht die Figur wieder auf festem Boden – egal, wohin sie beim Fallen schaut."""
        geprueft = 0
        for saat in range(6):
            app = hilfe.neue_app(saat)
            lv = spiel.Level(app, "L0")
            app.wechsel(lv)
            boeden = sorted(lv.boeden, key=lambda b: b.x)
            for b, c in zip(boeden, boeden[1:]):
                if c.left - b.right < 60:
                    continue
                for kante, blick in ((b.right - 2, 1), (b.right - 2, -1), (c.left + 2, 1), (c.left + 2, -1)):
                    lv.gegner, lv.cameo, lv.teleporter, lv.hoehle = [], None, None, None
                    lv.herzen, lv.unverwundbar = 3, 0
                    lv.sicher, lv.blick = (kante, lv.boden_y), blick
                    lv.px, lv.py, lv.vx, lv.vy = (b.right + c.left) / 2, spiel.H + 200, 0, 0
                    app.schritt(1 / 60)
                    self.assertEqual(lv.herzen, 2)
                    for _ in range(90):
                        app.schritt(1 / 60)
                        app.overlay = []
                    self.assertIs(app.szene, lv)
                    self.assertTrue(lv.am_boden)
                    self.assertEqual(lv.herzen, 2)
                    geprueft += 1
        self.assertGreater(geprueft, 10)
