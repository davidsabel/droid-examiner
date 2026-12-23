import os
import unittest

import pygame

from tests import hilfe
import erklaerungen
import spiel
import welten


class TestErklaerung(unittest.TestCase):
    def test_uebersicht_hat_je_gebiet_acht_und_zeigt_jede_folie_genau_einmal(self):
        for welt, keys in erklaerungen.THEMEN.items():
            self.assertEqual(len(keys), 8, welt)
        gezeigt = [f[0] for keys in erklaerungen.THEMEN.values() for k in keys for f in erklaerungen.EINHEITEN[k][1]]
        ganz = [f[0] for k, (_, folien) in erklaerungen.EINHEITEN.items() if k not in erklaerungen.TEILE for f in folien]
        self.assertEqual(sorted(gezeigt), sorted(ganz))
        for b in (1280, 1100):                                        # breit und 4:3: Beschriftung passt auf den Knopf
            breite = (b - 40 - 5 * 14) / 6 - 16
            for keys in erklaerungen.THEMEN.values():
                for k in keys:
                    for zeile in erklaerungen.KURZ.get(k, erklaerungen.EINHEITEN[k][0]).split("\n"):
                        self.assertLessEqual(spiel.font(20 if b == 1280 else 16, "fett").size(zeile)[0], breite, (k, b))

    def test_alle_einheiten_laufen_durch(self):
        for key in erklaerungen.EINHEITEN:
            app = hilfe.neue_app()
            zurueck = []
            e = spiel.Erklaerung(app, key, lambda: zurueck.append(1))
            app.wechsel(e)
            for _ in range(200):
                if zurueck:
                    break
                for _ in range(20):
                    app.schritt(1 / 30)
                e.weiter()
            self.assertTrue(zurueck, key)

    def test_zuordnung_nur_echte_level(self):
        ids = {lv[0] for w in welten.WELTEN for lv in w["level"]}
        for lid, key in erklaerungen.ZU_LEVEL.items():
            self.assertIn(lid, ids)
            self.assertIn(key, erklaerungen.EINHEITEN)

    def test_jedes_level_hat_erklaerung_und_jede_steht_in_der_uebersicht(self):
        self.assertEqual({lv[0] for w in welten.WELTEN for lv in w["level"]}, set(erklaerungen.ZU_LEVEL))
        for key, (_, folien) in erklaerungen.EINHEITEN.items():
            for titel, _zeilen, bild in folien:
                self.assertTrue(hasattr(spiel.ErklaerBild, bild) or bild in spiel.BEWEISGERUESTE or bild in spiel.RECHNUNGEN, (key, titel, bild))

    def test_uebersicht_oeffnet_und_kehrt_zurueck(self):
        app = hilfe.neue_app()
        u = spiel.Erklaerungen(app)
        app.wechsel(u)
        app.schritt(1 / 30)
        u.knoepfe[1].aktion()
        app.schritt(1 / 30)
        self.assertIsInstance(app.szene, spiel.Erklaerung)
        app.szene.zurueck()
        app.schritt(1 / 30)
        self.assertIsInstance(app.szene, spiel.Erklaerungen)

    def test_merkzettel_knopf(self):
        app = hilfe.neue_app()
        m = spiel.Merkzettel(app, "B5")
        k = [k for k in m.knoepfe if "Erklärung" in k.text][0]
        k.aktion()
        app.schritt(1 / 30)
        self.assertIsInstance(app.szene, spiel.Erklaerung)


class TestNameUndUrkunde(unittest.TestCase):
    def test_name_eingeben_und_auf_urkunde(self):
        app = hilfe.neue_app()
        n = spiel.NamenEingabe(app)
        app.wechsel(n)
        n.name = ""
        for c in "ADA":
            n.zeichen(c)
        n.speichern()
        self.assertEqual(app.sp.d["name"], "Ada")
        for uid, titel, text_ in spiel.URKUNDEN:
            im = spiel.urkunde_bild(titel, text_, "1.1.2027", uid=uid, name="Ada")
            self.assertGreater(im.get_width(), 100)


class TestLautstaerke(unittest.TestCase):
    def test_regler_und_stil(self):
        app = hilfe.neue_app()
        l = spiel.Lautstaerke(app)
        app.wechsel(l)
        l.stil("ruhig")
        self.assertEqual(app.klang.stil, "ruhig")
        r = l.regler()["vol_musik"]
        app.ein.tipps.append((r.left + r.width * 0.25, r.centery))
        app.ein.zeiger["m"] = (r.left + r.width * 0.25, r.centery)
        app.schritt(1 / 30)
        self.assertAlmostEqual(app.klang.vol_musik, 0.25, delta=0.02)
        l.stil("aus")
        self.assertEqual(app.klang.musik_lautstaerke(), 0)


class TestParcours(unittest.TestCase):
    def test_kriechtunnel_und_treppe(self):
        import pygame
        app = hilfe.neue_app()
        lv = spiel.Level(app, "G1")
        app.wechsel(lv)
        bd = max(lv.boeden, key=lambda b: b.width)
        lv.gegner, lv.stationen, lv.plattformen = [], [], []
        lv.teleporter = lv.cameo = lv.fund = lv.hoehle = None
        bd = pygame.Rect(0, lv.boden_y, 5000, 200)            # flache, freie Strecke – kein Zufall
        lv.boeden = [bd]
        lv.geheim = None
        lv.decken = [pygame.Rect(bd.x + 200, lv.boden_y - 190, 200, 124)]
        lv.stufen = [pygame.Rect(bd.x + 500, lv.boden_y - 30, 56, 30)]
        lv.px, lv.py, lv.am_boden = bd.x + 150, lv.boden_y, True
        alt = pygame.key.get_pressed
        pygame.key.get_pressed = lambda: type("K", (dict,), {"__getitem__": lambda s, k: k in (pygame.K_RIGHT, pygame.K_DOWN)})()
        try:
            for _ in range(150):
                app.schritt(1 / 30)
                if lv.px > bd.x + 420:
                    break
            self.assertGreater(lv.px, bd.x + 400)              # durch den Tunnel gekrochen
            pygame.key.get_pressed = lambda: type("K", (dict,), {"__getitem__": lambda s, k: k == pygame.K_RIGHT})()
            for _ in range(60):
                app.schritt(1 / 30)
                if bd.x + 510 < lv.px < bd.x + 550:
                    self.assertAlmostEqual(lv.py, lv.boden_y - 30, delta=2)   # auf der Stufe
                    break
        finally:
            pygame.key.get_pressed = alt


class TestMusikwahl(unittest.TestCase):
    def test_siegerehrung_nie_wie_menue(self):
        """Auch im ruhigen Stil muss sich die Musik beim Start der Siegerehrung ändern."""
        app = hilfe.neue_app()
        for stil in ("standard", "ruhig"):
            app.klang.stil = stil
            for stueck in ("sieg_pokal", "abspann"):
                self.assertNotEqual(app.klang.musik_datei("menu"), app.klang.musik_datei(stueck))


class TestMentoren(unittest.TestCase):
    def test_alle_kommen_herein_und_bleiben_stehen(self):
        app = hilfe.neue_app()
        k = spiel.Karte(app, 0)
        s = pygame.Surface((spiel.W, spiel.H))
        for i in range(len(welten.WELTEN)):
            k.reiter(i)
            for _ in range(60):
                k.t += 0.2
                k.zeichnen(s)
        for team in spiel.MENTOREN.values():
            for wer in team:
                self.assertIn(wer, spiel.MENTOR_TROST)
        for wer in spiel.STUDIS:
            self.assertTrue(any(wer in team for team in spiel.MENTOREN.values()), wer)      # alle sind irgendwo Mentor
            for thema in ("standard", "weihnacht", "ostern"):
                spiel.THEMA["id"] = thema
                spiel.mentor_zeichnen(s, wer, "Hallo!", (900, 600), 3.0, jubeln=True)
            spiel.THEMA["id"] = "standard"
            for jubeln in (False, True):
                spiel.mentor_zeichnen(s, wer, "Hallo!", (900, 600), 3.0, jubeln=jubeln)


class TestKartenzaehler(unittest.TestCase):
    def test_reiter_zaehlt_alle_kacheln_auch_den_boss(self):
        app = hilfe.neue_app()
        w = welten.WELTEN[0]
        app.sp.d["sterne"] = {lv[0]: 1 for lv in w["level"]}
        k = spiel.Karte(app, 0)
        n = len(k.kacheln)
        self.assertTrue(k.knoepfe[1].text.endswith(f"\n{n - 1}/{n}"))
        app.sp.d["sterne"]["BOSS_" + w["id"]] = 1
        self.assertTrue(spiel.Karte(app, 0).knoepfe[1].text.endswith(f"\n{n}/{n}"))


class TestPfeile(unittest.TestCase):
    def test_pfeile_wie_im_skript(self):
        """Im Skript steht für Implikation und Äquivalenz immer der einfache Pfeil."""
        ordner = os.path.dirname(os.path.abspath(spiel.__file__))
        for datei in ("spiel.py", "aufgaben.py", "welten.py", "erklaerungen.py", "begriffe.py"):
            with open(os.path.join(ordner, datei), encoding="utf-8") as f:
                text = f.read()
            self.assertNotIn("\u21d2", text, datei)
            self.assertNotIn("\u21d4", text, datei)


class TestMusikMenue(unittest.TestCase):
    def test_beschreibung_passt_zum_stil(self):
        app = hilfe.neue_app()
        sz = spiel.Lautstaerke(app)
        alt, texte = spiel.blit_txt, []
        spiel.blit_txt = lambda s, text, *a, **k: (texte.append(text), alt(s, text, *a, **k))[1]
        try:
            for stil, anfang in (("standard", "Standard:"), ("ruhig", "Ruhig:"), ("aus", "Aus:")):
                texte.clear()
                sz.stil(stil)
                sz.zeichnen(app.screen if hasattr(app, "screen") else spiel.pygame.display.get_surface())
                self.assertEqual([t for t in texte if t in sz.BESCHREIBUNG.values()], [sz.BESCHREIBUNG[stil]])
                self.assertTrue(sz.BESCHREIBUNG[stil].startswith(anfang))
        finally:
            spiel.blit_txt = alt
            sz.stil("standard")


class TestMentorWechsel(unittest.TestCase):
    def test_startschirm_zeigt_reihum_alle(self):
        app = hilfe.neue_app()
        app.__dict__.pop("titel_gast", None)
        self.assertEqual({spiel.Titel(app).gaeste[0] for _ in spiel.STUDIS}, set(spiel.STUDIS))
        self.assertEqual({spiel.Titel(app).gaeste[1] for _ in spiel.STUDIS}, set(spiel.STUDIS))
        for _ in spiel.STUDIS:
            self.assertEqual(len(set(spiel.Titel(app).gaeste)), 2)

    def test_team_wechselt_sich_ab(self):
        app = hilfe.neue_app()
        for welt, team in spiel.MENTOREN.items():
            folge = [spiel.mentor_besuch(app, welt) for _ in range(4)]
            self.assertEqual(set(folge[:2]), set(team))
            self.assertEqual(folge[:2], folge[2:])
            self.assertEqual(spiel.mentor_jetzt(app, welt), folge[-1])


class TestShop(unittest.TestCase):
    def test_alle_kacheln_sichtbar(self):
        alt = spiel.W
        try:
            for breite in (1600, 1280, 1100):
                spiel.W = breite
                app = hilfe.neue_app()
                for r in range(len(spiel.Shop.REITER)):
                    for k in spiel.Shop(app, r).knoepfe:
                        self.assertTrue(pygame.Rect(0, 0, breite, spiel.H).contains(k.rect), (breite, r, k.rect))
                        if isinstance(k, spiel.Kachel):      # Texte: in der Breite, unter dem Bild, ohne Überlappung
                            teile = k.einteilen()
                            self.assertGreaterEqual(teile[0][3], k.bild)
                            for (t1, px, art, y), n in zip(teile, teile[1:] + [(0, 0, 0, k.rect.height)]):
                                self.assertLessEqual(spiel.font(px, art).size(t1)[0], k.rect.width - 10, t1)
                                self.assertLessEqual(y + px, n[3], (breite, r, t1))
        finally:
            spiel.W = alt


class TestKlappe(unittest.TestCase):
    def test_klappe_schlaegt_je_outtake_einmal(self):
        app = hilfe.neue_app()
        f = spiel.Finale(app)
        gespielt = []
        app.klang.stimme = gespielt.append
        f.t = f.T_OUTTAKES
        while f.t < f.T_ABSPANN:
            f.sprechen()
            f.t += 1 / 30
        self.assertEqual(gespielt.count("klappe"), len(f.OUTTAKES))
        self.assertEqual(gespielt[:2], ["klappe", "ot_0_a"])

    def test_jedes_outtake_hat_ein_eigenes_set_und_das_filmteam_ist_nicht_immer_da(self):
        f = spiel.Finale(hilfe.neue_app())
        self.assertEqual(len({n for n, _ in f.SETS}), len(f.OUTTAKES))
        self.assertTrue({"", "kamera", "mikro"} == {w for _, w in f.SETS})
        s = pygame.Surface((1280, 720))
        for p in f.plan:
            for v in (0.5, p["r"] + 0.2, p["e"] + 0.5, p["l"] + 1.5):
                f.outtake(s, p["start"] + v)


class TestFinale(unittest.TestCase):
    def test_winken_gibt_es_in_jeder_saison(self):
        hilfe.neue_app()
        alt = spiel.THEMA["id"]
        try:
            for thema in ("standard", "weihnacht", "ostern"):
                spiel.THEMA["id"] = thema
                for wer in spiel.STUDIS:
                    a = spiel.anim(f"{wer}_gruss")
                    self.assertEqual(a.name, f"{wer}_gruss" if thema == "standard" else f"{wer}_{thema}_gruss")
                    self.assertEqual(len(a.bilder), 8)
                    self.assertEqual(spiel.anim(f"{wer}_lachen").name, f"{wer}_lachen" + ("" if thema == "standard" else f"_{thema}"))
                    self.assertGreater(spiel.jubel_bild(wer, 150, 0.4).get_width(), 20)
            spiel.THEMA["id"] = "standard"
            hoehen = {spiel.jubel_bild("kim", 150, t / 20).get_height() for t in range(40)}
            self.assertGreater(len(hoehen), 5 if "kim_jubeln" not in spiel.Anim.META else 0)      # Kim hüpft, statt zu lachen
        finally:
            spiel.THEMA["id"] = alt

    def test_lerngruppe_verbeugt_sich_gleichzeitig_beim_pokal(self):
        app = hilfe.neue_app()
        f, alt, rufe = spiel.Finale(app), spiel.verbeugung, []
        spiel.verbeugung = lambda wer, h, q: rufe.append((wer, q)) or alt(wer, h, q)
        try:
            f.t = f.T_POKAL + f.T_VERBEUGEN + 0.9
            f.zeichnen(spiel.pygame.Surface((spiel.W, spiel.H)))
        finally:
            spiel.verbeugung = alt
        self.assertEqual({w for w, _ in rufe}, set(spiel.STUDIS))
        self.assertEqual(len({q for _, q in rufe}), 1)

    def test_finale_laeuft_durch(self):
        app = hilfe.neue_app()
        f = spiel.Finale(app)
        app.wechsel(f)
        while not f.fertig:
            app.schritt(1 / 5)
        self.assertIsInstance(app.szene, spiel.Titel)
