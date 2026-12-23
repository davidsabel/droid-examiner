"""Minispiele: Kein Text ragt seitlich über den Kasten, in dem er steht, oder über den Bildschirmrand.

Gemeldet wird nur, was in zwei geprüften Bildern an derselben Stelle steht: Tore, Türen und Zahlen, die gerade
ins Bild fahren, dürfen angeschnitten sein."""
import unittest
from unittest import mock

import pygame

from tests import hilfe
import spiel
import welten

KLASSEN = {"rennen": spiel.Rennen, "tunnel": spiel.Tunnel, "shooter": spiel.Shooter, "graphlauf": spiel.GraphLauf,
           "fangen": spiel.Fangen, "flappy": spiel.Flappy, "sudoku": spiel.GruppenSudoku, "sieb": spiel.SiebRennen,
           "produkt": spiel.ProduktRennen, "zeichnen": spiel.GraphZeichnen}
BEAM = [spiel.Dosenwerfen, spiel.Darts, spiel.HauDenLukas, spiel.Ballons, spiel.WhacABug, spiel.FormelMemory,
        spiel.BlitzWahrheit, spiel.SockenSchubfach, spiel.BegriffeBlitz]


class Waechter:
    """Zeichnet eine Szene und merkt sich Texte, die seitlich aus ihrem Kasten oder aus dem Bild ragen."""
    def __init__(self):
        self.fehler = set()
        self.vorher = set()                                      # Auffälligkeiten im vorigen Bild

    def zeichne(self, szene, name):
        bild = pygame.Surface((spiel.W, spiel.H))
        kaesten, jetzt = [], set()
        rect_echt, txt_echt = pygame.draw.rect, spiel.blit_txt

        def rect(ziel, farbe, r, width=0, *a, **kw):
            r = pygame.Rect(r)
            if ziel is bild and width == 0 and r.width >= 120 and r.height >= 24:
                kaesten.append(r)
            return rect_echt(ziel, farbe, r, width, *a, **kw)

        def blit_txt(ziel, s, px, pos, *a, **kw):
            t = txt_echt(ziel, s, px, pos, *a, **kw)
            if ziel is bild and len(s.strip()) > 2:              # einzelne Zeichen schweben als Deko durchs Bild
                wo = (s, t.x, t.y)
                if bild.get_rect().collidepoint(t.center) and (t.left < 0 or t.right > spiel.W):
                    jetzt.add((wo, f"{name}: über den Bildrand ({t.left}…{t.right}): {s}"))
                kasten = next((k for k in reversed(kaesten) if k.collidepoint(t.center)), None)
                if kasten and (t.left < kasten.left or t.right > kasten.right):
                    jetzt.add((wo, f"{name}: breiter als der Kasten ({t.width} > {kasten.width}): {s}"))
            return t
        with mock.patch.object(pygame.draw, "rect", rect), mock.patch.object(spiel, "blit_txt", blit_txt):
            szene.zeichnen(bild)
        self.fehler |= {text for _, text in jetzt & self.vorher}
        self.vorher = jetzt


class Rahmen(unittest.TestCase):
    def test_shooter_und_fangen_alle_texte(self):
        w = Waechter()
        app = hilfe.neue_app()
        for cls, lid in ((spiel.Shooter, "M2S"), (spiel.Fangen, "B3F")):
            for _ in range(25):
                sp = cls(app, lid)
                w.zeichne(sp, f"{lid} Aufgabe")
                w.zeichne(sp, f"{lid} Aufgabe")
                for verpasst in ([], sorted(sp.T)):              # Auflösung ohne und mit (allen) verpassten Zahlen
                    for z in sp.zahlen:
                        z[4] = 0
                    sp.verpasst, sp.meldung = verpasst, None
                    sp.update(1 / 60)
                    self.assertIsNotNone(sp.meldung)
                    w.zeichne(sp, f"{lid} Auflösung")
                    w.zeichne(sp, f"{lid} Auflösung")
        self.assertEqual(sorted(w.fehler), [], "\n" + "\n".join(sorted(w.fehler)[:20]))

    def test_alle_level_minispiele(self):
        w = Waechter()
        app = hilfe.neue_app()
        arten = set()
        for welt in welten.WELTEN:
            for lv in welt["level"]:
                art = lv[5] if len(lv) > 5 else None
                if art in KLASSEN:
                    arten.add(art)
                    for _ in range(4):
                        sp = KLASSEN[art](app, lv[0])
                        app.wechsel(sp)
                        for i in range(240):
                            if app.szene is not sp:
                                break
                            app.schritt(1 / 30)
                            if i % 20 < 2:
                                w.zeichne(sp, lv[0])
        self.assertEqual(arten, set(KLASSEN))
        self.assertEqual(sorted(w.fehler), [], "\n" + "\n".join(sorted(w.fehler)[:40]))

    def test_beam_minispiele(self):
        w = Waechter()
        for cls in BEAM:
            app = hilfe.neue_app()
            app.wechsel(spiel.Karte(app))
            for _ in range(4):
                sp = cls(app, lambda b: None)
                app.ueberlagern(sp)
                for i in range(600):
                    if not app.overlay:
                        break
                    if i % 25 == 10:
                        app.ein.tasten.append(pygame.event.Event(pygame.KEYDOWN, key=pygame.K_SPACE, unicode=" "))
                    app.schritt(1 / 30)
                    if i % 15 < 2:
                        w.zeichne(sp, cls.__name__)
                if app.overlay:
                    app.schliessen_overlay()
        self.assertEqual(sorted(w.fehler), [], "\n" + "\n".join(sorted(w.fehler)[:40]))


if __name__ == "__main__":
    unittest.main()
