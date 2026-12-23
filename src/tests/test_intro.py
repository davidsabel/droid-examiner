import unittest

from tests import hilfe
import spiel


class Intro(unittest.TestCase):
    def test_ueberspringen_mit_taste(self):
        app = hilfe.neue_app()
        app.wechsel(spiel.Intro(app))
        for _ in range(15):
            app.schritt(1 / 30)
        app.ein.tasten.append(32)
        app.szene.update(1 / 30)
        self.assertIsInstance(app.szene, spiel.Titel)

    def test_endet_von_selbst(self):
        app = hilfe.neue_app()
        app.wechsel(spiel.Intro(app))
        for _ in range(int((spiel.Intro.DAUER + spiel.Intro.VORLAUF) / spiel.Intro.TEMPO * 30) + 30):
            app.schritt(1 / 30)
            if isinstance(app.szene, spiel.Titel):
                break
        self.assertIsInstance(app.szene, spiel.Titel)
        self.assertTrue(app.sp.d["intro_gesehen"])


    def test_musik_wechselt_nach_intro_mit_pause(self):
        import time as zeit
        app = hilfe.neue_app()
        app.klang.ok = True                              # Musiklogik prüfen, auch ohne echtes Audiogerät
        app.wechsel(spiel.Intro(app))
        self.assertEqual(app.klang.musik_jetzt, "trailer")
        for _ in range(15):
            app.schritt(1 / 30)
        app.ein.tasten.append(32)
        app.szene.update(1 / 30)                         # überspringen → Titel
        self.assertIsInstance(app.szene, spiel.Titel)
        self.assertIsNone(app.klang.musik_jetzt)         # erst Stille …
        self.assertEqual(app.klang.musik_warte[0], "menu")
        app.klang.musik_warte = ("menu", zeit.time() - 0.01)
        app.klang.musik_takt()
        self.assertEqual(app.klang.musik_jetzt, "menu")  # … dann die Menümusik, nicht mehr der Trailer


if __name__ == "__main__":
    unittest.main()
