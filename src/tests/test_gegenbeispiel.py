import random
import unittest

from tests import hilfe
import aufgaben
import spiel


class Gegenbeispiel(unittest.TestCase):
    def test_jedes_richtige_gegenbeispiel_zaehlt(self):
        app = hilfe.neue_app()
        for seed in range(40):
            a = aufgaben.erzeuge("B1_gegenbeispiel", random.Random(seed))
            self.assertIn("< 100", a["frage"])
            for g in (a["gueltig"][0], a["gueltig"][-1]):
                o = spiel.Aufgabe(app, a, lambda *x: None, (0, 0, 0), "T")
                o.antwort(g)
                self.assertTrue(o.ergebnis, (a["frage"], g))
            kein = next(n for n in range(1, 100) if n not in a["gueltig"] and n >= 1)
            o = spiel.Aufgabe(app, a, lambda *x: None, (0, 0, 0), "T")
            o.antwort(kein)
            if kein not in a["gueltig"]:
                self.assertFalse(o.ergebnis, (a["frage"], kein))


if __name__ == "__main__":
    unittest.main()
