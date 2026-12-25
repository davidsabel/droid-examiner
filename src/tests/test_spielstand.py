"""Spielstand als Datei: Hin und zurück verlustfrei, Fremdes und Verändertes wird abgelehnt, nichts geht kaputt."""
import json
import unittest
from unittest import mock

from tests import hilfe
import spiel


class SpielstandDatei(unittest.TestCase):
    def setUp(self):
        self.app = hilfe.neue_app()
        self.sp = self.app.sp
        self.sp.d.update({"bits": 123, "sterne": {"L1": 3}, "name": "Kim", "box": {"L1_auswerten": 2}, "god": True})

    def test_hin_und_zurueck(self):
        vorher = {k: v for k, v in self.sp.d.items() if k != "god"}
        daten = spiel.Speicher.datei_lesen(self.sp.als_datei())
        self.assertNotIn("god", daten)
        self.sp.d = dict(spiel.Speicher.LEER)
        self.sp.uebernehmen(daten)
        self.assertEqual({k: v for k, v in self.sp.d.items() if k != "god"}, vorher)

    def test_god_mode_wird_nicht_mitgenommen(self):
        daten = spiel.Speicher.datei_lesen(self.sp.als_datei())
        self.sp.d["god"] = False
        self.sp.uebernehmen(daten)
        self.assertFalse(self.sp.d["god"])

    def test_abgelehnt(self):
        gut = json.loads(self.sp.als_datei())
        veraendert = dict(gut, daten=dict(gut["daten"], bits=99999))
        falscher_typ = dict(gut, daten=dict(gut["daten"], sterne=[1]))
        falscher_typ["pruefsumme"] = spiel.Speicher._pruefsumme(falscher_typ["daten"])
        for text in ("", "kein json", "[]", json.dumps({"spiel": "anderes"}), json.dumps(veraendert), json.dumps(falscher_typ)):
            with self.assertRaises(ValueError, msg=text[:40]):
                spiel.Speicher.datei_lesen(text)

    def test_alter_stand_bleibt_ohne_nachfrage(self):
        """Laden zeigt erst die Nachfrage; abbrechen lässt den Stand unverändert, übernehmen ersetzt ihn."""
        vorher = dict(self.sp.d)
        anderer = spiel.Speicher()
        anderer.d = dict(spiel.Speicher.LEER, bits=7, name="Mia")
        sz = spiel.SpielstandDatei(self.app)
        self.app.wechsel(sz)
        sz.pruefen(anderer.als_datei())
        self.assertIn("Mia", sz.meldung)
        self.assertEqual(self.sp.d, vorher)
        sz.abbrechen()
        self.assertEqual(self.sp.d, vorher)
        sz.pruefen(anderer.als_datei())
        sz.uebernehmen()
        self.assertEqual((self.sp.d["bits"], self.sp.d["name"]), (7, "Mia"))
        hilfe.schritte(self.app, 5)

    def test_desktop_datei(self):
        sz = spiel.SpielstandDatei(self.app)
        with mock.patch("builtins.open", mock.mock_open()) as m:
            sz.speichern()
        m().write.assert_called_once_with(self.sp.als_datei())
        self.assertIn("Gespeichert", sz.meldung)

    def test_bestehender_speicherweg_unveraendert(self):
        """sichern() schreibt weiterhin genau self.d als JSON (wie bisher)."""
        sp = spiel.Speicher.__new__(spiel.Speicher)
        sp.d = {"bits": 5}
        with mock.patch("builtins.open", mock.mock_open()) as m:
            spiel.Speicher.sichern(sp)
        m().write.assert_called_once_with(json.dumps({"bits": 5}))

    def test_seite_zeichnen(self):
        self.app.wechsel(spiel.Menue(self.app, "optionen"))
        self.assertTrue(any("Spielstand" in k.text for k in self.app.szene.knoepfe))
        self.app.wechsel(spiel.SpielstandDatei(self.app))
        hilfe.schritte(self.app, 3)
        self.app.szene.pruefen("kaputt")
        self.assertIn("keine Spielstand-Datei", self.app.szene.meldung)
        hilfe.schritte(self.app, 3)


if __name__ == "__main__":
    unittest.main()
