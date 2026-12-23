"""Durchlauf (ersetzt den alten Rauchtest): jedes Level und jeder Boss – Terminals mit echten Aufgaben richtig lösen, Ziel erreichen."""
import unittest

from tests import hilfe
import spiel
import welten


def richtige_antwort(o):
    a = o.a
    if a["typ"] == "tabelle":
        o.zellen = [list(sp) for sp in a["werte"]]
        o.tabelle_pruefen()
    elif a["typ"] == "schaltung":
        o.plaetze = list(a["soll"])
        o.schaltung_pruefen()
        for _ in range(200):
            if o.ergebnis is None:
                o.update(0.1)
    else:
        o.antwort(a["loesung"])


def durchspielen(app, lid):
    L = spiel.Level(app, lid)
    app.wechsel(L)
    L.gegner = []
    assert L.stationen, lid
    for st in L.stationen:
        L.station_oeffnen(st)
        o = app.overlay[-1]
        richtige_antwort(o)
        assert o.ergebnis is True, (lid, o.a["gen"], o.a["frage"])
        o.schliessen()
    L.px, L.py, L.vy = L.ziel_x + 5, L.boden_y, 0
    hilfe.schritte(app, 3)
    return app.szene, len(L.stationen)


class Durchlauf(unittest.TestCase):
    def test_terminals_zeigen_moeglichst_viele_verschiedene_typen(self):
        app = hilfe.neue_app()
        for lid, klasse in (("L1", spiel.Level), ("M2", spiel.Turm), ("B4", spiel.Level)):
            L = klasse(app, lid)
            typen = []
            for st in L.stationen:
                L.station_oeffnen(st)
                o = app.overlay[-1]
                typen.append(o.a["gen"])
                richtige_antwort(o)
                o.schliessen()
            leicht = [g for g in L.gids if spiel.aufgaben.GEN[g][1] <= 2]
            self.assertGreaterEqual(len(set(typen)), min(len(typen), len(leicht)), (lid, typen))

    def test_alle_level_und_bosse(self):
        app = hilfe.neue_app()
        ids = [lv[0] for w, lv in welten.alle_level()] + ["BOSS_" + w["id"] for w in welten.WELTEN]
        for lid in ids:
            with self.subTest(lid=lid):
                ende, n = durchspielen(app, lid)
                self.assertEqual(n, 6) if lid.startswith("BOSS") else self.assertIn(n, (4, 5, 6))
                self.assertIsInstance(ende, spiel.Ergebnis)
                self.assertTrue(ende.geschafft)


if __name__ == "__main__":
    unittest.main()
