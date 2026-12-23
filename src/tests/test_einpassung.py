"""Alle Aufgabentexte passen ins Terminal: Frage über den Antworten, Beschriftungen in den Knöpfen (schmal und normal)."""
import random
import unittest

import pygame

from tests import hilfe
import aufgaben
import spiel


class Einpassung(unittest.TestCase):
    def pruefe(self, breite_fenster):
        app = hilfe.neue_app()
        alt = spiel.W
        spiel.W = breite_fenster
        fehler = []
        try:
            r = random.Random(breite_fenster)
            for gid in aufgaben.GEN:
                for _ in range(40):
                    a = aufgaben.erzeuge(gid, r)
                    o = spiel.Aufgabe(app, a, lambda *x: None, (47, 111, 220), "T", ["m"])
                    p = o.panel
                    breite = p.width - 360
                    if a["typ"] != "tabelle":
                        px = o.frage_px(breite)
                        zeilen = spiel.umbrechen(a["frage"].replace(" ?", " ?"), px, breite)
                        hoehe = len(zeilen) * int(px * 1.35)
                        if hoehe > o.frage_platz():
                            fehler.append(f"{gid}: Frage zu hoch ({hoehe} > {o.frage_platz()}): {a['frage'][:60]}")
                        for z in zeilen:
                            f = spiel.font(int(px * 0.92), "mono") if z.startswith("|  ") else spiel.font(px)
                            if f.size(z[1:] if z.startswith("|  ") else z)[0] > breite + 4:
                                fehler.append(f"{gid}: Fragezeile zu breit: {z[:60]}")
                    if a["typ"] != "tabelle":               # Ergebnisansicht: Frage + Lösung + Erklärung über „Weiter“
                        o.antwort(a["loesung"])
                        b2 = p.width - 80
                        y = p.top + 70 + len(spiel.zeilen_fuer(a["frage"], o.frage_px(b2), b2)) * int(o.frage_px(b2) * 1.35)
                        y += 20 + 62 + len(spiel.zeilen_fuer("Lösung: " + o.loesung_text(), 30, p.width - 300)) * int(30 * 1.35)
                        y += 10 + len(spiel.zeilen_fuer(a.get("erklaerung", ""), 26, p.width - 300)) * int(26 * 1.35)
                        if y > o.knoepfe[0].rect.top:
                            fehler.append(f"{gid}: Ergebnisansicht zu lang ({y} > {o.knoepfe[0].rect.top}): {a['frage'][:50]}")
                        o = spiel.Aufgabe(app, a, lambda *x: None, (47, 111, 220), "T", ["m"])
                    for k in o.knoepfe:
                        px, zeilen = k.layout()
                        breit = max((spiel.font(px, "fett").size(z)[0] for z in zeilen), default=0)
                        if breit > k.rect.width - 16 or len(zeilen) * px * 1.25 > k.rect.height - 10:
                            fehler.append(f"{gid}: Knopf passt nicht: {k.text[:50]}")
                        elif px < 16 and k.text not in ("⌫", "−"):
                            fehler.append(f"{gid}: Knopfschrift zu klein ({px}px): {k.text[:50]}")
        finally:
            spiel.W = alt
        return sorted(set(fehler))

    def test_schmal(self):
        f = self.pruefe(1100)
        self.assertEqual(f, [], "\n" + "\n".join(f[:30]))

    def test_normal(self):
        f = self.pruefe(1280)
        self.assertEqual(f, [], "\n" + "\n".join(f[:30]))


if __name__ == "__main__":
    unittest.main()
