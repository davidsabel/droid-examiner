"""Gemeinsame Test-Hilfen: Pfad, kopflose pygame-Umgebung, App ohne Speichern."""
import os
import sys

os.environ.setdefault("SDL_VIDEODRIVER", "dummy")
os.environ.setdefault("SDL_AUDIODRIVER", "dummy")
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import pygame  # noqa: E402


def neue_app(saat=0):
    import random
    import spiel
    spiel.SAAT = saat * 1000                # feste Zufallsfolge: Tests laufen jedes Mal gleich
    random.seed(saat)
    pygame.init()
    scr = pygame.display.set_mode((1280, 720))
    app = spiel.App(scr)
    app.sp.sichern = lambda: None          # Tests schreiben nie fortschritt.json
    app.sp.d["god"] = False
    app.sp.d["grundkurs_angeboten"] = True
    return app


def schritte(app, n, dt=1 / 60):
    for _ in range(n):
        app.schritt(dt)
