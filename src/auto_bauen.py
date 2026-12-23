"""Rallye-Auto aus einem FLUX-Bild (Seitenansicht): Karosserie ohne Räder und eine Felge, die sich im Spiel dreht.
Ergebnis: assets/fig/auto_karosserie.png, auto_rad.png (Reifen, steht), auto_felge.png (dreht sich); halbe Bildgröße.
Aufruf: ../losspiele/.venv/bin/python auto_bauen.py"""
import os

import numpy as np
from PIL import Image, ImageDraw, ImageFilter

from arm_bauen import freistellen

HIER = os.path.dirname(os.path.abspath(__file__))
AUSSCHNITT = (90, 196, 994, 720)                 # im Quellbild; Radmitten im Spiel: spiel.AUTO_RAEDER
HINTEN, RADIUS, FELGE = (290, 610), 99, 60


def farben(q):
    """Creme → Weiß, Türkis → LEMMAs Blau."""
    r, g, b = q[..., 0], q[..., 1], q[..., 2]
    hell = (0.3 * r + 0.55 * g + 0.15 * b)[..., None]
    warm = np.clip((r - b) / 14, 0, 1)[..., None]
    q1 = q * (1 - 0.85 * warm) + (hell * np.array([0.985, 1.0, 1.03]) + 3) * 0.85 * warm
    kalt = np.clip((np.minimum(g, b) - r - 18) / 40, 0, 1)[..., None]
    blau = np.dstack([r * 0.75, g * 1.0, np.maximum(g, b) * 1.42])
    return (q1 * (1 - kalt) + blau * kalt).clip(0, 255)


def speichern(bild, name):
    bild = bild.resize((bild.width // 2, bild.height // 2), Image.LANCZOS)
    bild.save(os.path.join(HIER, "assets", "fig", name + ".png"), optimize=True)
    print(name, bild.size)


def main():
    q = np.asarray(Image.open(os.path.join(HIER, "musik_quellen", "auto_roh.png")).convert("RGB")).astype(float)
    ohne = q.copy()
    ohne[668:] = q[:60].reshape(-1, 3).mean(0)                   # Schatten und untere Radhälften weg (Räder kommen extra)
    k = freistellen(ohne)
    rgb = farben(np.asarray(k).astype(float)[..., :3])
    k = Image.fromarray(np.dstack([rgb, np.asarray(k)[..., 3]]).astype(np.uint8), "RGBA")
    speichern(k.crop(AUSSCHNITT), "auto_karosserie")

    f, n = 4, 2 * RADIUS + 8                                     # Reifen: vierfach groß gezeichnet
    rad = Image.new("RGBA", (n * f, n * f))
    d, m = ImageDraw.Draw(rad), n * f / 2
    for radius, farbe in ((RADIUS + 2, (22, 26, 44)), (RADIUS - 2, (44, 46, 66)), (RADIUS - 13, (58, 60, 84)), (RADIUS - 17, (40, 42, 60)),
                          (FELGE + 3, (24, 26, 42))):
        d.ellipse((m - radius * f, m - radius * f, m + radius * f, m + radius * f), fill=farbe)
    rad = rad.resize((n, n), Image.LANCZOS)
    speichern(rad, "auto_rad")

    x, y = HINTEN
    a = FELGE + 4
    felge = Image.fromarray(farben(q).astype(np.uint8)).crop((x - a, y - a, x + a, y + a)).convert("RGBA")
    maske = Image.new("L", (2 * a * f, 2 * a * f))
    ImageDraw.Draw(maske).ellipse((4 * f, 4 * f, (2 * a - 4) * f, (2 * a - 4) * f), fill=255)
    felge.putalpha(maske.resize((2 * a, 2 * a), Image.LANCZOS))
    speichern(felge, "auto_felge")


if __name__ == "__main__":
    main()
