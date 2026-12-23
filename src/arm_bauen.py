"""LEMMAs Arm für die Ego-Sicht im Tunnel: rechten Arm aus einem FLUX-Bild vor grünem Grund freistellen.
Ergebnis: assets/fig/ego_arm.png (rechter Arm; der linke wird im Spiel gespiegelt). Aufruf: ../losspiele/.venv/bin/python arm_bauen.py"""
import os

import numpy as np
from PIL import Image, ImageFilter

HIER = os.path.dirname(os.path.abspath(__file__))


def freistellen(q):
    """Figur vor einfarbigem Grund (Farbe aus den obersten 60 Zeilen) → RGBA mit glatter Kante und dunkler Kontur."""
    grund = np.median(q[:60].reshape(-1, 3), axis=0)
    # Wie grün ist der Punkt? (Grund: G deutlich über R; Arm: weiß, blau oder türkis mit viel weniger Helligkeit)
    nah = np.abs(q - grund).max(axis=2)
    a = np.clip((nah - 16) / 34, 0, 1)
    m = Image.fromarray((a * 255).astype(np.uint8))
    fest = np.asarray(m) > 128                                     # nur das größte zusammenhängende Stück, Löcher füllen
    h, w = fest.shape

    def fuellen(frei, start):
        besucht, stapel = np.zeros_like(frei), [p for p in start if frei[p]]
        while stapel:
            y, x = stapel.pop()
            if besucht[y, x]:
                continue
            besucht[y, x] = True
            for ny, nx in ((y - 1, x), (y + 1, x), (y, x - 1), (y, x + 1)):
                if 0 <= ny < h and 0 <= nx < w and frei[ny, nx] and not besucht[ny, nx]:
                    stapel.append((ny, nx))
        return besucht
    aussen = fuellen(~fest, [(0, x) for x in range(w)] + [(y, 0) for y in range(h)] + [(y, w - 1) for y in range(h)])
    innen = Image.fromarray((~aussen * 255).astype(np.uint8)).filter(ImageFilter.MedianFilter(9))
    innen = innen.filter(ImageFilter.GaussianBlur(2)).point(lambda v: 255 if v > 150 else 0)       # glatte Kante, 1 px kleiner
    # Farben am Rand stammen aus dem Inneren (kein grüner Saum): gewichtetes Verschmieren von innen nach außen
    kern = np.asarray(innen.filter(ImageFilter.MinFilter(9))).astype(float) / 255

    def weich(k):
        g = np.exp(-np.arange(-9, 10) ** 2 / 18.0)
        for achse in (0, 1):
            k = np.apply_along_axis(np.convolve, achse, k, g / g.sum(), "same")
        return k
    gew = weich(kern) + 1e-6
    von_innen = np.dstack([weich(q[..., c] * kern) / gew for c in range(3)])
    q = np.where(kern[..., None] > 0.5, q, von_innen)
    al = np.asarray(innen.filter(ImageFilter.GaussianBlur(0.8))).astype(float) / 255
    kontur = np.asarray(innen.filter(ImageFilter.MaxFilter(5)).filter(ImageFilter.GaussianBlur(0.8))).astype(float) / 255
    q = q * al[..., None] + np.array([22, 34, 62]) * (1 - al[..., None])          # dunkle Kontur wie bei den anderen Figuren
    return Image.fromarray(np.dstack([q, kontur * 255]).clip(0, 255).astype(np.uint8), "RGBA")


def main():
    bild = freistellen(np.asarray(Image.open(os.path.join(HIER, "musik_quellen", "arm_roh.png")).convert("RGB")).astype(float)[370:, 680:])
    bild = bild.crop(bild.getbbox())
    bild.save(os.path.join(HIER, "assets", "fig", "ego_arm.png"), optimize=True)
    print(bild.size)
    g = Image.new("RGBA", (bild.width * 2 + 60, bild.height + 20), (50, 110, 70, 255))
    g.alpha_composite(bild, (10, 10))
    g.paste((35, 38, 60, 255), (bild.width + 30, 0, g.width, g.height))
    g.alpha_composite(bild, (bild.width + 40, 10))
    g.save(os.path.join(HIER, "hoerprobe", "arm.png"))


if __name__ == "__main__":
    main()
