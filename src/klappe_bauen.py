"""Filmklappe der Outtakes: aus einem Bild (FLUX.1 [dev], leere Klappe) Tafel, beweglichen Arm und Scharnier freistellen.
Ergebnis: assets/fig/klappe_{tafel,arm,platte}.png, alle mit demselben Ausschnitt; Drehpunkt siehe Finale.KLAPPE_DREH.
Aufruf: python3 klappe_bauen.py   (Quelle musik_quellen/klappe_roh.png, nicht im Git)"""
import math
import os

from PIL import Image, ImageDraw, ImageFilter

HIER = os.path.dirname(os.path.abspath(__file__))
DREH, WINKEL = (260, 220), math.degrees(math.atan2(120, 655))       # obere Schraube; Öffnung des Arms im Bild
AUSSCHNITT, MASS = (212, 130, 908, 806), 0.8
F = 4                                                               # Masken vierfach groß, dann geglättet


def maske(groesse, malen):
    m = Image.new("L", (groesse[0] * F, groesse[1] * F))
    malen(ImageDraw.Draw(m), lambda *p: [(x * F, y * F) for x, y in p])
    return m.resize(groesse, Image.LANCZOS)


def ablegen(bild, m, name):
    o = bild.convert("RGBA")
    o.putalpha(m)
    o = o.crop(AUSSCHNITT)
    o = o.resize((round(o.width * MASS), round(o.height * MASS)), Image.LANCZOS)
    o.save(os.path.join(HIER, "assets", "fig", f"klappe_{name}.png"), optimize=True)
    print(name, o.size)


def main():
    q = Image.open(os.path.join(HIER, "musik_quellen", "klappe_roh.png")).convert("RGB")

    def tafel(d, p):
        d.rounded_rectangle(p((243, 330), (887, 798)), 17 * F, fill=255)
        d.rounded_rectangle(p((300, 285), (893, 354)), 3 * F, fill=255)
    ablegen(q, maske(q.size, tafel), "tafel")

    def platte(d, p):                                               # Dreieck mit runden Ecken
        ecken = [(260, 224, 30), (259, 323, 30), (362, 322, 30)]
        for x, y, r in ecken:
            d.ellipse(p((x - r, y - r), (x + r, y + r)), fill=255)
        n = math.atan2(322 - 224, 362 - 260) - math.pi / 2
        a, b = 30 * math.cos(n), 30 * math.sin(n)
        d.polygon(p((260 + a, 224 + b), (362 + a, 322 + b), (362, 352), (259, 353), (229, 323), (230, 224)), fill=255)
    ablegen(q, maske(q.size, platte), "platte")

    arm = q.copy()                                                  # unter dem Scharnier schwarz auffüllen
    ImageDraw.Draw(arm).polygon([(215, 185), (386, 160), (446, 219), (225, 270)], fill=(11, 13, 18))
    arm = arm.rotate(-WINKEL, Image.BICUBIC, center=DREH)

    def arm_maske(d, p):
        d.rounded_rectangle(p((227, 185), (889, 253)), 7 * F, fill=255)
    ablegen(arm, maske(q.size, arm_maske), "arm")


if __name__ == "__main__":
    main()
