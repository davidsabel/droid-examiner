"""Schriftzug „The Droid Examiner“ für Startmenü und Intro: rendert ressourcen/skins/droiden/logo/schriftzug.html mit
headless Chrome und schneidet daraus assets/fig/logo*.png und logo.json (Lage der Teile, Augen des Kopfes).
Aufruf: ../losspiele/.venv/bin/python logo_bauen.py  (mit --saison nur die Köpfe für Weihnachten und Ostern)"""
import json
import os
import subprocess
import sys
import tempfile

from PIL import Image, ImageChops, ImageDraw, ImageFilter

HERE = os.path.dirname(os.path.abspath(__file__))
QUELLE = os.path.join(HERE, "..", "ressourcen", "skins", "droiden", "logo", "schriftzug.html")
ZIEL = os.path.join(HERE, "assets", "fig")
BW, BH, N = 1960, 660, 16
BREITE = 880                                              # Breite des zweizeiligen Schriftzugs im Spiel
TEILE = ["THE", "D", "R", "kopf", "I", "D2", "E", "X", "A", "M", "I2", "N", "E2", "R2"]


def main():
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        png = os.path.join(tmp, "s.png")
        subprocess.run(["google-chrome", "--headless=new", "--mute-audio", "--disable-gpu", "--hide-scrollbars",
                        "--allow-file-access-from-files", "--default-background-color=00000000", f"--user-data-dir={tmp}/p",
                        f"--window-size={BW},{BH * N}", "--virtual-time-budget=4000", f"--screenshot={png}",
                        "file://" + os.path.realpath(QUELLE)], check=True, capture_output=True)
        bild = Image.open(png).convert("RGBA")
    assert bild.size == (BW, BH * N), bild.size
    bl = [bild.crop((0, i * BH, BW, (i + 1) * BH)) for i in range(N)]
    alles = Image.alpha_composite(bl[0], bl[4])
    x0, y0, x1, y1 = alles.getbbox()
    f = BREITE / (x1 - x0)

    def klein(im, g=f):
        return im.resize((max(1, round(im.width * g)), max(1, round(im.height * g))), Image.LANCZOS)

    daten = {"groesse": [BREITE, round((y1 - y0) * f)], "teile": []}
    klein(bl[0].crop((x0, y0, x1, y1))).save(os.path.join(ZIEL, "logo.png"), optimize=True)
    stuecke = []
    for n, name in enumerate(TEILE):
        kasten = bl[n + 1].getbbox()
        st = klein(bl[n + 1].crop(kasten))
        daten["teile"].append({"name": name, "x": round((kasten[0] - x0) * f), "y": round((kasten[1] - y0) * f),
                               "w": st.width, "h": st.height})
        stuecke.append(st)
    streifen = Image.new("RGBA", (sum(s.width for s in stuecke), max(s.height for s in stuecke)))
    x = 0
    for d, st in zip(daten["teile"], stuecke):
        streifen.paste(st, (x, 0))
        d["sx"] = x
        x += st.width
    streifen.save(os.path.join(ZIEL, "logo_teile.png"), optimize=True)
    kopf = stuecke[TEILE.index("kopf")]                   # Augen: leuchtendes Türkis im dunklen Visier
    w, h = kopf.size
    px = kopf.load()
    auge = [(a, b) for a in range(int(w * .3), int(w * .88)) for b in range(int(h * .5), int(h * .85))
            if px[a, b][1] > 130 and px[a, b][2] > 130 and px[a, b][0] < 120]
    xs, ys = [a for a, _ in auge], [b for _, b in auge]
    daten["augen"] = [min(xs) - 3, min(ys) - 3, max(xs) - min(xs) + 7, max(ys) - min(ys) + 7]
    z = bl[15].crop(bl[15].getbbox())
    klein(z, 900 / z.width).save(os.path.join(ZIEL, "logo_zeile.png"), optimize=True)
    with open(os.path.join(ZIEL, "logo.json"), "w") as fh:
        json.dump(daten, fh)
    saison()
    print(daten["groesse"], "Augen", daten["augen"], "Kopf", kopf.size)


# Saisonköpfe: erstes Bild des Bogens; Unterkante des Kopfes (darunter Hals und Schal) von links nach rechts
FIGUREN = os.path.join(HERE, "..", "ressourcen", "skins", "droiden", "figuren")
UNTERKANTE = {"weihnacht": [(0, 125), (100, 125), (143, 193), (153, 202), (170, 204), (187, 211), (213, 218), (243, 220), (270, 217), (293, 208), (320, 185), (384, 150)],
              "ostern": [(0, 190), (135, 190), (150, 202), (168, 205), (181, 215), (200, 221), (220, 225), (240, 226), (262, 226), (285, 228), (384, 228)]}


def visier(im):
    """Kasten der größten dunklen Fläche mit fast rechteckigem Umriss."""
    px, best = im.load(), []
    offen = {(x, y) for x in range(im.width) for y in range(im.height) if px[x, y][3] > 200 and max(px[x, y][:3]) < 45}
    while offen:
        stapel = [offen.pop()]
        teil = list(stapel)
        while stapel:
            x, y = stapel.pop()
            for q in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
                if q in offen:
                    offen.remove(q)
                    stapel.append(q)
                    teil.append(q)
        xs, ys = [x for x, _ in teil], [y for _, y in teil]
        if len(teil) > len(best) and len(teil) > 0.55 * (max(xs) - min(xs) + 1) * (max(ys) - min(ys) + 1):
            best = teil
    xs, ys = [x for x, _ in best], [y for _, y in best]
    return min(xs), min(ys), max(xs) + 1, max(ys) + 1


def saison():
    """assets/fig/logo_kopf_<thema>.png: gleiche Mitte wie der normale Kopf, nur mit breiterem Rand; Augen kommen in logo.json."""
    with open(os.path.join(ZIEL, "logo.json")) as fh:
        daten = json.load(fh)
    t = next(x for x in daten["teile"] if x["name"] == "kopf")
    kopf = Image.open(os.path.join(ZIEL, "logo_teile.png")).convert("RGBA").crop((t["sx"], 0, t["sx"] + t["w"], t["h"]))
    v, rand = visier(kopf), 135
    daten["saison"] = {}
    for thema, kante in UNTERKANTE.items():
        im = Image.open(os.path.join(FIGUREN, f"droide_{thema}_4x2.png")).convert("RGBA").crop((0, 0, 384, 300))
        maske = Image.new("L", im.size)
        ImageDraw.Draw(maske).polygon([(0, 0), *kante, (384, 0)], fill=255)
        maske.paste(0, (330, 0, 384, 300))                # dort beginnt schon das Nachbarbild
        im.putalpha(ImageChops.multiply(im.getchannel("A"), maske))
        u = visier(im)
        f = (v[2] - v[0]) / (u[2] - u[0])
        gross = im.resize((round(im.width * f), round(im.height * f)), Image.LANCZOS)
        fig = Image.new("RGBA", (kopf.width + 2 * rand, kopf.height + 2 * rand))
        dx, dy = rand + round((v[0] + v[2]) / 2 - (u[0] + u[2]) / 2 * f), rand + round((v[1] + v[3]) / 2 - (u[1] + u[3]) / 2 * f)
        fig.paste(gross, (dx, dy))
        dick = fig.getchannel("A").filter(ImageFilter.MaxFilter(7)).filter(ImageFilter.GaussianBlur(0.8))
        schatten = Image.new("RGBA", fig.size, (17, 35, 68, 0))
        schatten.putalpha(ImageChops.lighter(dick, ImageChops.offset(dick, -3, 6)))
        fig = Image.alpha_composite(schatten, fig)
        fig.save(os.path.join(ZIEL, f"logo_kopf_{thema}.png"), optimize=True)
        px, (a, b, c, d) = fig.load(), [round(q * f) + (dy if i % 2 else dx) for i, q in enumerate(u)]
        auge = [(x, y) for x in range(a, c) for y in range(b, d) if px[x, y][1] > 130 and px[x, y][2] > 130 and px[x, y][0] < 120]
        xs, ys = [x for x, _ in auge], [y for _, y in auge]
        daten["saison"][thema] = [min(xs) - 3, min(ys) - 3, max(xs) - min(xs) + 7, max(ys) - min(ys) + 7]
    with open(os.path.join(ZIEL, "logo.json"), "w") as fh:
        json.dump(daten, fh)


if __name__ == "__main__":
    saison() if "--saison" in sys.argv else main()
