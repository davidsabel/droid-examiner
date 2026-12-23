#!/usr/bin/env python3
"""Drehsets für die Outtakes: verkleinert die gemalten Bilder (Flux, ressourcen/skins/droiden/sets/) nach assets/hg/set_*.jpg
stellt die Kamera frei und hängt sie an einen Kran, zeichnet die Tonangel (assets/fig/set_*.png). Aufruf: python3 sets_bauen.py"""
import math
import os
import random
from collections import deque
from PIL import Image, ImageDraw, ImageFilter

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "..", "ressourcen", "skins", "droiden", "sets")


def freistellen(im, grenze=140):
    """Vom Rand aus zusammenhängendes Weiß wird durchsichtig."""
    im = im.convert("RGBA")
    px, (w, h) = im.load(), im.size
    offen = deque([(x, y) for x in range(w) for y in (0, h - 1)] + [(x, y) for y in range(h) for x in (0, w - 1)])
    weg = set()
    while offen:
        x, y = offen.popleft()
        if (x, y) in weg or not (0 <= x < w and 0 <= y < h) or min(px[x, y][:3]) < grenze:
            continue
        weg.add((x, y))
        offen.extend(((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)))
    maske = Image.new("L", im.size, 255)
    m = maske.load()
    for x, y in weg:
        m[x, y] = 0
    im.putalpha(maske.filter(ImageFilter.MinFilter(3)).filter(ImageFilter.GaussianBlur(0.8)))
    return im.crop(im.getchannel("A").point(lambda v: 255 * (v > 20)).getbbox())


DUNKEL, GRAU, HELL = (20, 24, 34, 255), (92, 102, 120, 255), (150, 160, 176, 255)


def kamera_am_kran():
    """Kamera rechts, der Kranarm kommt von links unten herein."""
    f = 3
    cam = freistellen(Image.open(os.path.join(SRC, "kamera.png")))
    cam = cam.resize((200 * f, round(cam.height * 200 * f / cam.width)), Image.LANCZOS)
    b = Image.new("RGBA", (330 * f, cam.height + 60 * f))
    d, mitte, unten = ImageDraw.Draw(b), b.width - round(cam.width * 0.5), cam.height
    fuss = (mitte, unten + 22 * f)
    for dicke, farbe in ((26, DUNKEL), (18, GRAU)):
        d.line([(0, fuss[1] + 14 * f), fuss], fill=farbe, width=dicke * f)
        d.line([fuss, (mitte, unten - 6 * f)], fill=farbe, width=dicke * f)
    d.line([(0, fuss[1] + 10 * f), (fuss[0], fuss[1] - 4 * f)], fill=HELL, width=3 * f)
    d.ellipse([fuss[0] - 17 * f, fuss[1] - 17 * f, fuss[0] + 17 * f, fuss[1] + 17 * f], fill=DUNKEL)
    d.ellipse([fuss[0] - 10 * f, fuss[1] - 10 * f, fuss[0] + 10 * f, fuss[1] + 10 * f], fill=HELL)
    b.alpha_composite(cam, (b.width - cam.width, 0))
    return b.resize((b.width // f, b.height // f), Image.LANCZOS)


def tonangel():
    """Stange von links, vorn das Mikrofon im Fellwindschutz."""
    f, rnd = 3, random.Random(4)
    b = Image.new("RGBA", (330 * f, 120 * f))
    d, (x, y) = ImageDraw.Draw(b), (262 * f, 70 * f)
    for dicke, farbe in ((13, DUNKEL), (7, GRAU)):
        d.line([(0, 18 * f), (x - 20 * f, y - 22 * f)], fill=farbe, width=dicke * f)
        d.line([(x - 20 * f, y - 22 * f), (x - 14 * f, y)], fill=farbe, width=dicke * f)
    for rand, farbe in ((1, DUNKEL), (0, (128, 134, 146, 255)), (0, HELL)):
        for k in range(900):
            w, r = rnd.random() * 2 * math.pi, math.sqrt(rnd.random())
            px, py = x + math.cos(w) * 46 * f * r, y + math.sin(w) * 19 * f * r
            lang = (12 if rand else 8) * f if farbe != HELL else 6 * f
            if farbe == HELL and (py > y - 4 * f or k % 3):
                continue
            q = w + rnd.uniform(-0.5, 0.5)
            d.line([(px, py), (px + math.cos(q) * lang, py + math.sin(q) * lang + 2 * f)], fill=farbe, width=(5 if rand else 2) * f)
    return b.resize((b.width // f, b.height // f), Image.LANCZOS)


if __name__ == "__main__":
    for n in ("buero", "atelier", "hoersaal", "buehne", "wald"):
        Image.open(os.path.join(SRC, n + ".png")).convert("RGB").save(os.path.join(HERE, "assets", "hg", f"set_{n}.jpg"), quality=84, optimize=True)
    kamera_am_kran().save(os.path.join(HERE, "assets", "fig", "set_kamera.png"), optimize=True)
    tonangel().save(os.path.join(HERE, "assets", "fig", "set_mikro.png"), optimize=True)
