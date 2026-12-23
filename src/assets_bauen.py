#!/usr/bin/env python3
"""Bereitet die Assets für Droiden-Run vor (nur am Rechner, braucht Pillow):
Figuren aus ressourcen/skins/droiden/figuren (4×2-Sprite-Sheets oder Einzelbilder) werden zugeschnitten,
auf FIG_H Pixel Höhe verkleinert und als Streifen (alle Bilder nebeneinander) nach assets/fig/ geschrieben,
dazu assets/fig/figuren.json mit [Breite, Höhe, Anzahl] je Figur. Musik und Schriften werden kopiert."""
import json
import os
import shutil

from PIL import Image

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "..", "ressourcen", "skins", "droiden", "figuren")
FIG_H = 200
FIGUREN = {                      # Name im Spiel: Datei
    "bug": "gegner_laufen_4x2.png", **{f"{n}_laufen": f"studi_{n}_laufen_4x2.png" for n in ("ben", "mia", "sam", "alex", "lea", "kim")}, "ben_jubeln": "studi_ben_jubeln_4x2.png", **{f"turi_{k}": f"../../theoinf/figuren/turi_{k}_4x2.png" for k in ("laufen", "winken")}, "biber_laufen": "../../theoinf/figuren/biber_rennen_4x2.png", "biber_jubeln": "../../theoinf/figuren/biber_cheerleader_4x2.png", "kim_lachen": "studi_kim_lachen_4x2.png", **{f"{k}_{f}": f"studi_{k}_{f}_4x2.png" for k in ("ben_jubeln", "kim_lachen") for f in ("weihnacht", "ostern")}, **{f"{n}_{f}": f"studi_{n}_{f}_4x2.png" for n in ("ben", "mia", "sam", "alex", "lea", "kim") for f in ("weihnacht", "ostern")}, "laufen": "laufen_4x2.png", "jubeln": "jubeln_4x2.png", "stolpern": "stolpern_4x2.png",
    "kopfrauchen": "kopfrauchen_4x2.png", "winken": "winken_4x2.png", "fliegen": "fliegen_4x2.png",
    "denken": "denken.png", "traurig": "traurig.png", "gluehbirne": "gluehbirne_4x2.png",
    "tafel": "tafel_4x2.png", "rechnen": "rechnen_4x2.png", "lupe": "lupe_4x2.png",
    "streber": "studi_sam_streber_4x2.png",
    **{k: k + "_4x2.png" for k in ("droide_cowboy", "droide_astronaut", "droide_detektiv", "droide_punk",
                                   "droide_zauberer", "droide_surfer", "droide_disco70", "droide_rasta", "droide_blues", "droide_dirigent_frack", "droide_weihnacht", "droide_weihnacht_jubeln", "droide_ostern", "droide_ostern_jubeln")}, "kim": "studi_kim_winken_4x2.png", "idee": "studi_ben_idee.png",
    **{k: k + "_4x2.png" for k in ("moonwalk", "droide_tango", "breakdance", "tanzen", "headbangen", "tanzpaar_glitzer",
                                   "studi_kim_breakdance", "studi_ben_breakdance")},
}
# Stehen und winken (prompts/WINKEN.md): nur Figuren, deren Bogen schon vorliegt
FIGUREN.update({f"{n}_gruss": f"studi_{n}_gruss_4x2.png" for n in ("kim", "mia", "sam", "ben", "lea", "alex", "elif", "robin", "kofi", "mei")
                if os.path.exists(os.path.join(SRC, f"studi_{n}_gruss_4x2.png"))})
# dasselbe im Saison-Outfit (prompts/WINKEN_SAISON.md)
FIGUREN.update({f"{n}_{f}_gruss": f"studi_{n}_{f}_gruss_4x2.png" for n in ("kim", "mia", "sam", "ben", "lea", "alex", "elif", "robin", "kofi", "mei")
                for f in ("weihnacht", "ostern")})
# Verbeugung (prompts/VERBEUGEN.md)
FIGUREN.update({f"{n}_verbeugen": f"studi_{n}_verbeugen_4x2.png" for n in ("kim", "mia", "sam", "ben", "lea", "alex", "elif", "robin", "kofi", "mei")
                if os.path.exists(os.path.join(SRC, f"studi_{n}_verbeugen_4x2.png"))})
FIGUREN.update({f"{n}_{k}": f"studi_{n}_{k}_4x2.png" for n in ("elif", "robin", "kofi", "mei") for k in ("laufen", "jubeln", "weihnacht", "ostern")})
# Lachen und Jubeln (prompts/LACHEN.md, JUBELN.md)
FIGUREN.update({f"{n}_lachen{f}": f"studi_{n}_lachen{f}_4x2.png" for n in ("mia", "sam", "ben", "lea", "alex", "elif", "robin", "kofi", "mei")
                for f in ("", "_weihnacht", "_ostern")})
FIGUREN.update({f"{n}_jubeln": f"studi_{n}_jubeln_4x2.png" for n in ("mia", "sam", "lea", "alex", "kim")
                if n != "kim" or os.path.exists(os.path.join(SRC, "studi_kim_jubeln_4x2.png"))})   # Kim fehlt noch, siehe JUBELN.md
FIGUREN["kofi_weihnacht"] = "studi_kofi_weihnacht.png"          # so geliefert (ohne _4x2 im Namen)
BEG = os.path.join(HERE, "..", "ressourcen", "skins", "droiden", "begleiter")
BEGLEITER = {"hund": "hund_1.png", "vogel": "vogel_1.png", "vogel_flug": "vogel_flug_1.png", "drohne": "drohne_1.png",
             "katze": "katze_1.png", "katze_spielt": "katze_spielt_1.png", "teleporter": "teleporter_0.png",
             "rennauto": "auto_1.png", "trampolin": "trampolin_0.png", "pokal": "pokal_1.png",
             "rentier": "rentier_1.png", "schneemann": "schneemann_1.png", "osterhase": "osterhase_1.png",
             **{f"osterei_{i}": f"osterei_{i}.png" for i in range(1, 5)}}
HG = os.path.join(HERE, "..", "ressourcen", "skins", "droiden", "hintergruende")
MUSIK = {"menu": "menu", "logik": "abenteuer", "mengen": "arcade", "relationen": "minimal",
         "beweise": "zauber", "algebra": "racing", "graphen": "ufo", "disco": "show", "quiz": "quiz"}


def bilder(datei):
    im = Image.open(os.path.join(SRC, datei)).convert("RGBA")
    if "_4x2" not in datei:
        return [im]
    w, h = im.width // 4, im.height // 2
    return [im.crop((c * w, r * h, (c + 1) * w, (r + 1) * h)) for r in range(2) for c in range(4)]


def saubere_bilder(datei, rand=60):
    """Wie bilder(), aber je Zelle nur die Figur selbst: Krümel weg, und was über die Zellgrenze ragt (Fäuste), bleibt dran."""
    from PIL import ImageFilter
    im = Image.open(os.path.join(SRC, datei)).convert("RGBA")
    k = im.resize((im.width // 4, im.height // 4)).getchannel("A").point(lambda v: 255 if v > 40 else 0)
    px, offen, aus = k.load(), set(), {}
    for y in range(k.height):
        for x in range(k.width):
            if px[x, y]:
                offen.add((x, y))
    while offen:
        stapel, teil = [offen.pop()], []
        while stapel:
            x, y = stapel.pop()
            teil.append((x, y))
            for q in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
                if q in offen:
                    offen.remove(q)
                    stapel.append(q)
        mx, my = sum(q[0] for q in teil) / len(teil), sum(q[1] for q in teil) / len(teil)
        zelle = (int(my * 2 // k.height), int(mx * 4 // k.width))
        if len(teil) > len(aus.get(zelle, ())):
            aus[zelle] = teil
    b, h, fr = im.width // 4, im.height // 2, []
    for z in range(2):
        for sp in range(4):
            m = Image.new("L", k.size)
            for q in aus[z, sp]:
                m.putpixel(q, 255)
            m = m.filter(ImageFilter.MaxFilter(3)).resize(im.size, Image.NEAREST)
            fr.append(Image.composite(im, Image.new("RGBA", im.size), m).crop((sp * b - rand, z * h - rand, (sp + 1) * b + rand, (z + 1) * h + rand)))
    return fr


def einzelbilder(datei):
    return saubere_bilder(datei) if any(f"_{n}_" in datei for n in ("elif", "robin", "kofi", "mei")) else bilder(datei)


# Reihenfolge der Winkbilder: ohne die, in denen die andere Hand winkt
GRUSS_FOLGE = {"elif": (7, 6, 1, 2, 3, 2, 1, 6), "robin": (0, 5, 4, 3, 1, 3, 5, 6), "sam": (0, 1, 2, 3, 2, 3, 1, 0), "lea": (0, 1, 2, 3, 4, 3, 1, 0), "alex": (0, 1, 2, 3, 4, 5, 6, 1), "mei": (0, 1, 2, 3, 2, 5, 6, 7),
               "kim_weihnacht": (0, 1, 2, 4, 2, 4, 6, 7), "mia_weihnacht": (0, 1, 3, 1, 5, 1, 6, 7),
               "mia_ostern": (0, 1, 2, 4, 2, 4, 6, 7), "mei_ostern": (0, 1, 2, 4, 2, 4, 1, 7)}


def gruss_bilder(name, datei):
    """Winken und Lachen: jede Figur an ihren Füßen ausrichten (Mitte und Grundlinie), dann stehen sie im Spiel ganz ruhig."""
    fest = []
    for f in figuren_finden(datei) if "_lachen" in name or name.count("_") == 2 else einzelbilder(datei):
        a = f.getchannel("A").point(lambda v: 255 if v > 60 else 0)
        l, o, r, u = a.getbbox()
        fl, _, fr, _ = a.crop((0, u - (u - o) // 12, f.width, u)).getbbox()
        fest.append((f, (fl + fr) // 2, u))
    b, h = max(f.width for f, _, _ in fest), max(f.height for f, _, _ in fest)
    aus = []
    for f, mitte, unten in fest:
        z = Image.new("RGBA", (b * 2, h * 2))
        z.paste(f, (b - mitte, h * 2 - 10 - unten))
        aus.append(z)
    return [aus[i] for i in GRUSS_FOLGE.get(name.removesuffix("_gruss"), range(8))]


def sprung_bilder(datei):
    """Jubelbogen: Sprunghöhe bleibt, aber beide Zeilen bekommen dieselbe Bodenlinie (tiefste Füße der Zeile)."""
    fr = saubere_bilder(datei)
    tief = [f.getchannel("A").point(lambda v: 255 if v > 220 else 0).getbbox()[3] for f in fr]
    boden = max(tief)
    aus = []
    for i, f in enumerate(fr):
        z = Image.new("RGBA", f.size)
        z.paste(f, (0, boden - max(tief[i // 4 * 4:i // 4 * 4 + 4])))
        aus.append(z.crop((0, 0, z.width, boden)))           # blasse Flecken unter den Schuhen weg
    return aus


def figuren_finden(datei):
    """Die acht Figuren eines Bogens einzeln ausschneiden, egal ob 4×2 oder alle nebeneinander; Reihenfolge wie gelesen."""
    im = Image.open(os.path.join(SRC, datei)).convert("RGBA")
    k = im.resize((im.width // 4, im.height // 4)).getchannel("A").point(lambda v: 255 if v > 40 else 0)
    px, teile = k.load(), []
    offen = {(x, y) for y in range(k.height) for x in range(k.width) if px[x, y]}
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
        teile.append(teil)
    teile = sorted(teile, key=len)[-8:]
    assert len(teile) == 8 and len(teile[0]) > len(teile[-1]) / 2, f"{datei}: keine acht getrennten Figuren"
    unten = [max(y for _, y in t) for t in teile]
    grenze = (min(unten) + max(unten)) / 2 if max(unten) - min(unten) > k.height / 4 else -1       # zwei Reihen oder eine
    teile.sort(key=lambda t: (max(y for _, y in t) > grenze, min(x for x, _ in t)))
    fr = []
    for t in teile:
        m = Image.new("L", k.size)
        for q in t:
            m.putpixel(q, 255)
        from PIL import ImageFilter
        m = m.filter(ImageFilter.MaxFilter(3)).resize(im.size, Image.NEAREST)
        f = Image.composite(im, Image.new("RGBA", im.size), m)
        fr.append(f.crop(f.getchannel("A").point(lambda v: 255 if v > 20 else 0).getbbox()))
    return fr


def verbeugen_bauen(name, datei):
    """Verbeugung: an den Füßen ausgerichtet und im Stehen genau so groß wie im Winkstreifen (erst dort bauen)."""
    fr = figuren_finden(datei)
    gruss = Image.open(os.path.join(HERE, "assets", "fig", name.replace("_verbeugen", "_gruss") + ".png")).convert("RGBA")
    g = gruss.crop((0, 0, gruss.width // 8, FIG_H)).getchannel("A").point(lambda v: 255 if v > 60 else 0).getbbox()
    s = (g[3] - g[1]) / fr[0].height
    fest = []
    for f in fr:
        f = f.resize((max(1, round(f.width * s)), max(1, round(f.height * s))), Image.LANCZOS)
        a = f.getchannel("A").point(lambda v: 255 if v > 60 else 0)
        fl, _, r, _ = a.crop((0, f.height - f.height // 12, f.width, f.height)).getbbox()
        fest.append((f, (fl + r) // 2))
    halb = max(max(m, f.width - m) for f, m in fest) + 1
    streifen = Image.new("RGBA", (2 * halb * 8, FIG_H))
    for i, (f, m) in enumerate(fest):
        streifen.paste(f, (i * 2 * halb + halb - m, g[3] - f.height))
    streifen.save(os.path.join(HERE, "assets", "fig", name + ".png"), optimize=True)
    return [2 * halb, FIG_H, 8]


def streifen_bauen(name, datei):
    """Bogen → Streifen assets/fig/<name>.png; liefert [Breite, Höhe, Anzahl]."""
    if name.endswith("_verbeugen"):
        return verbeugen_bauen(name, datei)
    if name.endswith("_gruss") or "_lachen" in name and not name.startswith("kim"):
        fr = gruss_bilder(name, datei)
    elif name.endswith("_jubeln") and name[:-7] in ("mia", "sam", "lea", "alex", "kim", "elif", "robin", "kofi", "mei"):
        fr = sprung_bilder(datei)
    else:
        fr = einzelbilder(datei)
    box = None                                       # gemeinsamer Inhaltsrahmen aller Bilder
    for f in fr:
        b = f.getchannel("A").point(lambda v: 255 if v > 20 else 0).getbbox()
        if b:
            box = b if box is None else (min(box[0], b[0]), min(box[1], b[1]), max(box[2], b[2]), max(box[3], b[3]))
    fr = [f.crop(box) for f in fr]
    s = FIG_H / fr[0].height
    w = max(1, round(fr[0].width * s))
    streifen = Image.new("RGBA", (w * len(fr), FIG_H))
    for i, f in enumerate(fr):
        streifen.paste(f.resize((w, FIG_H), Image.LANCZOS), (i * w, 0))
    streifen = streifen.quantize(256, method=Image.Quantize.FASTOCTREE)      # Farbpalette: kleine Dateien fürs Web
    streifen.save(os.path.join(HERE, "assets", "fig", name + ".png"), optimize=True)
    return [w, FIG_H, len(fr)]


def nur(namen):
    """Einzelne Figuren nachbauen: python3 assets_bauen.py kim_gruss mia_gruss …"""
    pfad = os.path.join(HERE, "assets", "fig", "figuren.json")
    with open(pfad) as f:
        meta = json.load(f)
    for n in namen:
        meta[n] = streifen_bauen(n, FIGUREN[n])
        print(n, meta[n])
    with open(pfad, "w") as f:
        json.dump(meta, f, indent=1)


def freistellen(pfad):
    """Weißen Hintergrund (vom Rand her zusammenhängend) transparent machen."""
    from PIL import ImageDraw
    roh = Image.open(pfad)
    if roh.mode == "RGBA" and roh.getpixel((0, 0))[3] == 0:     # schon echt freigestellt
        return roh
    im = roh.convert("RGB")
    key = (255, 0, 255)
    for ecke in [(0, 0), (im.width - 1, 0), (0, im.height - 1), (im.width - 1, im.height - 1)]:
        if im.getpixel(ecke) != key:
            ImageDraw.floodfill(im, ecke, key, thresh=60)
    rgba = im.convert("RGBA")
    rgba.putdata([(0, 0, 0, 0) if p[:3] == key else p for p in rgba.getdata()])
    return rgba


def main():
    meta = {}
    for name, datei in BEGLEITER.items():            # Begleiter-Tiere: freigestellte Einzelbilder
        im = freistellen(os.path.join(BEG, datei))
        if name == "pokal":                          # weiße Flächen innerhalb der Henkel (nicht mit dem Rand verbunden)
            px = im.load()
            for y in range(im.height):
                for x in range(im.width):
                    r, g, b, a = px[x, y]
                    if a and min(r, g, b) > 232 and max(r, g, b) - min(r, g, b) < 18:
                        px[x, y] = (0, 0, 0, 0)
        if name == "trampolin":                      # hellen Bodenschatten unter den Beinen entfernen
            px = im.load()
            for y in range(int(im.height * 0.55), im.height):
                for x in range(im.width):
                    r, g, b, a = px[x, y]
                    if a and min(r, g, b) > 170 and max(r, g, b) - min(r, g, b) < 45:
                        px[x, y] = (0, 0, 0, 0)
        im = im.crop(im.getchannel("A").getbbox())
        h = {"teleporter": 200, "rennauto": 200, "trampolin": 160, "schneemann": 160, "pokal": 400}.get(name, 90 if name.startswith("osterei") else 140)
        w = max(1, round(im.width * h / im.height))
        im.resize((w, h), Image.LANCZOS).save(os.path.join(HERE, "assets", "fig", name + ".png"), optimize=True)
        meta[name] = [w, h, 1]
    os.makedirs(os.path.join(HERE, "assets", "hg"), exist_ok=True)
    for f in sorted(os.listdir(HG)):                 # Welt-Hintergründe: 720 px hoch, JPG
        if (f.startswith("bg_") or f.startswith("hg_")) and f.endswith(".png"):
            im = Image.open(os.path.join(HG, f)).convert("RGB")
            im = im.resize((round(im.width * 720 / im.height), 720), Image.LANCZOS)
            im.save(os.path.join(HERE, "assets", "hg", f[3:-4].split("_")[0] + ".jpg"), quality=80, optimize=True)
    for name, datei in FIGUREN.items():
        meta[name] = streifen_bauen(name, datei)
    # Studio-Vorspann: LEMMA als Löwe, 4×2 Bilder mit Bühnen-Hintergrund (wird im Spiel kreisrund ausgeschnitten)
    roh = Image.open(os.path.join(SRC, "droide_loewe_4x2.png")).convert("RGB")
    cw, ch = roh.width // 4, roh.height // 2
    hl = 360
    streifen = Image.new("RGB", (hl * 8, hl))
    for i in range(8):
        zelle = roh.crop(((i % 4) * cw, (i // 4) * ch, (i % 4 + 1) * cw, (i // 4 + 1) * ch))
        q = min(cw, ch)                              # quadratischer Ausschnitt um Kopf und Mähne
        x0, y0 = (cw - q) // 2, max(0, (ch - q) // 2 - ch // 12)
        zelle = zelle.crop((x0, y0, x0 + q, y0 + q)).resize((hl, hl), Image.LANCZOS)
        streifen.paste(zelle, (i * hl, 0))
    streifen.save(os.path.join(HERE, "assets", "fig", "droide_loewe.jpg"), quality=85)
    with open(os.path.join(HERE, "assets", "fig", "figuren.json"), "w") as f:
        json.dump(meta, f, indent=1)
    for ziel, quelle in MUSIK.items():
        shutil.copy(os.path.join(HERE, "..", "losspiele", "musik", quelle + ".ogg"),
                    os.path.join(HERE, "assets", "musik", ziel + ".ogg"))
    shutil.copy(os.path.join(HERE, "..", "losspiele", "schrift", "FredokaOne.ttf"), os.path.join(HERE, "assets", "schrift"))
    shutil.copy(os.path.join(HERE, "..", "losspiele", "schrift", "OFL.txt"), os.path.join(HERE, "assets", "schrift"))
    for f in ("DejaVuSans.ttf", "DejaVuSans-Bold.ttf", "DejaVuSansMono.ttf"):
        shutil.copy(os.path.join("/usr/share/fonts/truetype/dejavu", f), os.path.join(HERE, "assets", "schrift"))
    import glob, subprocess                          # Figuren verlustarm verkleinern (Web-Download!)
    if shutil.which("pngquant"):
        subprocess.run(["pngquant", "--force", "--ext", ".png", "--quality", "70-95", "--skip-if-larger"] +
                       glob.glob(os.path.join(HERE, "assets", "fig", "*.png")), check=False)
    print(json.dumps(meta))


if __name__ == "__main__":
    import sys
    nur(sys.argv[1:]) if sys.argv[1:] else main()
