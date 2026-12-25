"""The Droid Examiner – Gamified Exam Training in Diskrete Strukturen (Jump & Run + Exam-Trainer) (pygame-ce, läuft auch im Browser via pygbag).

Szenen: Titel → Karte (Welten/Level) → Merkzettel → Level (laufen, springen, Stationen mit Aufgaben) → Ergebnis.
Außerdem: Shop (Kostüme, Begleiter, Optik, Extras), Sammlung (Sammelkarten, Urkunden), Bonus-Modi, Training (gezielt die
schwächsten Aufgabentypen), Klausur-Sprint (Endlevel mit Zertifikat). Fortschritt wird automatisch gespeichert.
Bedienung: Tastatur (Pfeile/A-D, Leertaste/W/↑, Ziffern, Enter) oder Touch (Knöpfe am Bildschirmrand).
"""
import asyncio
import hashlib
import json
import itertools
import math
import os
import random
import re
import sys
import time
from array import array

import pygame

import aufgaben
import begriffe
import erklaerungen
import sprache
import welten
from sprache import En, T

WEB = sys.platform == "emscripten"
HERE = os.path.dirname(os.path.abspath(__file__))
H = 720
W = 1280                                    # wird in start() ans Seitenverhältnis angepasst (1100 … 1600)


def A(*p):
    return os.path.join(HERE, "assets", *p)


# ---------------------------------------------------------------- Farben, Schrift, Grafik
NAVY = (35, 40, 70)
GOLD = (240, 170, 20)
CREME = (250, 248, 240)
GRUEN = (47, 168, 79)
ROT = (210, 60, 60)
WEISS = (255, 255, 255)
GRAU = (120, 120, 130)

_fonts = {}
_texte = {}


class Schrift(pygame.font.Font):
    """Schrift, die in der englischen Fassung die Übersetzung misst und zeichnet (sprache.py)."""

    def size(self, s):
        return super().size(T(s))

    def render(self, s, *a, **k):
        return super().render(T(s), *a, **k)


def font(px, art="text"):
    key = (px, art)
    if key not in _fonts:
        datei = {"titel": "FredokaOne.ttf", "text": "DejaVuSans.ttf", "fett": "DejaVuSans-Bold.ttf",
                 "mono": "DejaVuSansMono.ttf"}[art]
        _fonts[key] = Schrift(A("schrift", datei), int(px))
    return _fonts[key]


_titel_ok = {}


def titel_kann(s):
    """Hat die Titelschrift alle Zeichen von s? (Mathezeichen wie ℤ, ∀, ∘ fehlen ihr.)"""
    if s not in _titel_ok:
        m = font(30, "titel").metrics(s)
        _titel_ok[s] = all(c.isspace() or (g is not None and g[:4] != (0, 0, 0, 0)) for c, g in zip(s, m))
    return _titel_ok[s]


def txt(s, px, farbe=NAVY, art="text"):
    s = T(s)
    if art == "titel" and not s.isascii() and not titel_kann(s):
        art = "fett"                                     # sonst blieben Mathezeichen unsichtbar
    key = (s, px, farbe, art)
    if key not in _texte:
        if len(_texte) > 1500:
            _texte.clear()
        _texte[key] = mit_strich(s, px, farbe, art) if "\u0305" in s else font(px, art).render(s, True, farbe)
    return _texte[key]



def mit_strich(s, px, farbe, art):
    """Überstrich (Komplement) als eine durchgehende Linie zeichnen statt als einzelne Zeichen."""
    f, glatt, laeufe = font(px, art), En("") if s.__class__ is En else "", []
    for c in s:
        if c != "\u0305":
            glatt += c
        elif laeufe and laeufe[-1][1] == len(glatt) - 1:
            laeufe[-1][1] = len(glatt)
        elif not laeufe or laeufe[-1][1] != len(glatt):
            laeufe.append([len(glatt) - 1, len(glatt)])
    im = f.render(glatt, True, farbe).convert_alpha()
    for a, b in laeufe:
        x0, x1 = f.size(glatt[:a])[0], f.size(glatt[:b])[0]
        y = max(0, round(im.get_height() * 0.5 - px * 0.5))
        pygame.draw.line(im, farbe, (x0 + 1, y), (x1 - 2, y), max(2, px // 13))
    return im


SAAT = None                                              # Tests setzen eine Saat: dann ist jeder Ablauf reproduzierbar


def neuer_zufall():
    """Zufallsgenerator für Szenen: im Spiel echt zufällig, in Tests (SAAT gesetzt) fest und reproduzierbar."""
    global SAAT
    if SAAT is None:
        return random.Random()
    SAAT += 1
    return random.Random(SAAT)


TEXTBILD = txt                                      # Alias (lokale Variablen heißen oft txt)

GOD_PRUEFWERT = "5b279f98b14ca4dd7f1eee8d88d643a0fe5c059748cc7b28a743288760d83f9d"    # SHA-256 des God-Mode-Codes


def ist_god_code(s):
    """Der Code selbst steht nicht im Quelltext, nur sein Prüfwert."""
    return hashlib.sha256(s.encode()).hexdigest() == GOD_PRUEFWERT


SPIEGELSCHRIFT = [False]                            # Spiegelwelt: Schrift vorab spiegeln, damit sie am Ende lesbar ist


def blit_txt(ziel, s, px, pos, farbe=NAVY, art="text", anker="topleft"):
    im = txt(s, px, farbe, art)
    if SPIEGELSCHRIFT[0]:
        im = pygame.transform.flip(im, True, False)
    r = im.get_rect(**{anker: pos})
    ziel.blit(im, r)
    return r


def umbrechen(s, px, breite, art="text"):
    s = T(s)
    f = font(px, art)
    zeilen = []
    for absatz in s.split("\n"):
        if absatz.startswith("|  "):           # Tabellenzeile (nicht |A| …)
            zeilen.append(absatz)
            continue
        z = ""
        for w in absatz.split(" "):
            t = (z + " " + w).strip() if z else w
            if f.size(t)[0] > breite and z:
                zeilen.append(z)
                z = w
            else:
                z = t
        zeilen.append(z)
    return zeilen


def formeln_schuetzen(s):
    """Formeln stehen in den Aufgaben zwischen doppelten Leerzeichen – dort nicht umbrechen."""
    out = []
    for absatz in s.split("\n"):
        if "  " in absatz and not absatz.startswith("|  "):
            teile = absatz.split("  ")
            absatz = " ".join(t.replace(" ", "\u00a0") if i % 2 else t for i, t in enumerate(teile))
        out.append(absatz.replace(" ?", "\u00a0?").replace(" .", "\u00a0."))
    return "\n".join(out)


def zeilen_fuer(s, px, breite):
    s = T(s)
    zeilen = umbrechen(s.__class__(formeln_schuetzen(s)), px, breite)
    if any(font(px).size(z)[0] > breite for z in zeilen if not z.startswith("|  ")):
        zeilen = umbrechen(s, px, breite)              # Formel zu lang für eine Zeile: dann doch umbrechen
    return zeilen


_VENN_CACHE = {}


def venn_geo(n, rect):
    if n == 3:
        r_ = min(rect.width * 0.27, rect.height * 0.28)
    else:
        r_ = min(rect.width * 0.27, rect.height * 0.38)
    cx, cy = rect.centerx, rect.centery - (r_ * 0.075 if n == 3 else 0)
    if n == 2:
        mitten = [(cx - r_ * 0.6, cy), (cx + r_ * 0.6, cy)]
    else:
        mitten = [(cx - r_ * 0.6, cy - r_ * 0.45), (cx + r_ * 0.6, cy - r_ * 0.45), (cx, cy + r_ * 0.6)]
    return mitten, r_


def venn_region(n, rect, p):
    """Region (Bitmaske) unter Punkt p oder None (außerhalb der Grundmenge)."""
    if not rect.collidepoint(p):
        return None
    mitten, r_ = venn_geo(n, rect)
    return sum(1 << i for i, m in enumerate(mitten) if math.hypot(p[0] - m[0], p[1] - m[1]) <= r_)


def venn_zeichnen(s, n, markiert, rect, falsch=()):
    """Venn-Diagramm: Grundmenge U als Rechteck, Kreise A, B (, C); markierte Regionen schraffiert/gefärbt."""
    schluessel = (n, tuple(sorted(markiert)), tuple(sorted(falsch)), rect.size)
    bild = _VENN_CACHE.get(schluessel)
    if bild is None:
        bild = pygame.Surface(rect.size, pygame.SRCALPHA)
        lokal = pygame.Rect(0, 0, rect.width, rect.height)
        bild.fill((255, 255, 255, 255))
        schritt = 3
        for y in range(0, rect.height, schritt):
            for x in range(0, rect.width, schritt):
                m = venn_region(n, lokal, (x, y))
                if m in markiert:
                    streifen = (x + y) // 9 % 2 == 0
                    farbe = (230, 90, 90) if m in falsch else (240, 160, 40) if streifen else (250, 215, 140)
                    bild.fill(farbe, (x, y, schritt, schritt))
                elif m in falsch:
                    bild.fill((250, 190, 190), (x, y, schritt, schritt))
        mitten, r_ = venn_geo(n, lokal)
        for i, mm in enumerate(mitten):
            pygame.draw.circle(bild, NAVY, (int(mm[0]), int(mm[1])), int(r_), 3)
            w_ = [math.radians(225), math.radians(315), math.radians(20)][i]
            px = max(14, int(r_ * 0.3))
            blit_txt(bild, "ABC"[i], px, (mm[0] + math.cos(w_) * (r_ + px * 0.6), mm[1] + math.sin(w_) * (r_ + px * 0.6)),
                     NAVY, "titel", "center")
        pygame.draw.rect(bild, NAVY, lokal, 3, border_radius=10)
        blit_txt(bild, "U", 28, (16, 8), NAVY, "titel")
        if len(_VENN_CACHE) > 60:
            _VENN_CACHE.clear()
        _VENN_CACHE[schluessel] = bild
    s.blit(bild, rect.topleft)


def graph_zeichnen(s, n, E, rect, gerichtet=False, knoten_r=20, namen=None):
    """Graph, Knoten 1 … n (oder namen) gleichmäßig auf einem Kreis; gerichtet: Pfeile v → w."""
    pygame.draw.rect(s, (255, 255, 255), rect, border_radius=14)
    pygame.draw.rect(s, (200, 205, 215), rect, 2, border_radius=14)
    cx, cy, rad = rect.centerx, rect.centery, min(rect.width, rect.height) / 2 - 34
    pos = {v: (cx + rad * math.sin(2 * math.pi * (v - 1) / n), cy - rad * math.cos(2 * math.pi * (v - 1) / n))
           for v in range(1, n + 1)}
    for v, w in E:
        (x1, y1), (x2, y2) = pos[v], pos[w]
        if not gerichtet:
            pygame.draw.line(s, (60, 70, 100), pos[v], pos[w], 4)
            continue
        d = math.hypot(x2 - x1, y2 - y1) or 1
        ux, uy = (x2 - x1) / d, (y2 - y1) / d
        nx, ny = -uy * 5, ux * 5                         # leicht versetzt, damit v→w und w→v beide sichtbar sind
        sx, sy = x1 + ux * knoten_r + nx, y1 + uy * knoten_r + ny
        ex, ey = x2 - ux * (knoten_r + 2) + nx, y2 - uy * (knoten_r + 2) + ny
        pygame.draw.line(s, (60, 70, 100), (sx, sy), (ex, ey), 3)
        pygame.draw.polygon(s, (60, 70, 100), [(ex, ey), (ex - ux * 14 - uy * 7, ey - uy * 14 + ux * 7),
                                               (ex - ux * 14 + uy * 7, ey - uy * 14 - ux * 7)])
    for v, (x, y) in pos.items():
        pygame.draw.circle(s, (47, 111, 220), (int(x), int(y)), knoten_r)
        pygame.draw.circle(s, (20, 40, 90), (int(x), int(y)), knoten_r, 2)
        blit_txt(s, namen[v - 1] if namen else str(v), knoten_r + 2, (x, y), (255, 255, 255), "fett", "center")


def textblock(ziel, s, px, rect, farbe=NAVY, zentriert=False):
    """Text mit Umbruch in rect; Zeilen mit | in Festbreitenschrift. Liefert benutzte Höhe."""
    y = rect.top
    for z in zeilen_fuer(s, px, rect.width):
        if z.startswith("|  "):
            im = txt(z[1:], int(px * 0.92), farbe, "mono")
        else:
            im = txt(z, px, farbe)
        x = rect.centerx - im.get_width() // 2 if zentriert else rect.left
        ziel.blit(im, (x, y))
        y += int(px * 1.35)
    return y - rect.top


def stichpunkte(ziel, zeilen, rect, px=28, farbe=NAVY, abstand=10):
    """Aufzählung in rect; Schrift wird so lange verkleinert, bis alles hineinpasst."""
    while px > 14:
        hoehe = sum(len(umbrechen(z, px, rect.width - int(px * 1.2))) * int(px * 1.35) + abstand for z in zeilen)
        if hoehe <= rect.height:
            break
        px -= 1
    y = rect.top
    for z in zeilen:
        blit_txt(ziel, "•", px, (rect.left, y), farbe, "fett")
        y += textblock(ziel, z, px, pygame.Rect(rect.left + int(px * 1.2), y, rect.width - int(px * 1.2), rect.height),
                       farbe) + abstand
    return y - rect.top


def passender_text(s, px, breite, art="text", unten=14):
    s = T(s)
    if art == "titel" and not s.isascii() and not titel_kann(s):
        art = "fett"
    while px > unten and font(px, art).size(s)[0] > breite:
        px -= 1
    return px


class Anim:
    """Bildstreifen aus assets/fig (siehe assets_bauen.py); Bilder auf Wunschhöhe skaliert und gecacht."""
    with open(A("fig", "figuren.json")) as _f:
        META = json.load(_f)

    def __init__(self, name):
        self.name = name
        w, h, n = Anim.META[name]
        streifen = pygame.image.load(A("fig", name + ".png")).convert_alpha()
        self.bilder = [streifen.subsurface((i * w, 0, w, h)) for i in range(n)]
        self.cache = {}

    def bild(self, t, hoehe, fps=10, flip=False, nr=None):
        i = (int(t * fps) if nr is None else nr) % len(self.bilder)
        key = (i, int(hoehe), flip)
        if key not in self.cache:
            b = self.bilder[i]
            s = hoehe / b.get_height()
            im = pygame.transform.smoothscale(b, (max(1, int(b.get_width() * s)), int(hoehe)))
            self.cache[key] = pygame.transform.flip(im, True, False) if flip else im
        return self.cache[key]

    STEHEN = {"kim_laufen": 1, "mia_laufen": 1, "sam_laufen": 1, "ben_laufen": 1, "lea_laufen": 1, "alex_laufen": 5,
              "elif_laufen": 1, "robin_laufen": 1}

    def steh_nr(self):
        """Laufbild, das am ehesten wie ruhiges Stehen aussieht: ausgesucht, sonst das mit den Füßen am dichtesten beisammen."""
        if self.name in self.STEHEN:
            return self.STEHEN[self.name]
        if not hasattr(self, "_steh"):
            def fuss(b):
                h = b.get_height()
                return b.subsurface((0, h * 3 // 4, b.get_width(), h - h * 3 // 4)).get_bounding_rect(min_alpha=80).width
            self._steh = min(range(len(self.bilder)), key=lambda i: fuss(self.bilder[i]))
        return self._steh


_anims = {}


STUDIS = ("ben", "mia", "kim", "sam", "kofi", "lea", "alex", "elif", "robin", "mei")


def anim(name):
    wer, _, pose = name.partition("_")
    if THEMA["id"] in ("weihnacht", "ostern") and wer in STUDIS:      # Lerngruppe im Saison-Outfit
        if pose == "laufen":
            name = f"{wer}_{THEMA['id']}"
        elif pose == "gruss":
            name = f"{wer}_{THEMA['id']}_gruss"
        elif name == "ben_jubeln":
            name = f"ben_jubeln_{THEMA['id']}"
        elif pose in ("jubeln", "lachen"):                            # Jubelbilder gibt es dort nur von Ben: die anderen lachen
            name = f"{wer}_lachen_{THEMA['id']}"
    if name not in _anims:
        _anims[name] = Anim(name)
    return _anims[name]


# ---------------------------------------------------------------- Klang (ohne numpy, auch im Browser)
# welches der vier Weihnachtsstücke wo läuft
WEIHNACHTSMUSIK = {"menu": 1, "logik": 2, "mengen": 3, "relationen": 4, "beweise": 2, "graphen": 1, "algebra": 4, "quiz": 3, "disco": 4}


class Klang:
    def __init__(self):
        self.an = True
        self.sounds = {}
        self.musik_jetzt = None
        try:
            if not pygame.mixer.get_init():
                # Browser/Handy: großer Puffer gegen Knacken (Aussetzer, wenn ein Bild länger dauert)
                pygame.mixer.init(44100, -16, 2, 4096 if WEB else 1024)
            self.ok = True
        except Exception:
            self.ok = False
            return
        self.kanaele = pygame.mixer.get_init()[2]
        self.sounds = {"bit": self.ton([(1320, .05), (1760, .07)], .25),
                       "sprung": self.ton([(440, .04), (660, .06)], .18),
                       "richtig": self.ton([(523, .08), (659, .08), (784, .08), (1046, .18)], .3),
                       "falsch": self.ton([(300, .12), (220, .25)], .3, rechteck=True),
                       "aua": self.ton([(200, .1), (150, .12)], .3, rechteck=True),
                       "tor": self.ton([(392, .1), (523, .1), (659, .1), (784, .1), (1046, .3)], .3),
                       "plopp": self.ton([(880, .03), (330, .06)], .3),
                       "klick": self.ton([(1000, .02)], .15)}
        # bessere, vorgerechnete Effekte (sfx_bauen.py); fehlt eine Datei, bleibt der einfache Ton
        LAUT = {"laser": .35, "explosion": .5, "beam": .45, "dose": .5, "turbo": .4, "richtig": .45, "falsch": .4,
                "bit": .3, "bruellen": .7, "tor": .45, "sprung": .25, "aua": .4, "plopp": .35, "klick": .25}
        for name, laut in LAUT.items():
            try:
                snd = pygame.mixer.Sound(A("sfx", name + ".ogg"))
                snd.set_volume(laut)
                self.sounds[name] = snd
            except Exception:
                pass

    def ton(self, folge, laut, rechteck=False):
        rate = pygame.mixer.get_init()[0]                 # tatsächliche Abtastrate (Browser: oft 48000)
        a = array("h")
        for f, d in folge:
            n = int(rate * d)
            for i in range(n):
                hull = min(1, i / 300) * min(1, (n - i) / 600)
                ph = 2 * math.pi * f * i / rate
                v = (1 if math.sin(ph) > 0 else -1) * 0.5 if rechteck else math.sin(ph)
                s = int(32767 * 0.6 * laut * hull * v)          # Reserve gegen Übersteuern mit der Musik
                for _ in range(self.kanaele):
                    a.append(s)
        return pygame.mixer.Sound(buffer=a.tobytes())

    vol_fx = 0.5                          # Schieberegler 0..1 (0.5 = ursprüngliche Lautstärke)
    vol_musik = 0.5
    stil = "standard"                     # Musik-Stil: standard / ruhig / aus

    def stimme(self, name):
        """Sprachaufnahme (assets/sfx/<name>.ogg) abspielen; wird beim ersten Mal geladen. Englisch: <name>_en.ogg."""
        if sprache.AN[0] and re.match(r"ot_\d|nach_", name):
            name += "_en"
        if not (self.ok and self.an and self.vol_fx > 0):
            return
        try:
            if name not in self.sounds:
                self.sounds[name] = pygame.mixer.Sound(A("sfx", name + ".ogg"))
            snd = self.sounds[name]
            snd.set_volume(min(1.0, 0.9 * self.vol_fx * 1.6))
            snd.play()
        except Exception:
            pass

    def spiel(self, name):
        if self.ok and self.an and name in self.sounds and self.vol_fx > 0:
            snd = self.sounds[name]
            if not hasattr(self, "basis"):
                self.basis = {}
            b = self.basis.setdefault(name, snd.get_volume())
            snd.set_volume(min(1.0, b * 2 * self.vol_fx))
            snd.play()

    def js(self, befehl, *args):
        """Musik im Browser: wird erst bei Bedarf von der Webseite nachgeladen (nicht im Startpaket)."""
        try:
            import platform
            getattr(platform.window, befehl)(*args)
        except Exception:
            pass

    def musik_datei(self, name):
        """Ruhiger Stil: drei Stücke, fest je Welt. Intro, Siegerehrung und Abspann behalten immer ihre eigene Musik."""
        if name in ("trailer", "sieg_pokal", "abspann"):
            return name
        if THEMA["id"] == "weihnacht":                   # Weihnachtsthema: festliche Musik in allen Welten
            return "weihnacht_ruhig" if self.stil == "ruhig" else f"weihnacht_{WEIHNACHTSMUSIK.get(name, 1)}"
        if self.stil == "ruhig":
            return f"ruhig_{sum(map(ord, name)) % 3 + 1}"
        return name

    def musik(self, name):
        saison = THEMA["id"] == "weihnacht"
        if saison != getattr(self, "musik_saison", False):     # Thema gewechselt: Stück neu wählen
            self.musik_saison = saison
            if self.ok and name and name == self.musik_jetzt:
                self.musik_jetzt = ""
        if not self.ok or name == self.musik_jetzt:
            return
        w = getattr(self, "musik_warte", None)
        if w and w[0] == name and time.time() < w[1]:   # Wechsel ist schon eingeplant (Ausblenden läuft)
            return
        if self.musik_jetzt == "trailer":                # klarer Schnitt nach dem Intro: stoppen, kurz Stille
            self.musik_stopp()
            self.musik_warte = (name, time.time() + 1.0)
            self.musik_jetzt = None
            return
        self.musik_jetzt = name
        self.musik_warte = None
        if name is None:                                 # Szene ohne Musik (Vorspann, Outtakes): nur stoppen
            self.trailer_stopp()
            self.musik_stopp()
            return
        if WEB:
            self.js("droid_musik", f"musik/{self.musik_datei(name)}.ogg", self.musik_lautstaerke(), name != "trailer")
            return
        if name == "trailer":                            # Trailer als eigener Klang (im Browser zuverlässig stoppbar)
            try:
                pygame.mixer.music.stop()
            except Exception:
                pass
            try:
                if getattr(self, "trailer", None) is None:
                    self.trailer = pygame.mixer.Sound(A("musik", "trailer.ogg"))
                self.trailer.set_volume(self.musik_lautstaerke())
                self.trailer_kanal = self.trailer.play()
            except Exception:
                pass
            return
        self.trailer_stopp()
        try:                                             # laufende Musik erst ausblenden, dann wechseln (kein Knacken)
            if pygame.mixer.music.get_busy() and not getattr(self, "_ausgeblendet", False):
                pygame.mixer.music.fadeout(500)
                self._ausgeblendet = True
                self.musik_jetzt = None
                self.musik_warte = (name, time.time() + 0.55)
                return
        except Exception:
            pass
        self._ausgeblendet = False
        try:
            pygame.mixer.music.load(A("musik", self.musik_datei(name) + ".ogg"))
            pygame.mixer.music.set_volume(self.musik_lautstaerke())
            pygame.mixer.music.play(-1)
        except Exception:
            pass

    def ueberblenden(self, name):
        """Vom Trailer direkt (ohne Pause) zu einem anderen Stück wechseln; der Trailer klingt kurz aus."""
        if not self.ok or self.musik_jetzt == name:
            return
        if WEB:
            self.js("droid_musik_stopp")
        else:
            t = getattr(self, "trailer", None)
            if t is not None:
                t.fadeout(900)
        self.musik_jetzt = None
        self.musik_warte = None
        self.musik(name)

    def trailer_stopp(self):
        t = getattr(self, "trailer", None)
        if t is not None:
            try:
                t.stop()
            except Exception:
                pass

    def musik_stopp(self):
        if WEB:
            self.js("droid_musik_stopp")
            return
        self.trailer_stopp()
        try:
            pygame.mixer.music.fadeout(1200)                 # weich ausblenden statt hart abschneiden (Knacken)
        except Exception:
            pass

    def musik_takt(self):
        """Verzögerten Musikstart (nach der Stille) auslösen."""
        if self.musik_jetzt != "trailer" and getattr(self, "trailer", None) is not None \
                and getattr(self, "trailer_kanal", None) is not None and self.trailer_kanal.get_busy():
            self.trailer_stopp()                         # Sicherheitsnetz: Trailer läuft nie im Spiel weiter
        w = getattr(self, "musik_warte", None)
        if w and time.time() >= w[1]:
            self.musik_warte = None
            self.musik(w[0])

    def pause(self, an):
        if WEB:
            self.js("droid_musik_pause", bool(an))
            return
        if self.ok:
            (pygame.mixer.music.pause if an else pygame.mixer.music.unpause)()

    musik_an = True                       # Option „nur Effekte“: Musik aus, Effekte an

    def musik_lautstaerke(self):
        return min(1.0, 0.6 * self.vol_musik) if (self.an and self.musik_an) else 0

    def stil_setzen(self, stil):
        alt = self.stil
        self.stil = stil
        self.musik_an = stil != "aus"
        self.lautstaerke_setzen()
        if alt != stil and self.musik_jetzt and self.musik_jetzt != "trailer":
            name, self.musik_jetzt = self.musik_jetzt, None
            self.musik(name)

    def umschalten(self):
        self.an = not self.an
        self.lautstaerke_setzen()

    def lautstaerke_setzen(self):
        if WEB:
            self.js("droid_musik_vol", self.musik_lautstaerke())
            return
        if self.ok:
            pygame.mixer.music.set_volume(self.musik_lautstaerke())
            if getattr(self, "trailer", None) is not None:
                self.trailer.set_volume(self.musik_lautstaerke())


# ---------------------------------------------------------------- Speichern (Datei bzw. localStorage)
class Speicher:
    DATEI = os.path.join(HERE, "fortschritt.json")
    LEER = {"sterne": {}, "bits": 0, "box": {}, "stat": {}, "kostuem": "standard", "gekauft": ["standard"],
            "joker": 1, "anruf": 1, "herzen": 3, "abzeichen": [], "ton": True, "zuletzt": None, "pruefung": None,
            "rekord_serie": 0, "sidekick": None, "sidekicks": [], "thema": "standard", "spur": "keine", "sprache": "de",
            "optik": ["standard", "keine"], "urkunden": {}, "karten": {}, "rekorde": {}, "eier": []}

    def __init__(self):
        self.d = dict(self.LEER)
        try:
            if WEB:
                import platform
                roh = platform.window.localStorage.getItem("droidenrun")
                if roh:
                    self.d.update(json.loads(str(roh)))
            elif os.path.exists(self.DATEI):
                with open(self.DATEI) as f:
                    self.d.update(json.load(f))
        except Exception:
            pass
        self.umstellen()

    ERSETZT = {"G1_gradsumme": "G4_gradfolge"}             # entfernter Aufgabentyp → Nachfolger

    def umstellen(self):
        """Alte Spielstände: Lernstand entfernter Aufgabentypen auf den Nachfolger übertragen."""
        box, stat = dict(self.d["box"]), dict(self.d["stat"])
        for alt, neu in self.ERSETZT.items():
            if alt in box:
                box[neu] = max(box.pop(alt), box.get(neu, 0))
            if alt in stat:
                stat[neu] = [x + y for x, y in zip(stat.pop(alt), stat.get(neu, [0, 0]))]
        self.d["box"], self.d["stat"] = box, stat

    def sichern(self):
        roh = json.dumps(self.d)
        try:
            if WEB:
                import platform
                platform.window.localStorage.setItem("droidenrun", roh)
            else:
                with open(self.DATEI, "w") as f:
                    f.write(roh)
        except Exception:
            pass

    # Spielstand als Datei (Browser- oder Gerätewechsel). Der gespeicherte Stand selbst bleibt unverändert.
    DATEI_NAME = "droid-examiner-spielstand.json"
    NICHT_MITNEHMEN = ("god",)                             # God Mode hängt an Adresse bzw. Gerät, nicht am Spielstand

    @staticmethod
    def _pruefsumme(daten):
        return hashlib.sha256(("droid-examiner/" + json.dumps(daten, sort_keys=True)).encode()).hexdigest()[:24]

    def als_datei(self):
        """Text der Spielstand-Datei."""
        daten = {k: v for k, v in self.d.items() if k not in self.NICHT_MITNEHMEN}
        return json.dumps({"spiel": "droid-examiner", "version": 1, "daten": daten,
                           "pruefsumme": self._pruefsumme(daten)}, ensure_ascii=False)

    @classmethod
    def datei_lesen(cls, text):
        """Prüft eine Spielstand-Datei und gibt die Daten zurück; ValueError, wenn sie nicht passt."""
        try:
            roh = json.loads(text)
        except Exception:
            raise ValueError("Das ist keine Spielstand-Datei.")
        if not isinstance(roh, dict) or roh.get("spiel") != "droid-examiner" or not isinstance(roh.get("daten"), dict):
            raise ValueError("Das ist keine Spielstand-Datei.")
        if roh.get("pruefsumme") != cls._pruefsumme(roh["daten"]):
            raise ValueError("Die Datei ist beschädigt oder wurde verändert.")
        daten = roh["daten"]
        for k, leer in cls.LEER.items():                      # Grundfelder müssen den richtigen Typ haben
            if k in daten and leer is not None and not isinstance(daten[k], type(leer)):
                raise ValueError("Die Datei ist beschädigt oder wurde verändert.")
        return {k: v for k, v in daten.items() if k not in cls.NICHT_MITNEHMEN}

    def uebernehmen(self, daten):
        """Ersetzt den Spielstand vollständig durch die geprüften Daten einer Datei."""
        god = self.d.get("god", False)
        self.d = dict(self.LEER)
        self.d.update(daten)
        self.d["god"] = god
        self.umstellen()
        self.sichern()

    # Lernstand: Leitner-Kästchen 0 … 4 je Aufgabentyp
    def box(self, gid):
        return self.d["box"].get(gid, 0)

    def antwort(self, gid, richtig):
        b = self.box(gid)
        self.d["box"][gid] = min(4, b + 1) if richtig else max(0, b - 2)
        st = self.d["stat"].setdefault(gid, [0, 0])
        st[0 if richtig else 1] += 1

    def bereitschaft(self, gids=None):
        gids = list(gids or aufgaben.im_spiel())
        return sum(self.box(g) for g in gids) / (4 * len(gids))

    def ei(self, name):
        """Easter Egg gefunden (einmalig zählen)."""
        if name not in self.d["eier"]:
            self.d["eier"].append(name)
            self.d["bits"] += 25
            self.sichern()
            return True
        return False

    def abzeichen(self, name):
        if name not in self.d["abzeichen"]:
            self.d["abzeichen"].append(name)
            return True
        return False


def gid_wahl(sp, gids, r, stufe_max=3, zufall=0.25):
    """Aufgabentyp wählen: bevorzugt schwache (niedriges Kästchen), etwas Zufall gegen Monotonie."""
    kand = [g for g in gids if aufgaben.GEN[g][1] <= stufe_max] or list(gids)
    if r.random() < zufall:
        return r.choice(kand)
    gew = [(5 - sp.box(g)) ** 2 for g in kand]
    return r.choices(kand, gew)[0]


# ---------------------------------------------------------------- Eingabe: Tastatur + Zeiger (Maus/Touch)
class Eingabe:
    def __init__(self):
        self.zeiger = {}             # id -> (x, y)
        self.tipps = []              # neue Berührungen/Klicks in diesem Bild
        self.tasten = []             # neue Tastendrücke (KEYDOWN-Events)
        self.touch = WEB
        self.start = {}              # id -> Startpunkt der Berührung
        self.wisch = {}              # id -> "hoch"/"runter", sobald eine Berührung als Wischen erkannt ist
        self.wisch_neu = []          # neue Wischgesten in diesem Bild
        self.zeit = {}               # id -> Zeitpunkt des Aufsetzens (ms)
        self.tipp_neu = []           # kurze Tipper ("tipp"/"doppel"), gemeldet beim Loslassen
        self.letzter_tipp = -10000
        self.spur = {}               # id -> [(ms, Punkt)] der letzten Bewegungen
        self.wisch_zeit = {}

    def _los(self, k):
        """Finger/Maus losgelassen: kurzer, ruhiger Druck = Tipp; zweiter Tipp kurz danach = Doppeltipp."""
        jetzt = pygame.time.get_ticks()
        if k in self.start and k not in self.wisch and jetzt - self.zeit.get(k, jetzt) < 220:
            p, q = self.start[k], self.zeiger.get(k, self.start[k])
            if abs(p[0] - q[0]) < 30 and abs(p[1] - q[1]) < 30:
                self.tipp_neu.append("doppel" if jetzt - self.letzter_tipp < 350 else "tipp")
                self.letzter_tipp = jetzt
        for d in (self.zeiger, self.start, self.wisch, self.zeit, self.spur, self.wisch_zeit):
            d.pop(k, None)

    def _bewegt(self, k, p):
        """Wischen = schnelle Bewegung in den letzten 180 ms (nicht ab Aufsetzpunkt): klappt auch aus dem Halten
        heraus und mehrmals mit demselben Finger."""
        self.zeiger[k] = p
        if k not in self.start:
            return
        jetzt = pygame.time.get_ticks()
        spur = [(t_, q) for t_, q in self.spur.get(k, []) if jetzt - t_ < 180] + [(jetzt, p)]
        self.spur[k] = spur
        q = spur[0][1]
        dx, dy = p[0] - q[0], p[1] - q[1]
        art = None
        if abs(dy) > 40 and abs(dy) > abs(dx):
            art = "hoch" if dy < 0 else "runter"
        elif abs(dx) > 60 and abs(dx) > abs(dy):         # waagerecht: nur als Geste melden (Konami im Titel)
            art = "links" if dx < 0 else "rechts"
        if art and (self.wisch.get(k) != art or jetzt - self.wisch_zeit.get(k, 0) > 350):
            if self.wisch.get(k) != art or jetzt - self.wisch_zeit.get(k, 0) > 350:
                self.wisch[k] = art
                self.wisch_zeit[k] = jetzt
                self.wisch_neu.append(art)
                self.spur[k] = [(jetzt, p)]

    def event(self, ev, skala):
        t = ev.type
        if t == pygame.KEYDOWN:
            self.tasten.append(ev)
        elif t == pygame.MOUSEBUTTONDOWN and ev.button == 1 and not getattr(ev, "touch", False):
            self.zeiger["m"] = ev.pos
            self.start["m"] = ev.pos
            self.zeit["m"] = pygame.time.get_ticks()
            self.tipps.append(ev.pos)
        elif t == pygame.MOUSEMOTION and "m" in self.zeiger and not getattr(ev, "touch", False):
            self._bewegt("m", ev.pos)
        elif t == pygame.MOUSEBUTTONUP and ev.button == 1 and not getattr(ev, "touch", False):
            self._los("m")
        elif t in (pygame.FINGERDOWN, pygame.FINGERMOTION):
            self.touch = True
            p = (ev.x * W, ev.y * H)
            k = ("f", ev.finger_id)
            if t == pygame.FINGERDOWN:
                self.tipps.append(p)
                self.start[k] = p
                self.zeit[k] = pygame.time.get_ticks()
            self._bewegt(k, p)
        elif t == pygame.FINGERUP:
            self._los(("f", ev.finger_id))

    def gedrueckt(self, rect):
        return any(rect.collidepoint(p) for p in self.zeiger.values())

    def neues_bild(self):
        self.tipps.clear()
        self.tasten.clear()
        self.wisch_neu.clear()
        self.tipp_neu.clear()


class Knopf:
    def __init__(self, rect, text, aktion, farbe=NAVY, schrift=30, aktiv=True, taste=None):
        self.rect = pygame.Rect(rect)
        self.text, self.aktion, self.farbe, self.schrift, self.aktiv, self.taste = text, aktion, farbe, schrift, aktiv, taste
        self.blitz = 0

    def zeichnen(self, s, ein):
        gedr = ein.gedrueckt(self.rect) and self.aktiv
        r = self.rect.move(0, 3 if gedr else 0)
        if not gedr:
            pygame.draw.rect(s, (0, 0, 0, 60), self.rect.move(0, 5), border_radius=16)
        f = self.farbe if self.aktiv else (170, 170, 180)
        pygame.draw.rect(s, f, r, border_radius=16)
        pygame.draw.rect(s, WEISS, r, 3, border_radius=16)
        px, zeilen = self.layout()
        y = r.centery - len(zeilen) * px * 1.25 / 2
        for z in zeilen:
            blit_txt(s, z, px, (r.centerx, y), WEISS, "fett", "midtop")
            y += px * 1.25

    def layout(self):
        """Schriftgröße und Zeilen so wählen, dass der (fette) Text in den Knopf passt."""
        r = self.rect
        px = self.schrift
        while True:
            zeilen = umbrechen(self.text, px, r.width - 24, "fett")
            breit = max((font(px, "fett").size(z)[0] for z in zeilen), default=0)
            if (len(zeilen) * px * 1.25 <= r.height - 10 and breit <= r.width - 16) or px <= 12:
                return px, zeilen
            px -= 1

    def pruefen(self, ein):
        if not self.aktiv:
            return False
        if any(self.rect.collidepoint(p) for p in ein.tipps) or (self.taste and any(e.key in self.taste for e in ein.tasten)):
            self.aktion()
            return True
        return False


def knoepfe_pruefen(knoepfe, ein, klang):
    for k in knoepfe:
        if k.pruefen(ein):
            klang.spiel("klick")
            return True
    return False


# ---------------------------------------------------------------- Hintergrund
SYMBOLE = "∀∃∧∨¬→↔∈⊆∪∩∅ℕℤℚℝΣπ≡"


THEMA = {"id": "standard", "dunkel": False}


HG = {"aktiv": False}                       # Welt-Hintergrundbild gerade sichtbar (→ helle Schrift)
_hg_cache = {}


def schrift_farbe():
    """Lesbare Textfarbe auf dem aktuellen Himmel-Thema."""
    return WEISS if HG["aktiv"] or THEMA["dunkel"] or THEMA["id"] in ("nacht", "weltraum", "retro", "weihnacht") else NAVY


def system_dunkel():
    """Dunkelmodus des Systems (nur im Browser abfragbar)."""
    if WEB:
        try:
            import platform as _pf
            return bool(_pf.window.matchMedia("(prefers-color-scheme: dark)").matches)
        except Exception:
            return False
    return False


def hg_bild(name):
    """Hintergrundbild assets/hg/<name>.jpg (gecacht) oder None."""
    if name not in _hg_cache:
        try:
            _hg_cache[name] = pygame.image.load(A("hg", name + ".jpg")).convert()
        except (pygame.error, FileNotFoundError):
            _hg_cache[name] = None
    return _hg_cache[name]


SAISON = ("weihnacht", "ostern")


def jubel_anim():
    """Jubel-Figur passend zum Saison-Thema."""
    return {"weihnacht": "droide_weihnacht_jubeln", "ostern": "droide_ostern_jubeln"}.get(THEMA["id"], "jubeln")


def hintergrund(s, welt_id, kamera):
    """Gemaltes Welt-Panorama mit Parallax (Tageslicht: je Welt; Saison-Themen: eigenes Bild). False, wenn es keins gibt."""
    if THEMA["id"] in SAISON:
        welt_id = THEMA["id"]
    elif THEMA["id"] != "standard":
        return False
    if welt_id not in _hg_cache:
        try:
            _hg_cache[welt_id] = pygame.image.load(A("hg", welt_id + ".jpg")).convert()
        except Exception:
            _hg_cache[welt_id] = None
    im = _hg_cache[welt_id]
    if im is None:
        return False
    bw = im.get_width()
    if not _hg_cache.get(welt_id + "_sp"):
        _hg_cache[welt_id + "_sp"] = pygame.transform.flip(im, True, False)   # gespiegelt: nahtlos kachelbar
    sp = _hg_cache[welt_id + "_sp"]
    x0 = -int(kamera * 0.25) % (2 * bw)
    for i in range(-1, W // bw + 3):
        x = i * bw - x0
        if x < W and x + bw > 0:
            s.blit(im if i % 2 == 0 else sp, (x, 0))
    return True


def himmel(s, farbe, versatz=0.0):
    HG["aktiv"] = False
    th = THEMA["id"]
    if THEMA["dunkel"] and th == "standard":             # Dunkelmodus der Menüs: Weltfarbe auf dunklem Grund
        oben, unten = (18, 22, 40), tuple(int(c * 0.35 + 20) for c in farbe)
        for y in range(0, H, 8):
            t = y / H
            pygame.draw.rect(s, tuple(int(oben[i] * (1 - t) + unten[i] * t) for i in range(3)), (0, y, W, 8))
        rnd = random.Random(7)
        f = tuple(int(c * 0.35 + 45) for c in farbe)
        for i in range(26):
            x = (rnd.uniform(0, W * 2) - versatz * 0.25) % (W + 200) - 100
            blit_txt(s, rnd.choice(SYMBOLE), rnd.randint(40, 110), (x, rnd.uniform(40, H * 0.75)), f, "text", "center")
        return
    if th == "nacht":
        oben, unten = (20, 24, 60), tuple(int(c * 0.3 + 40) for c in farbe)
    elif th == "weltraum":
        oben, unten = (4, 4, 16), (30, 16, 60)
    elif th == "retro":
        oben, unten = (0, 20, 0), (0, 45, 10)
    elif th == "weihnacht":
        oben, unten = (18, 28, 70), (70, 90, 150)
    elif th == "ostern":
        oben, unten = (150, 210, 245), (215, 245, 205)
    else:
        oben = tuple(min(255, int(c * 0.35 + 165)) for c in farbe)
        unten = tuple(min(255, int(c * 0.12 + 225)) for c in farbe)
    for y in range(0, H, 8):
        t = y / H
        pygame.draw.rect(s, tuple(int(oben[i] * (1 - t) + unten[i] * t) for i in range(3)), (0, y, W, 8))
    rnd = random.Random(7)
    f = tuple(max(0, int(c * 0.25 + 175)) for c in farbe)
    if th == "weltraum":
        for i in range(90):
            x = (rnd.uniform(0, W * 2) - versatz * 0.1) % W
            pygame.draw.circle(s, (230, 230, 255), (x, rnd.uniform(0, H)), rnd.choice([1, 1, 2]))
        f = (70, 60, 120)
    elif th == "nacht":
        f = (60, 70, 120)
    elif th == "retro":
        f = (0, 110, 40)
    elif th == "weihnacht":
        f = (90, 110, 170)
        for i in range(70):                              # Schneefall
            x = (rnd.uniform(0, W) + math.sin(time.time() * 0.8 + i) * 20) % W
            y = (rnd.uniform(0, H) + time.time() * rnd.uniform(25, 60)) % H
            pygame.draw.circle(s, (240, 245, 255), (int(x), int(y)), rnd.choice([2, 2, 3]))
    elif th == "ostern":
        f = (150, 200, 150)
    for i in range(26):
        x = (rnd.uniform(0, W * 2) - versatz * 0.25) % (W + 200) - 100
        y = rnd.uniform(40, H * 0.75)
        blit_txt(s, rnd.choice(SYMBOLE), rnd.randint(40, 110), (x, y), f, "text", "center")


# ---------------------------------------------------------------- Szenen
class Szene:
    musik = "menu"

    def __init__(self, app):
        self.app = app
        self.t = 0.0

    def update(self, dt):
        self.t += dt

    def zeichnen(self, s):
        pass


class Logo:
    """Schriftzug „The Droid Examiner“ (siehe logo_bauen.py): LEMMAs Kopf als O wiegt sich und blinzelt; Teile fallen einzeln ein."""
    _eins = None

    @classmethod
    def holen(cls):
        if cls._eins is None:
            cls._eins = cls()
        return cls._eins

    def __init__(self):
        with open(A("fig", "logo.json")) as f:
            d = json.load(f)
        self.w, self.h = d["groesse"]
        self.teile, self.cache = d["teile"], {}
        streifen = pygame.image.load(A("fig", "logo_teile.png")).convert_alpha()
        self.stuecke = [streifen.subsurface((t["sx"], 0, t["w"], t["h"])) for t in self.teile]
        self.k = next(i for i, t in enumerate(self.teile) if t["name"] == "kopf")
        self.ohne = pygame.image.load(A("fig", "logo.png")).convert_alpha()
        self.zeile = pygame.image.load(A("fig", "logo_zeile.png")).convert_alpha()
        self.koepfe = {"standard": self.blinzeln(self.stuecke[self.k], d["augen"])}
        for thema, augen in d["saison"].items():          # Weihnachtsmütze, Hasenohr
            self.koepfe[thema] = self.blinzeln(pygame.image.load(A("fig", f"logo_kopf_{thema}.png")).convert_alpha(), augen)

    @staticmethod
    def blinzeln(auf, augen):
        """Kopf mit offenen, halb und fast geschlossenen Augen (Augen flacher)."""
        augen, aus = pygame.Rect(augen), [auf]
        for rest in (0.5, 0.15):
            im = auf.copy()
            schlitz = pygame.transform.smoothscale(auf.subsurface(augen), (augen.w, max(2, int(augen.h * rest))))
            im.fill(auf.get_at(augen.topleft), augen)
            im.blit(schlitz, schlitz.get_rect(center=augen.center))
            aus.append(im)
        return aus

    def skaliert(self, name, im, f):
        key = (name, round(f, 3))
        if key not in self.cache:
            if len(self.cache) > 60:
                self.cache.clear()
            self.cache[key] = pygame.transform.smoothscale(im, (max(1, round(im.get_width() * f)), max(1, round(im.get_height() * f))))
        return self.cache[key]

    def kopf(self, s, x, y, f, t):
        """Kopf mit Mitte (x, y); blinzelt alle 3,7 s."""
        u = t % 3.7
        nr = 0 if u > 0.21 else (1, 2, 1)[min(2, int(u / 0.07))]
        im = pygame.transform.rotozoom(self.koepfe.get(THEMA["id"], self.koepfe["standard"])[nr], math.sin(t * 1.6) * 3, f)
        s.blit(im, im.get_rect(center=(x, y)))

    def zeichnen(self, s, mitte, breite, t, einfall=None, start=None):
        """einfall: Sekunden seit Beginn des Einfallens (None: steht fertig da); start: von dort fliegt der Kopf an seinen Platz."""
        f = breite / self.w
        x0, y0 = mitte[0] - breite / 2, mitte[1] - self.h * f / 2
        k = self.teile[self.k]
        kx, ky = x0 + (k["x"] + k["w"] / 2) * f, y0 + (k["y"] + k["h"] / 2) * f
        if einfall is None or einfall >= self.DAUER:
            s.blit(self.skaliert("ohne", self.ohne, f), (x0, y0))
            self.kopf(s, kx, ky, f, t)
            return
        for i, (d, im) in enumerate(zip(self.teile, self.stuecke)):
            if i == self.k:
                continue
            u = (einfall - i * 0.045) / 0.4
            if u <= 0:
                continue
            u = min(1, u)
            hoch = (1 - u) ** 2 * 420 - math.sin(u * math.pi) * 22 * u     # fällt von oben und federt kurz nach
            s.blit(self.skaliert(i, im, f), (x0 + d["x"] * f, y0 + d["y"] * f - hoch))
        u = min(1, einfall / 0.45)
        u = 1 - (1 - u) ** 3
        sx, sy = start or (kx, ky)
        self.kopf(s, sx + (kx - sx) * u, sy + (ky - sy) * u, f * (1 + 0.5 * (1 - u)), t)

    DAUER = 1.05


class Titel(Szene):
    def __init__(self, app):
        super().__init__(app)
        sp = app.sp
        zentr = W // 2
        nr = app.__dict__.get("titel_gast")                  # Lerngruppe abwechselnd: Start zufällig, dann reihum
        app.titel_gast = neuer_zufall().randrange(len(STUDIS)) if nr is None else (nr + 1) % len(STUDIS)
        self.gaeste = STUDIS[app.titel_gast], STUDIS[(app.titel_gast + len(STUDIS) // 2) % len(STUDIS)]    # rechts, links
        weiter = "Weiterspielen" if sp.d["sterne"] else "Los geht's!"
        bw = 200
        x0 = zentr - (5 * bw + 4 * 15) // 2
        self.knoepfe = [
            Knopf((zentr - 230, 360, 460, 100), weiter,
                  lambda: app.wechsel(Karte(app) if sp.d.get("tutorial") else Tutorial(app)), GRUEN, 42,
                  taste=(pygame.K_RETURN, pygame.K_SPACE)),
            Knopf((x0, 500, bw, 76), "Trainieren", lambda: app.wechsel(Menue(app, "trainieren")), (47, 111, 220), 30),
            Knopf((x0 + bw + 15, 500, bw, 76), "Erklärungen", lambda: app.wechsel(Erklaerungen(app)), (32, 150, 140), 28),
            Knopf((x0 + 2 * (bw + 15), 500, bw, 76), "Sammlung", lambda: app.wechsel(Sammlung(app)), (138, 79, 209), 30),
            Knopf((x0 + 3 * (bw + 15), 500, bw, 76), "Shop", lambda: app.wechsel(Shop(app)), GOLD, 30),
            Knopf((x0 + 4 * (bw + 15), 500, bw, 76), "Optionen", lambda: app.wechsel(Menue(app, "optionen")), GRAU, 30),
            Knopf((20, 20, 150, 50), "▶ Intro", lambda: app.wechsel(Studio(app, lambda: app.wechsel(Intro(app)))), NAVY, 22),
            Knopf((W // 2 - 95, 684, 190, 26), "Kontakt: davidsabel.de", lambda: oeffnen(HOMEPAGE), GRAU, 13),
        ]
        if spiel_geschafft(sp) and "gesamtsieg" not in sp.d["urkunden"]:   # Ziel schon früher erreicht: nachträglich
            sp.d["urkunden"]["gesamtsieg"] = time.strftime("%d.%m.%Y")
            sp.abzeichen("Spiel geschafft!")
            sp.sichern()
        if "gesamtsieg" in sp.d["urkunden"] or sp.d.get("god"):
            self.knoepfe.append(Knopf((W // 2 - 160, 610, 320, 60), "★ Siegerehrung ★", lambda: app.wechsel(Finale(app)),
                                      (190, 140, 20), 22))

    def ton(self):
        self.app.klang.umschalten()
        self.app.sp.d["ton"] = self.app.klang.an
        self.app.sp.sichern()
        self.knoepfe[-1].text = "Ton: an" if self.app.klang.an else "Ton: aus"

    def zeichnen(self, s):
        himmel(s, (47, 111, 220), self.t * 40)
        tafel = pygame.Surface((620, 108), pygame.SRCALPHA)        # halbtransparente helle Tafel: lesbar auf jedem Thema
        pygame.draw.rect(tafel, (250, 248, 240, 225), tafel.get_rect(), border_radius=22)
        s.blit(tafel, (W // 2 - 310, 246))
        Logo.holen().zeichnen(s, (W // 2, 124), 480, self.t)
        blit_txt(s, "Gamified Exam Training in Diskrete Strukturen", 22, (W // 2, 251), (47, 111, 220), "titel", "midtop")
        b = self.app.sp.bereitschaft()
        balken(s, pygame.Rect(W // 2 - 250, 283, 500, 32), b, f"Klausur-Bereitschaft: {round(b * 100)} %")
        zeile = f"Bits: {self.app.sp.d['bits']}"
        if "gesamtsieg" not in self.app.sp.d["urkunden"]:
            zeile += "  ·  Ziel: alle Level + Bosse, Bereitschaft über 50 %"
        blit_txt(s, zeile, 17, (W // 2, 323), NAVY, "fett", "midtop")
        self.tanz = max(0, getattr(self, "tanz", 0) - 1 / 60)
        for wer, x, t in zip(self.gaeste, (W // 2 + 400, W // 2 - 400), (self.t % 4, (self.t + 2) % 4)):
            ki = anim(f"{wer}_gruss").bild(t, 210, 8) if t < 2 else steh_bild(wer, 210)    # abwechselnd winken
            s.blit(ki, ki.get_rect(midbottom=(x, 470)))
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)
        if self.tanz:
            self.tanzeinlage(s)

    def tanzeinlage(self, s):
        """Konami-Code: Vollbild-Disco mit tanzendem Droiden."""
        t = self.t
        s.fill((12, 8, 30))
        for i in range(10):                              # Scheinwerferkegel
            c = pygame.Color(0)
            c.hsva = ((t * 120 + i * 36) % 360, 90, 90, 100)
            x = W * (i + 0.5) / 10 + math.sin(t * 2 + i) * 120
            pygame.draw.polygon(s, c, [(W // 2 + (i - 5) * 40, -10), (x - 90, H), (x + 90, H)])
        schleier = pygame.Surface((W, H), pygame.SRCALPHA)
        schleier.fill((12, 8, 30, 150))
        s.blit(schleier, (0, 0))
        n = 12                                            # Tanzfläche
        for i in range(n):
            for j in range(3):
                c = pygame.Color(0)
                c.hsva = ((i * 40 + j * 90 + int(t * 6) * 50) % 360, 80, 80 if (i + j + int(t * 4)) % 2 else 40, 100)
                pygame.draw.rect(s, c, (i * W / n, H - 150 + j * 50, W / n - 3, 47))
        pygame.draw.circle(s, (200, 200, 215), (W // 2, 70), 50)   # Discokugel
        for k in range(14):
            w_ = t * 2 + k * 0.45
            pygame.draw.circle(s, (255, 255, 255), (W // 2 + math.cos(w_) * 35, 70 + math.sin(w_ * 1.3) * 35), 4)
        # Choreografie: je 2,5 s ein Move (Figur, Titel, Bewegungsart)
        moves = [("moonwalk", "MOONWALK", "moon"), ("droide_tango", "TANGO", "tango"), ("breakdance", "BREAKDANCE", "boden"),
                 ("headbangen", "HEADBANGING", "wippen"), ("droide_disco70", "DISCO FEVER", "huepfen"),
                 ("tanzpaar_glitzer", "GLITZER-PAARTANZ", "tango"), ("tanzen", "FREESTYLE", "huepfen")]
        dauer = 2.5
        i = int(t / dauer) % len(moves)
        fig, name, art = moves[i]
        u = (t % dauer) / dauer
        h = 430
        x, y, spiegel, winkel = W // 2, H - 90, False, 0
        if art == "moon":                                # Blick nach rechts, gleitet nach links
            x = W // 2 + 300 - u * 600
        elif art == "tango":
            x = W // 2 + math.sin(u * math.pi * 2) * 260
            spiegel = u > 0.5
            winkel = math.sin(t * 3) * 6
        elif art == "boden":
            y = H - 80
            winkel = math.sin(t * 5) * 10
        elif art == "wippen":
            winkel = math.sin(t * 14) * 10
        else:
            y = H - 90 - abs(math.sin(t * 8)) * 60
            spiegel = int(t * 2) % 2 == 0
        im = anim(fig).bild(t, h, 10, spiegel)
        if winkel:
            im = pygame.transform.rotate(im, winkel)
        s.blit(im, im.get_rect(midbottom=(x, y)))
        crew = "studi_kim_breakdance" if art == "boden" else "kim"
        crew2 = "studi_ben_breakdance" if art == "boden" else "streber"
        for figur, xx, sp_ in ((crew, 150, False), (crew2, W - 150, True)):
            ki = anim(figur).bild(t + 0.4, 230, 8, sp_)
            s.blit(ki, ki.get_rect(midbottom=(xx, H - 110 - abs(math.sin(t * 8 + 1)) * 30)))
        blit_txt(s, name, 44, (W // 2, 200), GOLD, "titel", "midtop")
        rnd = random.Random(3)
        for k in range(70):                              # Konfetti
            c = pygame.Color(0)
            c.hsva = (rnd.randint(0, 359), 85, 100, 100)
            x = (rnd.uniform(0, W) + math.sin(t * 2 + k) * 30) % W
            y = (rnd.uniform(0, H) + t * rnd.uniform(120, 260)) % H
            pygame.draw.rect(s, c, (x, y, 8, 14))
        blit_txt(s, "DROID DANCE PARTY!", 64, (W // 2, 128), WEISS, "titel", "midtop")

    def steuer_text(self):
        return "Steuerung:\nWischen" if self.app.sp.d.get("steuerung", "wischen") == "wischen" else "Steuerung:\nKnöpfe"

    def steuer_um(self):
        sp = self.app.sp
        sp.d["steuerung"] = "knoepfe" if sp.d.get("steuerung", "wischen") == "wischen" else "wischen"
        sp.sichern()
        for k in self.knoepfe:
            if k.text.startswith("Steuerung"):
                k.text = self.steuer_text()

    def update(self, dt):
        super().update(dt)
        if getattr(self, "tanz_lief", False) and not self.tanz:
            self.app.klang.musik("menu")
        self.tanz_lief = bool(getattr(self, "tanz", 0))
        if getattr(self, "tanz", 0):                     # Tanzeinlage: Taste/Klick beendet sie
            if self.app.ein.tasten and not self.tanz_neu or self.app.ein.tipps:
                self.tanz = 0
                self.app.ein.tipps.clear() if hasattr(self.app.ein.tipps, "clear") else None
                return
            self.tanz_neu = False
        for k in self.knoepfe:
            if k.text.startswith("Ton:"):
                k.text = "Ton: an" if self.app.klang.an else "Ton: aus"
        konami_folge = ["hoch", "hoch", "runter", "runter", "links", "rechts", "links", "rechts"]
        pfeile = {pygame.K_UP: "hoch", pygame.K_DOWN: "runter", pygame.K_LEFT: "links", pygame.K_RIGHT: "rechts"}
        gesten = [pfeile.get(e.key, "?") for e in self.app.ein.tasten] + list(self.app.ein.wisch_neu)
        for g in gesten:
            self.konami = (getattr(self, "konami", []) + [g])[-8:]
            if self.konami == konami_folge:
                self.app.eier_meldung("Der Droide tanzt vor Freude!", "Konami")
                self.tanz = 18.0
                self.tanz_neu = True
                self.app.klang.musik("disco")
        for e in self.app.ein.tasten:                    # Desktop: den God-Mode-Code tippen schaltet God Mode um
            self.getippt = (getattr(self, "getippt", "") + (e.unicode or "").lower())[-7:]
            if ist_god_code(self.getippt):
                sp = self.app.sp
                sp.d["god"] = not sp.d.get("god", False)
                sp.sichern()
                self.app.klang.spiel("tor")
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)


def balken(s, r, anteil, text_, farbe=GRUEN):
    pygame.draw.rect(s, WEISS, r, border_radius=r.height // 2)
    if anteil > 0:
        pygame.draw.rect(s, farbe, (r.x, r.y, max(r.height, int(r.width * anteil)), r.height), border_radius=r.height // 2)
    pygame.draw.rect(s, NAVY, r, 3, border_radius=r.height // 2)
    blit_txt(s, text_, int(r.height * 0.6), r.center, NAVY, "fett", "center")


def sterne_zeichnen(s, mitte, n, groesse=22):
    for i in range(3):
        x = mitte[0] + (i - 1) * groesse * 2.1
        punkte = []
        for k in range(10):
            rr = groesse if k % 2 == 0 else groesse * 0.45
            w = -math.pi / 2 + k * math.pi / 5
            punkte.append((x + rr * math.cos(w), mitte[1] + rr * math.sin(w)))
        pygame.draw.polygon(s, GOLD if i < n else (210, 210, 215), punkte)
        pygame.draw.polygon(s, NAVY, punkte, 2)


class Karte(Szene):
    """Weltkarte: Reiter je Welt, Level-Kacheln mit Sternen, Boss am Ende."""

    def __init__(self, app, welt=None):
        super().__init__(app)
        sp = app.sp
        if welt is None:
            welt = 0
            if sp.d["zuletzt"]:
                for i, w in enumerate(welten.WELTEN):
                    if any(lv[0] == sp.d["zuletzt"] for lv in w["level"]):
                        welt = i
        self.welt = welt
        self.mentor = mentor_besuch(app, welten.WELTEN[welt]["id"])
        self.aufbauen()

    def aufbauen(self):
        app, sp = self.app, self.app.sp
        self.knoepfe = [Knopf((20, 20, 150, 60), "◀ Menü", lambda: app.wechsel(Titel(app)), GRAU, 24,
                              taste=(pygame.K_ESCAPE,))]
        n = len(welten.WELTEN)
        bw = (W - 260 - 8 * n) // n                     # rechts frei für den Ton-Knopf
        for i, w in enumerate(welten.WELTEN):
            ids = [lv[0] for lv in w["level"]] + ["BOSS_" + w["id"]]         # der Klausur-Boss zählt mit
            fertig = sum(1 for lid in ids if sp.d["sterne"].get(lid, 0) > 0)
            self.knoepfe.append(Knopf((185 + i * (bw + 8), 20, bw, 60), f"{w['name']}\n{fertig}/{len(ids)}",
                                      lambda i=i: self.reiter(i), w["farbe"] if i == self.welt else GRAU, 20))
        w = welten.WELTEN[self.welt]
        lv = w["level"] + [("BOSS_" + w["id"], "Klausur-Boss", None, None, None)]
        spalten = 4 if len(lv) > 6 else 3 if len(lv) > 3 else len(lv)
        kw, kh = min(330, (W - 80 - (spalten - 1) * 20) // spalten), 150
        x0 = (W - spalten * kw - (spalten - 1) * 20) // 2
        frei = True
        self.kacheln = []
        for j, (lid, name, *_r) in enumerate(lv):
            x, y = x0 + (j % spalten) * (kw + 20), 120 + (j // spalten) * (kh + 20)
            boss = lid.startswith("BOSS")
            if boss:
                frei = all(sp.d["sterne"].get(l[0], 0) > 0 for l in w["level"])
            st = sp.d["sterne"].get(lid, 0)
            frei = frei or sp.d.get("god", False)
            k = Knopf((x, y, kw, kh), ("☠ " if boss else "") + name + "\n ",
                      lambda lid=lid: app.wechsel(Merkzettel(app, lid)), (ROT if boss else w["farbe"]) if frei else GRAU,
                      28, aktiv=frei)
            self.knoepfe.append(k)
            self.kacheln.append((k, st, frei))
            frei = st > 0                              # nächstes Level frei, wenn dieses geschafft
        self.bereit = sp.bereitschaft([g for l in w["level"] for g in l[2]])

    def reiter(self, i):
        if i != self.welt:
            self.t_welt = self.t                       # die Person dieser Welt kommt neu herein
        neu = i != self.welt
        self.welt = i
        if neu:
            self.mentor = mentor_besuch(self.app, welten.WELTEN[i]["id"])
        self.aufbauen()

    def update(self, dt):
        super().update(dt)
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)

    def zeichnen(self, s):
        w = welten.WELTEN[self.welt]
        himmel(s, w["farbe"], self.t * 30)
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)
        for k, st, frei in self.kacheln:
            if frei:
                sterne_zeichnen(s, (k.rect.centerx, k.rect.bottom - 26), st, 16)
            else:
                blit_txt(s, "gesperrt", 22, (k.rect.centerx, k.rect.bottom - 34), WEISS, "fett", "midtop")
        balken(s, pygame.Rect(W // 2 - 260, H - 70, 520, 40), self.bereit,
               f"{w['name']}: {round(self.bereit * 100)} % sicher", w["farbe"])
        blit_txt(s, f"Bits: {self.app.sp.d['bits']}", 26, (W - 30, H - 62), schrift_farbe(), "fett", "topright")
        wer = self.mentor
        saetze = MENTOREN[w["id"]][wer]
        frei_links = max((k.rect.right for k, _, _ in self.kacheln if k.rect.bottom > H - 260), default=0)
        seit = self.t - getattr(self, "t_welt", 0.0)
        mentor_zeichnen(s, wer, saetze[int(seit / 8) % len(saetze)], (W - 30, H - 80), seit, herein=True, hops=seit % 8,
                        breite=max(200, min(330, W - 30 - 80 - 16 - frei_links)), groesse=17)


MENTOREN = {   # je Welt ein Zweierteam aus der Lerngruppe: begrüßt abwechselnd auf der Karte, tröstet und jubelt im Ergebnis
    "logik": {"kim": ["Wahrheitstafeln sind wie Songs: erst die Spalten, dann der Refrain!",
                      "Tipp: A → B ist nur falsch, wenn A wahr und B falsch ist."],
              "elif": ["Ein Satz, zwei Lesarten? Schreib ihn als Formel, dann ist Ruhe.",
                       "Beim Verneinen: aus ∀ wird ∃, aus ∃ wird ∀. Und die Aussage dahinter auch verneinen!"]},
    "mengen": {"mia": ["Ein Gegenbeispiel reicht, um ein Mengengesetz zu widerlegen!",
                       "Zeichne ein Venn-Diagramm – dann siehst du es sofort."],
               "mei": ["A = B zeigst du in zwei Schritten: erst A ⊆ B, dann B ⊆ A.",
                       "∈ oder ⊆? Frag dich: Ist es ein Element oder eine Teilmenge?"]},
    "relationen": {"sam": ["Reflexiv, symmetrisch, transitiv – ich prüfe immer alle drei der Reihe nach.",
                           "Im Skript steht ein schönes Beispiel dazu. Glaub mir, ich hab's gelesen."],
                   "robin": ["Äquivalenzklassen? Jedes Element liegt in genau einer. Das ist meine Probe!",
                             "Injektiv, surjektiv, bijektiv: Mal dir die Pfeile auf, dann siehst du es."]},
    "beweise": {"ben": ["Erst die IB. Dann der IS: IH hinschreiben und auch wirklich benutzen!",
                        "Ich probier immer erst kleine Beispiele aus. Dann seh ich das Muster."],
                "elif": ["Frag bei jedem Schritt: Warum gilt das? So finde ich jede Lücke.",
                         "Hast du die IH im IS wirklich benutzt? Wenn nicht, schau nochmal hin."]},
    "graphen": {"lea": ["Grade zählen! Bei einer Eulertour müssen alle gerade sein.",
                        "Ich zeichne jeden Graphen erst mal auf. Mit Bleistift."],
                "kofi": ["Summe aller Grade = 2 · Anzahl der Kanten. Damit prüfe ich alles!",
                         "Ob zwei Knoten verbunden sind? Such einfach einen Weg."]},
    "algebra": {"alex": ["Gruppentafel? Jede Zeile enthält jedes Element genau einmal. Hab ich gerade gelernt!",
                         "Neutral bleiben und invers denken – ich fang heute an. Wirklich."],
                "robin": ["Modulo ist wie eine Uhr: Nach der 12 geht's wieder von vorn los.",
                          "Inverses gefunden? Mach die Probe: Es muss das neutrale Element herauskommen."]},
}


def mentor_besuch(app, welt):
    """Wer begrüßt diesmal? Beim ersten Mal Zufall, danach wechselt sich das Team bei jedem Besuch ab."""
    d = app.__dict__.setdefault("mentoren", {})
    team = list(MENTOREN[welt])
    d[welt] = (d[welt] + 1) % len(team) if welt in d else neuer_zufall().randrange(len(team))
    return team[d[welt]]


def mentor_jetzt(app, welt):
    """Die Person, die auf der Karte zuletzt begrüßt hat, ist auch im Ergebnis dabei."""
    return list(MENTOREN[welt])[app.__dict__.get("mentoren", {}).get(welt, 0)]


MENTOR_TROST = {"kim": "Kein Ding – nächste Runde rockst du das!", "mia": "Fehler sind Gegenbeispiele zu „ich kann das nicht“!",
                "sam": "Lies kurz den Merkzettel, dann klappt's.", "ben": "Gleich nochmal – diesmal mit kleinem Beispiel!",
                "lea": "Durchatmen und neu ansetzen. Ohne abzusetzen!", "alex": "Ich hätte es auch nicht gewusst. Noch nicht!",
                "elif": "Nur eine Lücke – die schließt du beim nächsten Mal!", "robin": "Kurz durchatmen, dann findest du den Weg!",
                "kofi": "Zähl nochmal nach – Schritt für Schritt!", "mei": "Ein Fehler weniger beim nächsten Mal. Das ist auch eine Teilmenge!"}


def steh_bild(wer, hoehe):
    """Person aus der Lerngruppe ruhig stehend, zum Publikum gewandt."""
    return anim(f"{wer}_gruss").bild(0, hoehe, nr=0)


def dreh_bild(wer, hoehe, q, links):
    """Person dreht sich aus dem Laufen zum Publikum: q = 0 Seitenansicht, q = 1 von vorn (Bild wird schmal und wieder breit)."""
    a = anim(f"{wer}_laufen")
    im = a.bild(0, hoehe, flip=links, nr=a.steh_nr()) if q < 0.5 else steh_bild(wer, hoehe)
    schmal = 1 - 0.5 * math.sin(math.pi * min(1, max(0, q)))
    return pygame.transform.smoothscale(im, (max(1, round(im.get_width() * schmal)), im.get_height()))


def verbeugung(wer, hoehe, q):
    """Einmal verbeugen: q = 0 … 1 läuft durch die Bilder; None, wenn die Verbeugung vorbei ist oder es kein Bild gibt."""
    pose = f"{wer}_verbeugen"
    if not 0 <= q < 1 or pose not in Anim.META or THEMA["id"] in ("weihnacht", "ostern"):
        return None
    return anim(pose).bild(0, hoehe, nr=(1, 2, 3, 4, 4, 5, 6, 7)[int(q * 8)])      # unten kurz verharren


def jubel_bild(wer, hoehe, t, fps=8):
    """Person jubelt; bei Mei und Alex ist über dem Kopf Platz im Bogen, darum etwas größer."""
    if wer == "kim" and "kim_jubeln" not in Anim.META:                # bis es ein Jubelbild gibt: winken und hüpfen
        im = anim("kim_gruss").bild(t, hoehe, fps)
        hops = int(hoehe * 0.16 * abs(math.sin(t * 5)))
        voll = pygame.Surface((im.get_width(), im.get_height() + hops), pygame.SRCALPHA)
        voll.blit(im, (0, 0))
        return voll
    if THEMA["id"] not in ("weihnacht", "ostern") and wer in ("mei", "alex"):
        hoehe *= 1.08
    return anim(f"{wer}_jubeln").bild(t, hoehe, fps)


def mentor_zeichnen(s, wer, text_, unten_rechts, t, jubeln=False, namensfarbe=None, breite=330, groesse=19, herein=False, hops=None):
    """Figur aus der Lerngruppe mit Sprechblase links daneben. Alle bewegen sich gleich: stehen und leicht atmen,
    herein: erst von rechts ins Bild laufen; hops: Sekunden seit dem neuen Satz (kurzer Hüpfer)."""
    a = anim(f"{wer}_laufen")
    weg = max(0.0, 1 - t / 0.9) if herein else 0.0
    rechts, unten = unten_rechts
    if jubeln:
        im = jubel_bild(wer, 150, t)
    elif weg > 0:
        im = a.bild(t, 150, 11, flip=True)
    else:
        g = anim(f"{wer}_gruss")                                 # stehen; zu jedem neuen Satz zweimal winken
        seit = t - 0.9 if hops is None or t < 8 else hops
        im = g.bild(seit, 150, 8) if 0 <= seit < 2 else g.bild(0, 150, nr=0)
    r_ = im.get_rect(bottomright=(rechts + weg * 200, unten))
    s.blit(im, r_)
    if weg > 0:                                                  # spricht erst, wenn die Person da ist
        return
    r_ = im.get_rect(bottomright=unten_rechts)                   # Sprechblase hüpft und atmet nicht mit
    r_.height, r_.bottom = 150, unten_rechts[1]
    zeilen = umbrechen(text_, groesse, breite - 30, "fett")[:6]
    zh = int(groesse * 1.3)
    bl = pygame.Rect(0, 0, breite, 20 + len(zeilen) * zh)
    bl.bottomright = (r_.left - 6, r_.top + 70 + max(0, len(zeilen) - 3) * zh)     # lange Blase: tiefer neben die Figur
    pygame.draw.rect(s, WEISS, bl, border_radius=14)
    pygame.draw.rect(s, NAVY, bl, 2, border_radius=14)
    pygame.draw.polygon(s, WEISS, [(bl.right - 2, bl.bottom - 28), (bl.right + 16, bl.bottom - 10), (bl.right - 2, bl.bottom - 12)])
    blit_txt(s, CAMEO_NAMEN[wer], 15, (bl.left + 12, bl.top - 18), namensfarbe or schrift_farbe(), "fett")
    for i, z in enumerate(zeilen):
        blit_txt(s, z, groesse, (bl.left + 14, bl.top + 10 + i * zh), NAVY, "fett")


def level_info(lid):
    if lid == "TUT":
        return welten.WELTEN[0], ("TUT", "Tutorial", ["L0_junktor"],
                                 ["Lauf nach rechts, folge den Hinweisen und löse das Terminal.",
                                  "Hier kann nichts schiefgehen – probier alles aus!"], None)
    for w, lv in welten.alle_level():
        if lv[0] == lid:
            return w, lv
    w = next(w for w in welten.WELTEN if "BOSS_" + w["id"] == lid)
    gids = welten.boss_gids(w)
    return w, (lid, f"Klausur-Boss {w['name']}", gids,
               ["Hier kommen Aufgaben aus allen Kapiteln der Welt – auf Klausurniveau.",
                "Sechs Terminals, ein Ziel: Zeig, was du kannst!"], None)


class Erklaerung(Szene):
    """Erklär-Einheit: LEMMA an der Tafel, Zeilen erscheinen nacheinander, dazu eine animierte Skizze.
    Tippen / Leertaste / → = weiter, ← = zurück, Esc = zurück zum Merkzettel."""
    ZEILE_T = 1.8

    def __init__(self, app, schluessel, zurueck):
        super().__init__(app)
        self.titel, self.folien = erklaerungen.EINHEITEN[schluessel]
        self.zurueck = zurueck
        self.musik = None
        self.nr = 0
        self.t0 = 0.0
        self.knoepfe = [Knopf((20, 20, 150, 56), "✕ Zurück", zurueck, GRAU, 22, taste=(pygame.K_ESCAPE,)),
                        Knopf((W - 450, H - 90, 170, 66), "◀", self.zurueck_folie, GRAU, 34, taste=(pygame.K_LEFT,)),
                        Knopf((W - 260, H - 90, 230, 66), "Weiter ▶", self.weiter, GRUEN, 30,
                              taste=(pygame.K_RIGHT, pygame.K_SPACE, pygame.K_RETURN))]

    def sichtbar(self):
        return min(len(self.folien[self.nr][1]), 1 + int((self.t - self.t0) / self.ZEILE_T))

    def weiter(self):
        if self.sichtbar() < len(self.folien[self.nr][1]):
            self.t0 = self.t - self.ZEILE_T * len(self.folien[self.nr][1])     # alles zeigen
            return
        if self.nr + 1 >= len(self.folien):
            self.zurueck()
            return
        self.nr += 1
        self.t0 = self.t

    def zurueck_folie(self):
        if self.nr:
            self.nr -= 1
        self.t0 = self.t

    def update(self, dt):
        alt = self.sichtbar()
        super().update(dt)
        if self.sichtbar() > alt:
            self.app.klang.spiel("bit")
        e = self.app.ein
        if e.tipps and not any(k.rect.collidepoint(p) for k in self.knoepfe for p in e.tipps):
            self.weiter()
            e.tipps.clear()
        knoepfe_pruefen(self.knoepfe, e, self.app.klang)

    def zeichnen(self, s):
        s.fill((34, 52, 44))
        tafel = pygame.Rect(40, 90, W - 80, H - 200)
        pygame.draw.rect(s, (120, 80, 45), tafel.inflate(24, 24), border_radius=16)
        pygame.draw.rect(s, (40, 66, 54), tafel, border_radius=10)
        titel, zeilen, bild = self.folien[self.nr]
        blit_txt(s, f"ERKLÄRUNG · {self.titel}", 22, (W / 2, 22), GOLD, "fett", "midtop")
        blit_txt(s, titel, 38, (tafel.left + 30, tafel.top + 18), GOLD, "titel")
        kreide = (235, 240, 230)
        breit = tafel.width - 60 if not bild else int(tafel.width * 0.56)
        y = tafel.top + 80
        n = self.sichtbar()
        px_folie = 26                                    # eine Schriftgröße je Folie; höchstens zwei Zeilen je Punkt
        while px_folie > 20 and any(len(umbrechen(z, px_folie, breit)) > 2 for z in zeilen):
            px_folie -= 1
        for i, z in enumerate(zeilen[:n]):
            neu = i == n - 1 and self.t - self.t0 - i * self.ZEILE_T < 0.6
            z = T(z)
            z = z.__class__(re.sub(r" ([=≥≤→∘+−·≡↔⊆∈<≠\\\\]) ", "\u00a0\\1\u00a0", z))      # Formeln nicht auseinanderreißen
            y += textblock(s, z, px_folie, pygame.Rect(tafel.left + 30, y, breit, 200), GOLD if neu else kreide) + 12
        if bild:
            r_ = pygame.Rect(tafel.left + breit + 50, tafel.top + 70, tafel.right - breit - 90 - tafel.left, tafel.height - 150)
            u = (self.t - self.t0) / max(1.0, self.ZEILE_T * len(zeilen))
            ErklaerBild.zeichnen(s, bild, r_, self.t - self.t0, min(1.0, u), kreide)
        im = anim("tafel").bild(self.t, 150, 6)
        s.blit(im, im.get_rect(bottomleft=(tafel.left + 10, H - 4)))
        for i in range(len(self.folien)):
            pygame.draw.circle(s, GOLD if i == self.nr else (90, 110, 100), (int(W / 2 - 60 + i * 26), H - 50), 8)
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


class Erklaerungen(Szene):
    """Übersicht: alle Erklärungen nach Welten sortiert. Wer etwas nachschlagen will, findet es hier direkt."""

    def __init__(self, app):
        super().__init__(app)
        self.musik = "menu"
        self.knoepfe = [Knopf((20, 20, 150, 56), "◀ Menü", lambda: app.wechsel(Titel(app)), GRAU, 24, taste=(pygame.K_ESCAPE,))]
        self.koepfe = []
        b = (W - 40 - 5 * 14) / 6
        for i, w in enumerate(welten.WELTEN):
            x = 20 + i * (b + 14)
            self.koepfe.append((w["name"], w["farbe"], pygame.Rect(x, 100, b, 590)))
            for k, key in enumerate(erklaerungen.THEMEN[w["id"]]):
                self.knoepfe.append(Knopf((x + 8, 152 + k * 67, b - 16, 60), erklaerungen.KURZ.get(key, erklaerungen.EINHEITEN[key][0]),
                                          lambda key=key: app.wechsel(Erklaerung(app, key, lambda: app.wechsel(Erklaerungen(app)))),
                                          w["farbe"], 20))

    def update(self, dt):
        super().update(dt)
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)

    def zeichnen(self, s):
        himmel(s, (47, 111, 220), self.t * 20)
        blit_txt(s, "Erklärungen", 44, (W // 2, 22), NAVY, "titel", "midtop")
        for name, farbe, r in self.koepfe:
            pygame.draw.rect(s, (250, 248, 240), r, border_radius=18)
            pygame.draw.rect(s, farbe, r, 3, border_radius=18)
            blit_txt(s, name, passender_text(name, 26, r.width - 16, "titel"), (r.centerx, r.top + 28), farbe, "titel", "center")
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


RECHNUNGEN = {   # (Zeile, Hinweis darunter, Haken ja/nein/keiner): erscheinen nacheinander
    "r_detektiv": [("Ben: „Mia war es nicht.“", "¬B → ¬M", None), ("Kofi: „Ben war es nicht.“", "¬K → ¬B", None), ("B = w?", "dann hätte Kofi gelogen", False),
                   ("M = w?", "dann hätte Ben gelogen", False), ("K = w", "passt zu allem: Kofi war es", True)],
    "r_intervall": [("3 ∈ [1, 3]", "eckig: Rand gehört dazu", True), ("3 ∈ [1, 3)", "rund: Rand gehört nicht dazu", False),
                    ("1 ∈ (1, 3]", "", False), ("2,5 ∈ (1, 3)", "alle reellen Zahlen dazwischen", True)],
    "r_disjunkt": [("{1, 2, 3} und {4, 5, 6}", "Schnitt ist ∅: disjunkt", True), ("{1, 2, 3} und {3, 4}", "3 liegt in beiden", False),
                   ("A \\ B und B", "immer disjunkt", True)],
    "r_abschluss": [("R = {(1, 2), (2, 3), (3, 4)}", "", None), ("(1, 2), (2, 3): ergänze (1, 3)", "", None), ("(2, 3), (3, 4): ergänze (2, 4)", "", None),
                    ("(1, 3), (3, 4): ergänze (1, 4)", "hier war (1, 3) selbst neu", None), ("R⁺ hat 6 Paare", "jetzt fehlt nichts mehr", True)],
    "r_umkehr": [("f(x) = 2x + 1", "", None), ("y = 2x + 1", "", None), ("x = (y − 1) / 2", "nach x auflösen", None),
                 ("f⁻¹(x) = (x − 1) / 2", "x und y vertauschen", None), ("f(3) = 7 und f⁻¹(7) = 3", "Probe", True)],
    "r_start": [("2ⁿ > n²", "", None), ("n = 2: 4 > 4", "", False), ("n = 3: 8 > 9", "", False), ("n = 4: 16 > 16", "", False),
                ("n = 5: 32 > 25", "Startwert n₀ = 5", True)],
    "r_matrix": [("      1 2 3", "", None), ("1    0 1 1", "Grad 2", None), ("2    1 0 0", "Grad 1", None), ("3    1 0 0", "Grad 1", None),
                 ("E = {{1, 2}, {1, 3}}", "4 Einsen, also 2 Kanten", True)],
    "r_farben": [("C₄: 2 Farben", "bipartit", None), ("C₅: 3 Farben", "ungerader Kreis", None), ("K₄: 4 Farben", "jeder ist mit jedem benachbart", None)],
    "r_minus": [("(5 − 3) − 1 = 1", "", None), ("5 − (3 − 1) = 3", "also nicht assoziativ", False), ("5 − 3 = 2", "", None),
                ("3 − 5 = −2", "also nicht kommutativ", False)],
    "r_handschlag": [("3 + 3 + 2 + 2 + 2 = 12", "gerade: 6 Kanten", True), ("3 + 2 + 2 + 2 = 9", "ungerade: unmöglich", False)],
    "r_satz": [("R: Es regnet.", "", None), ("S: Ich nehme den Schirm.", "", None), ("„Wenn R, dann S“", "R → S", None),
               ("„S nur dann, wenn R“", "S → R", None), ("„R, aber nicht S“", "R ∧ ¬S", None), ("„Weder R noch S“", "¬R ∧ ¬S", None)],
    "r_demorgan": [("¬(A ∧ B)", "Das ¬ wandert in die Klammer …", None), ("¬A ∨ ¬B", "… und aus ∧ wird ∨.", None),
                   ("¬(A → B)", "erst den Pfeil auflösen", None), ("¬(¬A ∨ B)", "dann De Morgan", None), ("A ∧ ¬B", "fertig", True)],
    "r_vereinfachen": [("¬(B → A) ∨ (A ∧ B)", "", None), ("≡ ¬(¬B ∨ A) ∨ (A ∧ B)", "Pfeil auflösen", None),
                       ("≡ (B ∧ ¬A) ∨ (A ∧ B)", "De Morgan, doppelte Negation", None), ("≡ B ∧ (¬A ∨ A)", "B ausklammern", None),
                       ("≡ B", "¬A ∨ A ist immer w", True)],
    "r_quantor": [("¬ ∀x: ∃y: x < y", "", None), ("≡ ∃x: ¬ ∃y: x < y", "aus ∀ wird ∃", None), ("≡ ∃x: ∀y: ¬(x < y)", "aus ∃ wird ∀", None),
                  ("≡ ∃x: ∀y: x ≥ y", "die Aussage verneinen", True)],
    "r_element": [("M = {1, {2}}", "", None), ("1 ∈ M", "", True), ("2 ∈ M", "in M liegt nur {2}", False), ("{2} ∈ M", "", True),
                  ("{1} ⊆ M", "denn 1 ∈ M", True), ("{2} ⊆ M", "denn 2 ∉ M", False), ("∅ ⊆ M", "gilt immer", True)],
    "r_schreibweise": [("{x ∈ ℕ | x < 5}", "= {1, 2, 3, 4}", None), ("{x ∈ ℤ | x > 0}", "= ℕ", None), ("{2x | x ∈ ℕ}", "= {2, 4, 6, 8, …}", None),
                       ("{x² | x ∈ ℕ, x < 4}", "= {1, 4, 9}", None), ("P({a, b})", "= {∅, {a}, {b}, {a, b}}", None)],
    "r_potenz": [("3⁵ mod 7 = ?", "", None), ("3² = 9 ≡ 2", "Rest nehmen", None), ("3⁴ = (3²)² ≡ 2² = 4", "quadrieren", None),
                 ("3⁵ = 3⁴ · 3 ≡ 4 · 3 = 12 ≡ 5", "zusammensetzen", True)],
    "r_stern": [("ℤ₈* = {1, 3, 5, 7}", "alle mit ggT(x, 8) = 1", None), ("3 · 3 = 9 ≡ 1", "3 ist sein eigenes Inverses", True),
                ("ℤ₇*: 3 · 5 = 15 ≡ 1", "5 ist das Inverse von 3", True), ("2 in ℤ₈?", "ggT(2, 8) = 2: kein Inverses", False)],
}


BEWEISGERUESTE = {   # (Art, Zeile) von oben nach unten: A = Anfang, E = Ende, V = vorwärts, R = rückwärts, K = verknoten
    "g_direkt": [("A", "Seien a und b gerade."), ("V", "Dann ist a = 2k und b = 2m."), ("K", "a + b = 2k + 2m = 2 · (k + m)"),
                 ("R", "Damit ist a + b = 2 · (ganze Zahl)."), ("E", "Also ist a + b gerade.")],
    "g_kontra": [("A", "Sei n gerade."), ("V", "Dann ist n = 2k."), ("K", "n² = (2k)² = 4k² = 2 · (2k²)"),
                 ("R", "Damit ist n² = 2 · (ganze Zahl)."), ("E", "Also ist n² gerade.")],
    "g_wider": [("A", "Angenommen, N ist die größte natürliche Zahl."), ("V", "Dann ist auch N + 1 eine natürliche Zahl."),
                ("K", "Aber N + 1 > N. Das passt nicht zur Annahme!"), ("E", "Widerspruch. Also gibt es keine größte natürliche Zahl.")],
    "g_faelle": [("A", "Sei n ∈ ℤ. Es ist n² + n = n(n + 1)."), ("K", "Fall 1: n gerade. Dann ist n(n + 1) gerade."),
                 ("K", "Fall 2: n ungerade. Dann ist n + 1 gerade, also auch n(n + 1)."), ("E", "In beiden Fällen ist n² + n gerade.")],
    "g_induktion": [("A", "IB: A(1) gilt, denn …"), ("V", "IS: Sei n ∈ ℕ. IH: A(n) gilt."), ("K", "A(n + 1) umformen, bis A(n) darin steckt. Dann die IH einsetzen!"),
                    ("E", "Also gilt A(n + 1).")],
    "g_muster": [("A", "Sei x ∼ y und y ∼ z."), ("V", "Definition von ∼ einsetzen"), ("K", "verknoten!"),
                 ("R", "Definition von ∼ einsetzen"), ("E", "Dann gilt auch x ∼ z.")],
    "g_teilmenge": [("A", "Sei x ∈ A \\ (B ∪ C)."), ("V", "Dann ist x ∈ A und x ∉ B ∪ C."), ("K", "x ∉ B ∪ C heißt: x ∉ B und x ∉ C."),
                    ("R", "Damit ist x ∈ A und x ∉ B."), ("E", "Also x ∈ A \\ B.")],
    "g_k33": [("A", "Angenommen, K₃,₃ ist planar. Es ist n = 6 und m = 9."), ("V", "Polyederformel: g = 9 − 6 + 2 = 5"),
              ("K", "4g ≤ 2m = 18, also g ≤ 4. Das passt nicht zu g = 5!"), ("E", "Widerspruch. Also ist K₃,₃ nicht planar.")],
    "g_reflexiv": [("A", "Sei x ∈ ℤ."), ("K", "x − x = 0 = 3 · 0"), ("R", "Damit ist x − x = 3 · (ganze Zahl)."), ("E", "Dann gilt x ≡₃ x.")],
    "g_symmetrisch": [("A", "Seien x, y ∈ ℤ mit x ≡₃ y."), ("V", "Dann ist x − y = 3k."), ("K", "y − x = −(x − y) = −3k = 3 · (−k)"),
                      ("R", "Damit ist y − x = 3 · (ganze Zahl)."), ("E", "Dann gilt auch y ≡₃ x.")],
    "g_transitiv": [("A", "Seien x, y, z ∈ ℤ mit x ≡₃ y und y ≡₃ z."), ("V", "Dann ist x − y = 3k und y − z = 3m."),
                    ("K", "x − z = (x − y) + (y − z) = 3k + 3m = 3 · (k + m)"), ("R", "Damit ist x − z = 3 · (ganze Zahl)."), ("E", "Dann gilt auch x ≡₃ z.")],
    "g_injektiv": [("A", "Seien x₁, x₂ ∈ ℝ mit f(x₁) = f(x₂)."), ("V", "Dann ist 2x₁ + 3 = 2x₂ + 3."), ("K", "Auf beiden Seiten − 3, dann : 2"),
                   ("E", "Also x₁ = x₂.")],
    "g_surjektiv": [("A", "Sei y ∈ ℝ beliebig."), ("K", "Wähle x = (y − 3)/2."), ("R", "f(x) = 2 · (y − 3)/2 + 3 = y − 3 + 3"),
                    ("E", "Also f(x) = y.")],
}


class ErklaerBild:
    """Kleine animierte Kreideskizzen für die Erklär-Einheiten (t = Sekunden seit Folienstart, u = Fortschritt 0..1)."""

    @staticmethod
    def zeichnen(s, art, r, t, u, kreide):
        f = getattr(ErklaerBild, art, None)
        if art in BEWEISGERUESTE:
            ErklaerBild._geruest(s, r, t, kreide, BEWEISGERUESTE[art])
        elif art in RECHNUNGEN:
            ErklaerBild._rechnung(s, r, t, kreide, RECHNUNGEN[art])
        elif f:
            f(s, r, t, u, kreide)

    @staticmethod
    def domino(s, r, t, u, kreide):
        n = 7
        bw = r.width / (n + 0.5)
        h_ = bw * 1.25
        y = r.centery + 60
        for i in range(n):
            start = 1.5 + i * 0.4
            ziel = math.degrees(math.asin(min(1.0, bw / h_ * 0.95))) if i < n - 1 else 80
            w_ = 0 if t < start else min(ziel, (t - start) * 240)
            x = r.left + (i + 0.3) * bw
            ww = math.radians(w_)
            ecken = [(0, 0), (16, 0), (16, -h_), (0, -h_)]
            pts = [(x + cx * math.cos(ww) - cy * math.sin(ww), y + cx * math.sin(ww) + cy * math.cos(ww)) for cx, cy in ecken]
            pygame.draw.polygon(s, (230, 230, 220), pts)
            pygame.draw.polygon(s, (60, 60, 60), pts, 2)
            blit_txt(s, str(i + 1) if i < n - 1 else "…", 18, (x + 8, y + 18), kreide, "fett", "center")
        pygame.draw.line(s, kreide, (r.left, y + 2), (r.right, y + 2), 3)
        blit_txt(s, "A(n):", 18, (r.left, y + 40), kreide, "fett")
        if t < 1.5:
            blit_txt(s, "IB: anstoßen!", 22, (r.left + 60, y - h_ - 30), GOLD, "fett", "center")

    @staticmethod
    def summe(s, r, t, u, kreide):
        n = 1 + int(t / 1.2) % 6
        c = min(34, r.width // 8)
        for i in range(n):                     # Treppe 1+2+…+n und Spiegelbild = Rechteck n×(n+1)
            for j in range(i + 1):
                pygame.draw.rect(s, (80, 160, 230), (r.left + j * c, r.top + 40 + (n - 1 - i) * c + 200 - n * c, c - 3, c - 3))
            for j in range(i + 1, n + 1):
                pygame.draw.rect(s, (90, 90, 110), (r.left + j * c, r.top + 40 + (n - 1 - i) * c + 200 - n * c, c - 3, c - 3), 2)
        blit_txt(s, f"n = {n}:  {n}·{n + 1}/2 = {n * (n + 1) // 2}", 24, (r.left, r.top + 280), GOLD, "fett")

    @staticmethod
    def schubfach(s, r, t, u, kreide):
        k = 4
        n = min(13, int(t / 0.55))
        bw = r.width / k - 14
        fuell = [0] * k
        for i in range(n):
            fuell[i % k] += 1
        for i in range(k):
            x = r.left + i * (bw + 14)
            voll = fuell[i] >= 4
            pygame.draw.rect(s, (200, 80, 80) if voll else (150, 105, 60), (x, r.bottom - 160, bw, 140), border_radius=8)
            for j in range(fuell[i]):
                pygame.draw.rect(s, [(230, 70, 90), (70, 140, 230), (80, 190, 100), (240, 150, 40)][j % 4],
                                 (x + 10 + (j % 2) * (bw / 2 - 6), r.bottom - 50 - (j // 2) * 44, bw / 2 - 20, 36), border_radius=6)
            blit_txt(s, str(fuell[i]), 28, (x + bw / 2, r.bottom - 190), GOLD if voll else kreide, "titel", "center")
        blit_txt(s, f"{n} Socken, {k} Kisten", 24, (r.left, r.top), kreide, "fett")

    @staticmethod
    def venn2(s, r, t, u, kreide):
        ErklaerBild._venn(s, r, t, kreide, 2)

    @staticmethod
    def venn3(s, r, t, u, kreide):
        ErklaerBild._venn(s, r, t, kreide, 3)

    @staticmethod
    def _venn(s, r, t, kreide, n):
        cx, cy, rr = r.centerx, r.centery, min(r.width, r.height) * 0.26
        mitte = [(cx - rr * 0.55, cy - rr * 0.3), (cx + rr * 0.55, cy - rr * 0.3), (cx, cy + rr * 0.6)][:n]
        farben = [(230, 90, 90), (90, 150, 240), (100, 200, 110)]
        flaeche = pygame.Surface(s.get_size(), pygame.SRCALPHA)
        schritt = int(t / 1.6)
        for i, m in enumerate(mitte):
            if schritt >= i:
                pygame.draw.circle(flaeche, farben[i] + (70,), (int(m[0]), int(m[1])), int(rr))
        s.blit(flaeche, (0, 0))
        for i, m in enumerate(mitte):
            pygame.draw.circle(s, kreide, (int(m[0]), int(m[1])), int(rr), 3)
            w_ = [math.radians(225), math.radians(315), math.radians(20)][i]
            blit_txt(s, "ABC"[i], 30, (m[0] + math.cos(w_) * (rr + 18), m[1] + math.sin(w_) * (rr + 18)), farben[i], "titel", "center")
        if schritt >= n:
            blit_txt(s, "doppelt!" if n == 2 else "3× gezählt", 20, (cx, cy - (0 if n == 2 else -rr * 0.05)), GOLD, "fett", "center")

    @staticmethod
    def baum(s, r, t, u, kreide):
        farben = [(230, 70, 90), (70, 140, 230), (80, 190, 100)]
        wurzel = (r.left + 20, r.centery)
        pygame.draw.circle(s, kreide, wurzel, 8)
        k = 0
        for i in range(3):
            p = (r.left + r.width * 0.4, r.top + 40 + i * (r.height - 80) / 2.4)
            if t > 0.5 + i * 0.4:
                pygame.draw.line(s, farben[i], wurzel, p, 4)
                pygame.draw.circle(s, farben[i], (int(p[0]), int(p[1])), 14)
            for j in range(2):
                q = (r.left + r.width * 0.8, p[1] - 30 + j * 60)
                if t > 2 + k * 0.3:
                    pygame.draw.line(s, kreide, p, q, 3)
                    blit_txt(s, ["64 GB", "128 GB"][j], 18, (q[0] + 8, q[1]), kreide, "fett", "midleft")
                k += 1
        if t > 4:
            blit_txt(s, "3 · 2 = 6 Blätter", 26, (r.left, r.bottom - 30), GOLD, "fett")

    @staticmethod
    def gatter(s, r, t, u, kreide):
        """Und, Oder, Nicht untereinander; die Eingänge schalten langsam durch alle Belegungen."""
        k = int(t / 1.6) % 4
        x1, x2 = k // 2 == 1, k % 2 == 1
        for i, (art, aus) in enumerate((("and", x1 and x2), ("or", x1 or x2), ("not", not x1))):
            y = r.top + 60 + i * 130
            ein = [(x1, y - 16), (x2, y + 16)] if art != "not" else [(x1, y)]
            for an, yy in ein:
                pygame.draw.line(s, GOLD if an else (130, 150, 140), (r.left + 44, yy), (r.left + 130, yy), 5)
                blit_txt(s, WF(an), 26, (r.left + 22, yy), GOLD if an else kreide, "fett", "center")
            pygame.draw.line(s, GOLD if aus else (130, 150, 140), (r.left + 190, y), (r.left + 290, y), 5)
            gatter_zeichnen(s, (r.left + 160, y), art, t)
            pygame.draw.circle(s, (255, 222, 70) if aus else (90, 110, 100), (r.left + 312, y), 22)
            blit_txt(s, WF(aus), 24, (r.left + 312, y), NAVY if aus else kreide, "fett", "center")

    @staticmethod
    def wahrheit(s, r, t, u, kreide):
        zeilen = [(1, 1), (1, 0), (0, 1), (0, 0)]
        c = min(90, r.width // 4)
        kopf = ["A", "B", "A → B"]
        for j, k in enumerate(kopf):
            blit_txt(s, k, 26, (r.left + j * c * 1.2 + c / 2, r.top + 20), GOLD, "fett", "center")
        pygame.draw.line(s, kreide, (r.left, r.top + 44), (r.left + 3.6 * c, r.top + 44), 3)
        for i, (a, b) in enumerate(zeilen):
            y = r.top + 80 + i * 56
            for j, v in enumerate((a, b, int((not a) or b))):
                if j < 2 or t > 1.5 + i * 0.8:
                    farbe = (255, 120, 120) if j == 2 and not v else kreide
                    blit_txt(s, "w" if v else "f", 30, (r.left + j * c * 1.2 + c / 2, y), farbe, "titel", "center")

    @staticmethod
    def _geruest(s, r, t, kreide, zeilen):
        """Beweis bauen: erst Anfang (blau) und Ende (grün), dann von beiden Seiten zur Mitte und dort verknoten (gold)."""
        blau, gruen = (130, 185, 255), (130, 220, 150)
        farben = {"A": blau, "V": blau, "E": gruen, "R": gruen, "K": GOLD}
        reihe = sorted(range(len(zeilen)), key=lambda i: "AEVRK".index(zeilen[i][0]))     # Reihenfolge des Erscheinens
        takt, px = 1.9, 22
        breit = r.width - 34
        zeilen = [(a, T(z)) for a, z in zeilen]
        zeilen = [(a, z.__class__(re.sub(r" ([+−·∈≡∼≤]) ", "\u00a0\\1\u00a0", re.sub(r" = ", " =\u00a0", z)).replace("(ganze Zahl)", "(ganze\u00a0Zahl)")))
                  for a, z in zeilen]
        while px > 15 and any(len(umbrechen(z, px, breit - 16)) > 2 or any(font(px).size(q)[0] > breit - 16 for q in umbrechen(z, px, breit - 16))
                              for _, z in zeilen):
            px -= 1
        hoch = [len(zeilen_fuer(z, px, breit - 16)) * int(px * 1.35) + 14 for _, z in zeilen]
        platz = max(8, (r.height + 20 - sum(hoch)) / (len(zeilen) - 1))
        platz = min(platz, 30)
        ys, y = [], r.top
        for h_ in hoch:
            ys.append(y)
            y += h_ + platz
        knoten = [i for i, z in enumerate(zeilen) if z[0] == "K"]
        da = {i for n, i in enumerate(reihe) if t >= n * takt}
        x = r.left + 12
        for i in range(len(zeilen) - 1):                            # der Faden am Rand
            if i in da and i + 1 in da:
                fertig = len(da) == len(zeilen)
                pygame.draw.line(s, GOLD if fertig else farben[zeilen[i][0]], (x, ys[i] + hoch[i] / 2), (x, ys[i + 1] + hoch[i + 1] / 2), 4)
        for i, (art, z) in enumerate(zeilen):
            if i not in da:
                continue
            f = farben[art]
            neu = t - reihe.index(i) * takt < 0.6
            k = pygame.Rect(r.left + 34, ys[i], breit, hoch[i])
            if art in "AEK":
                pygame.draw.rect(s, f, k, 4 if neu else 2, border_radius=10)
            textblock(s, z, px, pygame.Rect(k.left + 10, k.top + 6, breit - 16, hoch[i]), f if art != "K" else GOLD)
            pygame.draw.circle(s, f, (x, ys[i] + hoch[i] / 2), 11 if art == "K" else 7)
            if art == "K":
                pygame.draw.circle(s, (40, 66, 54), (x, ys[i] + hoch[i] / 2), 5)
        if len(da) >= 2 and not any(i in da for i in knoten):         # Lücke: hier fehlt noch etwas
            oben = max(i for i in da if i < knoten[0])
            unten = min(i for i in da if i > knoten[-1])
            m = (ys[oben] + hoch[oben] + ys[unten]) / 2
            blit_txt(s, "…  Lücke  …", 22 + int(2 * math.sin(t * 5)), (r.centerx + 17, m), (240, 150, 130), "fett", "center")

    @staticmethod
    def zeichen(s, r, t, u, kreide):
        """Summen- und Produktzeichen in groß; i läuft von 1 bis 5."""
        i = min(5, 1 + int(t / 1.1) % 7)
        g = 32 if r.width > 400 else 25
        for k, (z, op, start) in enumerate((("Σ", "+", 0), ("Π", "·", 1))):
            y = r.top + 85 + k * 180
            blit_txt(s, "5", 24, (r.left + 40, y - 50), kreide, "fett", "center")
            blit_txt(s, z, 66, (r.left + 40, y), GOLD, "text", "center")
            blit_txt(s, f"i = {i}", 24, (r.left + 40, y + 52), (130, 185, 255), "fett", "center")
            blit_txt(s, "i  =", g, (r.left + 82, y), kreide, "fett", "midleft")
            x, wert = r.left + 160, start
            for j in range(1, i + 1):
                wert = wert + j if op == "+" else wert * j
                x = blit_txt(s, str(j), g, (x, y), (130, 185, 255) if j == i else kreide, "fett", "midleft").right + 8
                if j < i:
                    x = blit_txt(s, op, g, (x, y), kreide, "fett", "midleft").right + 8
            if i == 5:
                blit_txt(s, f"=  {wert}", g, (r.left + 160, y + 46), GOLD, "fett", "midleft")

    @staticmethod
    def abbildung(s, r, t, u, kreide):
        """Pfeildiagramm, vier Beispiele nacheinander (wie auf der Folie): Was ist injektiv, was surjektiv?"""
        faelle = [(4, 4, (0, 0, 1, 3)), (4, 3, (0, 1, 1, 2)), (3, 4, (0, 2, 3)), (4, 4, (1, 0, 3, 2))]
        nr = int(t / 3.2) % 4
        v = t - int(t / 3.2) * 3.2
        m, n, f = faelle[nr]
        xl, xr, y0, ab = r.left + r.width * 0.2, r.left + r.width * 0.8, r.top + 64, 48
        for x, name in ((xl, "M"), (xr, "N")):
            blit_txt(s, name, 28, (x, r.top + 14), GOLD, "titel", "center")
            pygame.draw.ellipse(s, kreide, (x - 48, r.top + 34, 96, 206), 2)
        for i, j in enumerate(f):
            q = min(1, max(0, (v - i * 0.25) / 0.4))
            if q:
                a, b = (xl, y0 + i * ab), (xr - 14, y0 + j * ab)
                e = (a[0] + (b[0] - a[0]) * q, a[1] + (b[1] - a[1]) * q)
                pygame.draw.line(s, (130, 185, 255), a, e, 3)
                if q == 1:
                    w_ = math.atan2(b[1] - a[1], b[0] - a[0])
                    pygame.draw.polygon(s, (130, 185, 255), [b, (b[0] - 14 * math.cos(w_ - 0.4), b[1] - 14 * math.sin(w_ - 0.4)),
                                                             (b[0] - 14 * math.cos(w_ + 0.4), b[1] - 14 * math.sin(w_ + 0.4))])
        fertig = v > 1.5
        for i in range(m):
            pygame.draw.circle(s, kreide, (xl, y0 + i * ab), 8)
        for j in range(n):
            mal = f.count(j)
            farbe = kreide if not fertig or mal == 1 else (240, 110, 100) if mal == 0 else GOLD
            pygame.draw.circle(s, farbe, (xr, y0 + j * ab), 8 if not fertig or mal == 1 else 11, 0 if mal or not fertig else 3)
            if fertig and mal != 1:
                blit_txt(s, "leer" if not mal else "doppelt", 18, (xr + 18, y0 + j * ab), farbe, "fett", "midleft")
        if fertig:
            inj, sur = len(set(f)) == m, len(set(f)) == n
            for k, (name, gut) in enumerate((("injektiv", inj), ("surjektiv", sur), ("bijektiv", inj and sur))):
                haken_zeichnen(s, (r.left + r.width * 0.28, r.top + 270 + k * 36), 10, gut)
                blit_txt(s, name, 24, (r.left + r.width * 0.28 + 24, r.top + 270 + k * 36), kreide, "fett", "midleft")

    @staticmethod
    def parabel(s, r, t, u, kreide):
        """f(x) = x²: Höhe 4 wird zweimal getroffen, Höhe −1 nie."""
        ex, ey = r.width / 6.4, 44
        o = (r.centerx, r.top + 262)
        ort = lambda x, y: (o[0] + x * ex, o[1] - y * ey)
        pygame.draw.line(s, kreide, ort(-3, 0), ort(3, 0), 2)
        pygame.draw.line(s, kreide, ort(0, -1.8), ort(0, 5.4), 2)
        bis = min(1, t / 1.8)
        pkt = [ort(-2.3 + 4.6 * bis * k / 60, (-2.3 + 4.6 * bis * k / 60) ** 2) for k in range(61)]
        pygame.draw.lines(s, (130, 185, 255), False, pkt, 4)
        blit_txt(s, "f(x) = x²", 22, ort(0.15, 5.3), (130, 185, 255), "fett")
        if t > 2:
            pygame.draw.line(s, GOLD, ort(-3, 4), ort(3, 4), 2)
            for x in (-2, 2):
                pygame.draw.circle(s, GOLD, ort(x, 4), 9)
                blit_txt(s, str(x).replace("-", "−"), 22, (ort(x, 0)[0], o[1] + 18), GOLD, "fett", "center")
            blit_txt(s, "4", 22, (o[0] + 8, ort(0, 4)[1] + 4), GOLD, "fett")
        if t > 4:
            rot = (240, 120, 110)
            pygame.draw.line(s, rot, ort(-3, -1), ort(3, -1), 2)
            blit_txt(s, "−1", 22, (o[0] + 8, ort(0, -1)[1] + 4), rot, "fett")
            blit_txt(s, "wird nie getroffen", 20, (ort(-3, -1)[0], ort(0, -1)[1] + 34), rot, "fett")

    @staticmethod
    def handschlag(s, r, t, u, kreide):
        n = 5
        pos = [(r.centerx + math.cos(-math.pi / 2 + 2 * math.pi * i / n) * r.width * 0.32,
                r.centery - 20 + math.sin(-math.pi / 2 + 2 * math.pi * i / n) * r.width * 0.32) for i in range(n)]
        kanten = [(0, 1), (1, 2), (2, 3), (0, 2), (3, 4), (0, 3)]
        k = min(len(kanten), int(t / 0.7))
        grad = [0] * n
        for a, b in kanten[:k]:
            pygame.draw.line(s, kreide, pos[a], pos[b], 4)
            grad[a] += 1
            grad[b] += 1
        for i, p in enumerate(pos):
            pygame.draw.circle(s, (47, 111, 220), (int(p[0]), int(p[1])), 22)
            blit_txt(s, str(grad[i]), 22, p, WEISS, "titel", "center")
        blit_txt(s, f"Summe der Grade = {sum(grad)} = 2 · {k}", 20, (r.left, r.bottom - 30), GOLD, "fett")

    @staticmethod
    def euler(s, r, t, u, kreide):
        pos = [(0.2, 0.75), (0.8, 0.75), (0.8, 0.35), (0.2, 0.35), (0.5, 0.08)]
        pos = [(r.left + x * r.width, r.top + y * r.height) for x, y in pos]
        weg = [0, 1, 2, 3, 0, 2, 4, 3, 1]          # „Haus vom Nikolaus“: offener Eulerweg
        for a, b in zip(weg, weg[1:]):
            pygame.draw.line(s, (90, 110, 100), pos[a], pos[b], 4)
        k = min(len(weg) - 1, int(t / 0.6))
        for a, b in zip(weg[:k + 1], weg[1:k + 1]):
            pygame.draw.line(s, GOLD, pos[a], pos[b], 6)
        for i, p in enumerate(pos):
            g = sum(1 for a, b in zip(weg, weg[1:]) if i in (a, b))
            pygame.draw.circle(s, (220, 90, 90) if g % 2 else (47, 111, 220), (int(p[0]), int(p[1])), 18)
            blit_txt(s, str(g), 20, p, WEISS, "titel", "center")
        blit_txt(s, "2 ungerade Knoten → offener Eulerweg", passender_text("2 ungerade Knoten → offener Eulerweg", 20, r.width, "fett"), (r.left, r.bottom - 10), kreide, "fett")

    @staticmethod
    def relation(s, r, t, u, kreide):
        pos = [(r.left + r.width * x, r.top + r.height * y) for x, y in ((0.2, 0.3), (0.75, 0.3), (0.48, 0.8))]
        phase = int(t / 2.5) % 3
        for i, p in enumerate(pos):
            pygame.draw.circle(s, (47, 111, 220), (int(p[0]), int(p[1])), 24)
            blit_txt(s, "abc"[i], 24, p, WEISS, "titel", "center")
            if phase == 0:
                pygame.draw.circle(s, GOLD, (int(p[0]), int(p[1] - 40)), 20, 3)

        def pfeil(a, b, farbe):
            (x1, y1), (x2, y2) = pos[a], pos[b]
            w_ = math.atan2(y2 - y1, x2 - x1)
            x1, y1 = x1 + math.cos(w_) * 28, y1 + math.sin(w_) * 28
            x2, y2 = x2 - math.cos(w_) * 28, y2 - math.sin(w_) * 28
            nx, ny = -math.sin(w_) * 6, math.cos(w_) * 6
            pygame.draw.line(s, farbe, (x1 + nx, y1 + ny), (x2 + nx, y2 + ny), 4)
            pygame.draw.polygon(s, farbe, [(x2 + nx, y2 + ny), (x2 + nx - math.cos(w_ - 0.4) * 16, y2 + ny - math.sin(w_ - 0.4) * 16),
                                           (x2 + nx - math.cos(w_ + 0.4) * 16, y2 + ny - math.sin(w_ + 0.4) * 16)])
        pfeil(0, 1, kreide)
        if phase == 1:
            pfeil(1, 0, GOLD)
        pfeil(1, 2, kreide)
        if phase == 2:
            pfeil(0, 2, GOLD)
        blit_txt(s, ["reflexiv: Schleifen", "symmetrisch: Rückpfeil", "transitiv: Abkürzung"][phase], 24,
                 (r.left, r.bottom - 20), GOLD, "fett")

    @staticmethod
    def gruppe(s, r, t, u, kreide):
        n = 4
        c = min(60, r.width // (n + 2))
        k = int(t / 0.35)
        for i in range(n):
            blit_txt(s, str(i), 26, (r.left + c * (i + 1.5), r.top + c / 2), GOLD, "titel", "center")
            blit_txt(s, str(i), 26, (r.left + c / 2, r.top + c * (i + 1.5)), GOLD, "titel", "center")
        blit_txt(s, "+", 26, (r.left + c / 2, r.top + c / 2), GOLD, "titel", "center")
        for z in range(min(k, n * n)):
            i, j = divmod(z, n)
            blit_txt(s, str((i + j) % n), 26, (r.left + c * (j + 1.5), r.top + c * (i + 1.5)), kreide, "titel", "center")
        if k > n * n:
            zeile = (k // 3) % n
            pygame.draw.rect(s, GOLD, (r.left + c, r.top + c * (zeile + 1), c * n, c), 3, border_radius=8)
        blit_txt(s, "(ℤ₄, +)", 24, (r.left, r.top + c * (n + 1.4)), kreide, "fett")

    @staticmethod
    def umstellen(s, r, t, u, kreide):
        """Venn-Bild mit Zahlen: Die Mitte ist gesucht."""
        rad = min(r.width / 3.3, 125)
        y = r.top + rad + 40
        for dx, farbe, name, zahl_ in ((-0.6, (225, 90, 90), "A", "20"), (0.6, (90, 150, 235), "B", "15")):
            x = r.centerx + dx * rad
            kreis = pygame.Surface((int(rad * 2), int(rad * 2)), pygame.SRCALPHA)
            pygame.draw.circle(kreis, (*farbe, 70), (rad, rad), rad)
            s.blit(kreis, (x - rad, y - rad))
            pygame.draw.circle(s, kreide, (x, y), rad, 3)
            blit_txt(s, f"|{name}| = {zahl_}", 24, (x + dx * rad * 0.5, y - rad - 22), farbe, "fett", "center")
        fertig = t > 6
        blit_txt(s, "5" if fertig else "?", 44 if fertig else 40 + int(5 * math.sin(t * 5)), (r.centerx, y), GOLD, "titel", "center")
        if fertig:
            blit_txt(s, "15", 28, (r.centerx - rad, y), kreide, "fett", "center")
            blit_txt(s, "10", 28, (r.centerx + rad, y), kreide, "fett", "center")
        blit_txt(s, "|A ∪ B| = 30", 26, (r.centerx, y + rad + 34), GOLD, "fett", "center")

    @staticmethod
    def boole_tafel(s, r, t, u, kreide):
        """Wahrheitstafel mit zwei Eingaben: Die letzte Spalte läuft durch alle 16 Möglichkeiten."""
        c, z = min(90, r.width / 4), 48
        nr = int(t / 0.7) % 16
        for k, kopf in enumerate(("A", "B", "h(A, B)")):
            blit_txt(s, kopf, 26, (r.left + c * (k + 0.6 + (k == 2) * 0.4), r.top + 20), GOLD, "titel", "center")
        pygame.draw.line(s, kreide, (r.left, r.top + 42), (r.left + c * 3.8, r.top + 42), 2)
        for i in range(4):
            wert = not nr >> (3 - i) & 1
            y = r.top + 70 + i * z
            for k, w_ in enumerate((i < 2, i % 2 == 0)):
                blit_txt(s, "w" if w_ else "f", 26, (r.left + c * (k + 0.6), y), kreide, "fett", "center")
            blit_txt(s, "w" if wert else "f", 30, (r.left + c * 3, y), (120, 220, 140) if wert else (240, 130, 130), "titel", "center")
        blit_txt(s, f"Funktion {nr + 1} von 16", 26, (r.left, r.top + 270), GOLD, "fett")
        blit_txt(s, "2 · 2 · 2 · 2 = 2⁴ = 16", 24, (r.left, r.top + 306), kreide, "fett")

    @staticmethod
    def boole_zahlen(s, r, t, u, kreide):
        sp = (0.1, 0.4, 0.8)
        for x, kopf in zip(sp, ("n", "Zeilen 2ⁿ", "Funktionen")):
            blit_txt(s, kopf, 22, (r.left + r.width * x, r.top + 20), GOLD, "fett", "center")
        pygame.draw.line(s, kreide, (r.left, r.top + 42), (r.right, r.top + 42), 2)
        hoch = {1: "2¹", 2: "2²", 4: "2⁴", 8: "2⁸", 16: "2¹⁶"}
        for n in range(min(5, int(t / 1.5) + 1)):
            z = 2 ** n
            for x, wert in zip(sp, (str(n), str(z), f"{hoch[z]} = {2 ** z}")):
                neu = n == int(t / 1.5)
                blit_txt(s, wert, 26, (r.left + r.width * x, r.top + 76 + n * 52), GOLD if neu else kreide, "fett", "center")

    @staticmethod
    def _euklid(s, r, t, kreide, x, y_):
        """Gleichungen X = q · Y + r untereinander; Y und r wandern in die nächste Zeile."""
        blau, rot = (120, 180, 255), (255, 150, 130)
        sp = [r.left + r.width * a for a in (0.08, 0.21, 0.32, 0.42, 0.54, 0.67, 0.82)]
        for px_, k, f in ((sp[0], "X", kreide), (sp[2], "q", kreide), (sp[4], "Y", blau), (sp[6], "r", rot)):
            blit_txt(s, k, 24, (px_, r.top + 14), f, "titel", "center")
        zeile, takt = 0, 2.2
        while True:
            q, rest = divmod(x, y_)
            v = t - zeile * takt
            if v < 0:
                return
            h = r.top + 62 + zeile * 54
            ein = min(1, v / 0.7) if zeile else 1
            ein = ein * ein * (3 - 2 * ein)
            hoehe = h - 54 * (1 - ein)                             # rutscht aus der vorigen Zeile schräg nach links unten
            blit_txt(s, str(x), 28, (sp[0] + (sp[4] - sp[0]) * (1 - ein), hoehe), blau if zeile else kreide, "titel", "center")
            blit_txt(s, str(y_), 28, (sp[4] + (sp[6] - sp[4]) * (1 - ein), hoehe), rot if zeile else blau, "titel", "center")
            if v > 0.9:
                for px_, w_ in ((sp[1], "="), (sp[2], str(q)), (sp[3], "·"), (sp[5], "+")):
                    blit_txt(s, w_, 28, (px_, h), kreide, "titel", "center")
                blit_txt(s, str(rest), 28, (sp[6], h), GOLD if rest == 0 else rot, "titel", "center")
            if rest == 0:
                if v > 1.6:
                    pygame.draw.circle(s, GOLD, (sp[4], h), 25, 3)
                    blit_txt(s, f"Rest 0: Der ggT ist {y_}.", 26, (r.left + r.width * 0.45, h + 52), GOLD, "fett", "center")
                return
            x, y_, zeile = y_, rest, zeile + 1

    @staticmethod
    def euklid_kurz(s, r, t, u, kreide):
        ErklaerBild._euklid(s, r, t, kreide, 84, 36)

    @staticmethod
    def euklid_lang(s, r, t, u, kreide):
        ErklaerBild._euklid(s, r, t, kreide, 75, 48)

    @staticmethod
    def koerper_def(s, r, t, u, kreide):
        """Zwei Gruppen und das Distributivgesetz als Brücke."""
        teile = [("(K, +)", "abelsche Gruppe, neutral: 0", (90, 150, 235)), ("(K \\ {0}, ·)", "abelsche Gruppe, neutral: 1", (225, 120, 90)),
                 ("Distributivgesetz", "verbindet + und ·", (120, 200, 130))]
        for i, (kopf, unter, farbe) in enumerate(teile):
            if t < 1.8 * (i + 1):
                break
            k = pygame.Rect(r.left, r.top + 10 + i * 100, r.width, 84)
            pygame.draw.rect(s, farbe, k, 3, border_radius=14)
            blit_txt(s, kopf, 28, (k.centerx, k.top + 26), farbe, "titel", "center")
            blit_txt(s, unter, 20, (k.centerx, k.top + 60), kreide, "fett", "center")
        if t > 7.2:
            blit_txt(s, "alles erfüllt: Körper!", 28, (r.centerx, r.top + 336), GOLD, "titel", "center")

    @staticmethod
    def _malnehmen(s, r, t, kreide, n):
        """Multiplikationstafel von ℤₙ ohne 0: Einsen golden, Nullen rot; rechts das Inverse."""
        c = min(58, r.width / (n + 1.4), (r.height - 60) / n)
        mitte = lambda i, j: (r.left + c * (j + 0.5), r.top + c * (i + 0.5))
        blit_txt(s, "·", 28, mitte(0, 0), GOLD, "titel", "center")
        for i in range(1, n):
            blit_txt(s, str(i), 26, mitte(0, i), GOLD, "titel", "center")
            blit_txt(s, str(i), 26, mitte(i, 0), GOLD, "titel", "center")
        pygame.draw.line(s, kreide, (r.left, r.top + c), (r.left + c * n, r.top + c), 2)
        pygame.draw.line(s, kreide, (r.left + c, r.top), (r.left + c, r.top + c * n), 2)
        k = int(t / 0.22)
        for z in range(min(k, (n - 1) ** 2)):
            i, j = z // (n - 1) + 1, z % (n - 1) + 1
            w_ = i * j % n
            if w_ <= 1:
                pygame.draw.circle(s, (200, 60, 60) if w_ == 0 else (60, 140, 80), mitte(i, j), c * 0.42)
            blit_txt(s, str(w_), 26, mitte(i, j), WEISS if w_ <= 1 else kreide, "titel", "center")
            if j == n - 1:
                gut = math.gcd(i, n) == 1
                haken_zeichnen(s, mitte(i, n + 0.1), c * 0.26, gut)
        if k > (n - 1) ** 2:
            prim = all(n % d for d in range(2, n))
            blit_txt(s, "in jeder Zeile eine 1: Körper" if prim else "Zeilen ohne 1: kein Körper", 24,
                     (r.left, r.top + c * n + 14), GOLD if prim else (255, 150, 130), "fett")

    @staticmethod
    def koerper_5(s, r, t, u, kreide):
        ErklaerBild._malnehmen(s, r, t, kreide, 5)

    @staticmethod
    def koerper_6(s, r, t, u, kreide):
        ErklaerBild._malnehmen(s, r, t, kreide, 6)


    @staticmethod
    def _rechnung(s, r, t, kreide, zeilen):
        """Zeile für Zeile rechnen, darunter der Grund; wahlweise mit Haken oder Kreuz."""
        px = min(passender_text(z, 28, r.width - 44, "fett") for z, _, _ in zeilen)
        hoch = [px * 1.35 + (26 if h_ else 0) for _, h_, _ in zeilen]
        ab = max(4, min(22, (r.height + 30 - sum(hoch)) / len(zeilen)))
        y = r.top
        for i, (z, hinweis, gut) in enumerate(zeilen):
            v = t - i * 1.7
            if v < 0:
                break
            f = GOLD if v < 0.6 else (130, 220, 150) if gut else (245, 140, 125) if gut is False else kreide
            blit_txt(s, z, px, (r.left, y), f, "fett")
            if hinweis:
                blit_txt(s, hinweis, passender_text(hinweis, 20, r.width - 50, "fett"), (r.left + 26, y + px * 1.35), (130, 185, 255), "fett")
            if gut is not None:
                haken_zeichnen(s, (r.right - 14, y + px * 0.7), 10, gut)
            y += hoch[i] + ab

    @staticmethod
    def _graph(s, pos, E, kreide, farben=None, kanten=None, gerichtet=False, namen=None):
        """Kreidegraph; farben je Knoten, kanten: {Nr: Farbe} hebt Kanten hervor."""
        for k, (a, b) in enumerate(E):
            f = (kanten or {}).get(k, kreide)
            pygame.draw.line(s, f, pos[a], pos[b], 6 if k in (kanten or {}) else 3)
            if gerichtet:
                w_ = math.atan2(pos[b][1] - pos[a][1], pos[b][0] - pos[a][0])
                x, y = pos[b][0] - 19 * math.cos(w_), pos[b][1] - 19 * math.sin(w_)
                pygame.draw.polygon(s, f, [(x, y)] + [(x - 17 * math.cos(w_ + d), y - 17 * math.sin(w_ + d)) for d in (-0.4, 0.4)])
        for i, p in enumerate(pos):
            f = farben[i] if farben else (47, 111, 220)
            pygame.draw.circle(s, f, p, 18)
            pygame.draw.circle(s, kreide, p, 18, 2)
            name = namen[i] if namen else str(i + 1)
            blit_txt(s, name, 20, p, NAVY if sum(f) > 450 else WEISS, "titel", "center")

    @staticmethod
    def _ring(r, n, rad=None, mitte=None, dreh=-math.pi / 2):
        rad = rad or min(r.width * 0.36, 125)
        cx, cy = mitte or (r.centerx, r.top + rad + 24)
        return [(cx + rad * math.cos(dreh + 2 * math.pi * i / n), cy + rad * math.sin(dreh + 2 * math.pi * i / n)) for i in range(n)]

    @staticmethod
    def _unten(s, r, text, farbe=GOLD, dy=0):
        blit_txt(s, text, passender_text(text, 24, r.width, "fett"), (r.centerx, r.top + 318 + dy), farbe, "fett", "center")

    @staticmethod
    def gerichtet(s, r, t, u, kreide):
        pos = [(r.left + r.width * x, r.top + y) for x, y in ((0.2, 40), (0.8, 40), (0.8, 240), (0.2, 240))]
        E = [(0, 1), (1, 2), (2, 3), (0, 2)]
        pfeile = int(t / 3.5) % 2 == 1
        ErklaerBild._graph(s, pos, E, kreide, gerichtet=pfeile)
        ErklaerBild._unten(s, r, "gerichtet" if pfeile else "ungerichtet", dy=-34)
        ErklaerBild._unten(s, r, "E = {(1, 2), (2, 3), (3, 4), (1, 3)}" if pfeile else "E = {{1, 2}, {2, 3}, {3, 4}, {1, 3}}", kreide)

    @staticmethod
    def zusammenhang(s, r, t, u, kreide):
        pos = [(r.left + r.width * x, r.top + y) for x, y in ((0.1, 60), (0.42, 40), (0.36, 220), (0.08, 240), (0.75, 70), (0.9, 230))]
        E = [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (2, 4)]
        ph = int(t / 3) % 4
        blau, rot = (47, 111, 220), (190, 70, 70)
        if ph == 0:
            ErklaerBild._graph(s, pos, E, kreide, kanten={k: GOLD for k in (0, 1, 5, 4)})
            text = "ein Weg von 1 nach 6"
        elif ph == 1:
            ErklaerBild._graph(s, pos, E, kreide, kanten={k: GOLD for k in range(4)})
            text = "ein Kreis"
        elif ph == 2:
            ErklaerBild._graph(s, pos, E, kreide)
            text = "zusammenhängend"
        else:
            ErklaerBild._graph(s, pos, E[:5], kreide, [blau] * 4 + [rot] * 2)
            text = "zwei Zusammenhangskomponenten"
        ErklaerBild._unten(s, r, text)

    @staticmethod
    def vollstaendig(s, r, t, u, kreide):
        n = 2 + int(t / 1.8) % 5
        E = [(a, b) for b in range(n) for a in range(b)]
        ErklaerBild._graph(s, ErklaerBild._ring(r, n), E, kreide, kanten={k: GOLD for k, e in enumerate(E) if e[1] == n - 1})
        ErklaerBild._unten(s, r, f"K{'₀₁₂₃₄₅₆'[n]}:  {n} · {n - 1} / 2 = {len(E)} Kante{'n' if len(E) > 1 else ''}")

    @staticmethod
    def isomorph(s, r, t, u, kreide):
        """Der Stern wird zum Fünfeck: Nur die Knoten wandern."""
        ring = ErklaerBild._ring(r, 5)
        stern = [ring[2 * i % 5] for i in range(5)]
        v = (t % 8)
        q = min(1, max(0, (v - 1.5) / 2.5)) if v < 6 else max(0, 1 - (v - 6) / 1.5)
        q = q * q * (3 - 2 * q)
        pos = [(a[0] + (b[0] - a[0]) * q, a[1] + (b[1] - a[1]) * q) for a, b in zip(stern, ring)]
        ErklaerBild._graph(s, pos, [(i, (i + 1) % 5) for i in range(5)], kreide, namen="ABCDE")
        ErklaerBild._unten(s, r, "anders gezeichnet, gleiche Kanten")

    @staticmethod
    def hamilton(s, r, t, u, kreide):
        aussen, innen = ErklaerBild._ring(r, 3), None
        m = (sum(p[0] for p in aussen) / 3, sum(p[1] for p in aussen) / 3)
        innen = [(m[0] + (x - m[0]) * 0.36, m[1] + (y - m[1]) * 0.36) for x, y in aussen]
        E = [(0, 1), (1, 2), (2, 5), (5, 4), (4, 3), (3, 0), (0, 2), (3, 5), (1, 4)]
        k = min(6, int(t / 0.8) % 11)
        rot = (200, 70, 70)
        besucht = [0, 1, 2, 5, 4, 3][:k + 1]
        ErklaerBild._graph(s, aussen + innen, E, kreide, [(60, 150, 85) if i in besucht else rot for i in range(6)], {i: GOLD for i in range(k)})
        ErklaerBild._unten(s, r, "Hamiltonkreis: alle 6 Knoten" if k == 6 else "Hamiltonkreis suchen …")

    @staticmethod
    def baum_waechst(s, r, t, u, kreide):
        pos = [(r.left + r.width * x, r.top + y) for x, y in ((0.5, 22), (0.25, 110), (0.75, 110), (0.1, 210), (0.4, 210), (0.75, 210), (0.95, 210))]
        E = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6)]
        v = t % 14
        n = min(7, 1 + int(v / 1.2))
        if v > 10:
            ErklaerBild._graph(s, pos, E + [(3, 4)], kreide, kanten={2: (240, 110, 100), 3: (240, 110, 100), 6: (240, 110, 100)})
            ErklaerBild._unten(s, r, "eine Kante mehr: Kreis, kein Baum", (245, 140, 125))
            return
        ErklaerBild._graph(s, pos[:n], E[:n - 1], kreide, [(47, 111, 220)] * (n - 1) + [(60, 150, 85)])
        ErklaerBild._unten(s, r, f"{n} Knoten, {n - 1} Kante{'' if n == 2 else 'n'}")

    @staticmethod
    def planar(s, r, t, u, kreide):
        """K₄: Ein Knoten wandert in die Mitte, die Kreuzung verschwindet."""
        v = t % 9
        q = min(1, max(0, (v - 2.5) / 2))
        q = q * q * (3 - 2 * q)
        b = min(r.width * 0.8, 290)
        x0, y0 = r.centerx - b / 2, r.top + 24
        ecken = [(x0, y0), (x0 + b, y0), (x0 + b, y0 + 240), (x0, y0 + 240)]
        ziel = (x0 + b * 0.67, y0 + 85)                           # innerhalb des Dreiecks 1-2-3
        pos = ecken[:3] + [(ecken[3][0] + (ziel[0] - ecken[3][0]) * q, ecken[3][1] + (ziel[1] - ecken[3][1]) * q)]
        E = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)]
        ErklaerBild._graph(s, pos, E, kreide)
        if q == 0:
            pygame.draw.circle(s, (240, 110, 100), (x0 + b / 2, y0 + 120), 20, 4)
        ErklaerBild._unten(s, r, "ohne Kreuzung: K₄ ist planar" if q == 1 else "Kreuzung!" if q == 0 else "Knoten 4 verschieben …",
                           (245, 140, 125) if q == 0 else GOLD)

    @staticmethod
    def polyeder(s, r, t, u, kreide):
        """Haus mit einer Diagonale: Gebiete nacheinander zählen, das äußere zuletzt."""
        b = min(r.width * 0.5, 190)
        x0, y0 = r.centerx - b / 2, r.top + 100
        pos = [(x0, y0), (x0 + b, y0), (x0 + b, y0 + 150), (x0, y0 + 150), (r.centerx, y0 - 78)]
        E = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (0, 4), (1, 4)]
        gebiete = [(0, 1, 2), (0, 2, 3), (0, 1, 4)]
        farben = [(150, 70, 80), (60, 100, 160), (70, 130, 80)]
        k = min(4, int(t / 1.6))
        if k == 4:
            pygame.draw.rect(s, (110, 90, 50), (r.left, r.top, r.width, 280), border_radius=16)
            pygame.draw.polygon(s, (40, 66, 54), [pos[i] for i in (4, 1, 2, 3, 0)])
        for i in range(min(k, 3)):
            pygame.draw.polygon(s, farben[i], [pos[j] for j in gebiete[i]])
        ErklaerBild._graph(s, pos, E, kreide)
        for i, (x, y) in enumerate(((x0 + b * 0.68, y0 + 50), (x0 + b * 0.32, y0 + 105), (r.centerx, y0 - 26), (r.left + 30, r.top + 40))[:k]):
            blit_txt(s, str(i + 1), 34, (x, y), GOLD, "titel", "center")
        ErklaerBild._unten(s, r, "g = m − n + 2 = 7 − 5 + 2 = 4" if k == 4 else f"Gebiete zählen: {k}")

    @staticmethod
    def nicht_planar(s, r, t, u, kreide):
        if int(t / 3.5) % 2 == 0:
            ErklaerBild._graph(s, ErklaerBild._ring(r, 5), [(a, b) for b in range(5) for a in range(b)], kreide)
            ErklaerBild._unten(s, r, "K₅: 10 Kanten, nicht planar")
        else:
            pos = [(r.left + r.width * x, r.top + y) for y in (50, 240) for x in (0.15, 0.5, 0.85)]
            ErklaerBild._graph(s, pos, [(a, b) for a in range(3) for b in range(3, 6)], kreide, [(47, 111, 220)] * 3 + [(190, 70, 70)] * 3)
            ErklaerBild._unten(s, r, "K₃,₃: 9 Kanten, nicht planar")

    @staticmethod
    def bipartit(s, r, t, u, kreide):
        """Abwechselnd färben: Sechseck geht auf, Fünfeck nicht."""
        n = 6 if int(t / 6) % 2 == 0 else 5
        k = min(n, int((t % 6) / 0.6))
        grau, farbe = (90, 110, 100), ((25, 25, 30), (245, 245, 240))
        farben = [farbe[i % 2] if i < k else grau for i in range(n)]
        E = [(i, (i + 1) % n) for i in range(n)]
        schlecht = n == 5 and k == 5
        ErklaerBild._graph(s, ErklaerBild._ring(r, n), E, kreide, farben, {4: (240, 90, 80)} if schlecht else None)
        ErklaerBild._unten(s, r, "1 und 5 gleich gefärbt: nicht bipartit" if schlecht else "geht auf: bipartit" if k == n else "abwechselnd färben …",
                           (245, 140, 125) if schlecht else GOLD)

    @staticmethod
    def _tafel(s, r, t, kreide, kopf, zeilen, takt, hell=lambda i, j, w_: None):
        """Einfache Tabelle, Zellen erscheinen nacheinander (spaltenweise)."""
        c, h_ = r.width / len(kopf), 48
        for j, k in enumerate(kopf):
            blit_txt(s, k, min(26, int(c * 0.38)), (r.left + c * (j + 0.5), r.top + 18), GOLD, "titel", "center")
        pygame.draw.line(s, kreide, (r.left, r.top + 40), (r.right, r.top + 40), 2)
        for i, z in enumerate(zeilen):
            for j, w_ in enumerate(z):
                if t > (j * len(zeilen) + i) * takt:
                    blit_txt(s, w_, 26, (r.left + c * (j + 0.5), r.top + 68 + i * h_), hell(i, j, w_) or kreide, "fett", "center")

    @staticmethod
    def junktoren(s, r, t, u, kreide):
        w_ = lambda b: "w" if b else "f"
        zeilen = [[w_(a), w_(b), w_(a and b), w_(a or b), w_(not a or b), w_(a == b)] for a in (1, 0) for b in (1, 0)]
        ErklaerBild._tafel(s, r, t, kreide, ["A", "B", "∧", "∨", "→", "↔"], zeilen, 0.3,
                           lambda i, j, x: None if j < 2 else (120, 220, 140) if x == "w" else (240, 130, 130))

    @staticmethod
    def quantoren(s, r, t, u, kreide):
        """Links darf jedes x ein eigenes y haben, rechts muss ein y für alle reichen."""
        ph = int(t / 4) % 2
        xs = [(r.left + r.width * 0.22, r.top + 60 + i * 80) for i in range(3)]
        ys = [(r.left + r.width * 0.78, r.top + 60 + i * 80) for i in range(3)]
        ziel = (1, 2, 0) if ph == 0 else (1, 1, 1)
        for i in range(3):
            q = min(1, max(0, (t % 4 - 0.4 - i * 0.5) / 0.4))
            a, b = xs[i], ys[ziel[i]]
            if q:
                pygame.draw.line(s, GOLD, a, (a[0] + (b[0] - a[0]) * q, a[1] + (b[1] - a[1]) * q), 4)
        for k, reihe in enumerate((xs, ys)):
            for i, p in enumerate(reihe):
                pygame.draw.circle(s, ((47, 111, 220), (60, 150, 85))[k], p, 22)
                blit_txt(s, "xy"[k] + "₁₂₃"[i], 22, p, WEISS, "fett", "center")
        ErklaerBild._unten(s, r, "∀x ∃y: jedes x hat ein y" if ph == 0 else "∃y ∀x: ein y für alle", dy=-20)

    @staticmethod
    def extras(s, r, t, u, kreide):
        """Alle Ja/Nein-Wahlen für drei Extras, Zeile für Zeile, daneben die passende Teilmenge."""
        xs = [r.left + r.width * k for k in (0.07, 0.27, 0.5)]
        for x, name in zip(xs, ("Käse", "Oliven", "Zwiebeln")):
            blit_txt(s, name, 17, (x, r.top + 12), GOLD, "fett", "center")
        blit_txt(s, "Teilmenge", 17, (r.left + r.width * 0.82, r.top + 12), GOLD, "fett", "center")
        pygame.draw.line(s, kreide, (r.left, r.top + 30), (r.right, r.top + 30), 2)
        da = min(8, int(t / 0.8))
        for z in range(da):
            y = r.top + 50 + z * 31
            wahl = [not z >> (2 - k) & 1 for k in range(3)]
            for x, w_ in zip(xs, wahl):
                haken_zeichnen(s, (x, y), 9, w_)
            menge = "{" + ", ".join(n for n, w_ in zip((T(x)[0].upper() for x in ("Käse", "Oliven", "Zwiebeln")), wahl) if w_) + "}" if any(wahl) else "∅"
            blit_txt(s, menge, 22, (r.left + r.width * 0.82, y), kreide, "fett", "center")
        ErklaerBild._unten(s, r, "2 · 2 · 2 = 2³ = 8 Teilmengen" if da == 8 else f"Variante {max(1, da)}")

    @staticmethod
    def verteilen(s, r, t, u, kreide):
        """Vier Elemente mit Plaketten P und Q: zwei Regeln gelten, zwei nicht."""
        faelle = [("∀x: (P(x) ∧ Q(x))", "(∀x: P(x)) ∧ (∀x: Q(x))", (3, 3, 3, 3), True, True),
                  ("∃x: (P(x) ∨ Q(x))", "(∃x: P(x)) ∨ (∃x: Q(x))", (0, 1, 0, 0), True, True),
                  ("∀x: (P(x) ∨ Q(x))", "(∀x: P(x)) ∨ (∀x: Q(x))", (2, 1, 2, 1), True, False),
                  ("∃x: (P(x) ∧ Q(x))", "(∃x: P(x)) ∧ (∃x: Q(x))", (2, 1, 2, 1), False, True)]
        links, rechts, plaketten, wl, wr = faelle[int(t / 4) % 4]
        v = t % 4
        for i, pl in enumerate(plaketten):
            x = r.left + r.width * (0.14 + 0.24 * i)
            pygame.draw.circle(s, (47, 111, 220), (x, r.top + 40), 26)
            blit_txt(s, str(i + 1), 26, (x, r.top + 40), WEISS, "titel", "center")
            for k, (name, farbe) in enumerate((("P", (200, 120, 40)), ("Q", (60, 150, 85)))):
                if pl >> k & 1 and v > 0.4:
                    q = pygame.Rect(x - 17, r.top + 74 + k * 42, 34, 34)
                    pygame.draw.rect(s, farbe, q, border_radius=8)
                    blit_txt(s, name, 24, q.center, WEISS, "titel", "center")
        px = passender_text(rechts, 26, r.width - 50, "fett")
        for k, (z, w_) in enumerate(((links, wl), (rechts, wr))):
            y = r.top + 190 + k * 48
            if v > 1 + k * 0.7:
                blit_txt(s, z, px, (r.left, y), kreide, "fett", "midleft")
                haken_zeichnen(s, (r.right - 14, y), 10, w_)
        if v > 2.3:
            ErklaerBild._unten(s, r, "passt immer zusammen: erlaubt" if wl == wr else "verschieden: verboten!",
                               GOLD if wl == wr else (245, 140, 125), dy=-20)

    @staticmethod
    def operationen(s, r, t, u, kreide):
        nr = int(t / 2.5) % 4
        b, h_ = int(r.width), 270
        rad = min(b * 0.27, 100)
        a_, b_ = (b / 2 - rad * 0.55, h_ / 2), (b / 2 + rad * 0.55, h_ / 2)
        bild = pygame.Surface((b, h_), pygame.SRCALPHA)
        gold, weg = (225, 170, 40, 190), (0, 0, 0, 0)
        if nr == 0:
            pygame.draw.circle(bild, gold, a_, rad)
            pygame.draw.circle(bild, gold, b_, rad)
        elif nr == 1:
            zwei = pygame.Surface((b, h_), pygame.SRCALPHA)
            pygame.draw.circle(bild, gold, a_, rad)
            pygame.draw.circle(zwei, (255, 255, 255, 255), b_, rad)
            bild.blit(zwei, (0, 0), special_flags=pygame.BLEND_RGBA_MIN)
        elif nr == 2:
            pygame.draw.circle(bild, gold, a_, rad)
            pygame.draw.circle(bild, weg, b_, rad)
        else:
            bild.fill(gold)
            pygame.draw.circle(bild, weg, a_, rad)
        s.blit(bild, r.topleft)
        pygame.draw.rect(s, kreide, (r.left, r.top, b, h_), 2)
        for p, name, dx in ((a_, "A", -1), (b_, "B", 1)):
            if nr < 3 or name == "A":
                pygame.draw.circle(s, kreide, (r.left + p[0], r.top + p[1]), rad, 3)
                blit_txt(s, name, 28, (r.left + p[0] + dx * rad * 0.95, r.top + 24), kreide, "titel", "center")
        blit_txt(s, "U", 22, (r.left + 10, r.bottom - (r.height - h_) - 34), kreide, "titel")
        ErklaerBild._unten(s, r, ("A ∪ B", "A ∩ B", "A \\ B", "A̅ = U \\ A")[nr], dy=-16)

    @staticmethod
    def schubladen(s, r, t, u, kreide):
        farben = [(225, 90, 90), (90, 150, 235), (90, 190, 120)]
        k = int(t / 0.5)
        for i in range(3):
            y = r.top + 10 + i * 100
            pygame.draw.rect(s, (110, 78, 46), (r.left, y, r.width, 84), border_radius=10)
            pygame.draw.rect(s, farben[i], (r.left, y, r.width, 84), 3, border_radius=10)
            blit_txt(s, f"[{i}]", 26, (r.left + 12, y + 42), farben[i], "titel", "midleft")
        for j in range(min(k, 12)):
            zahl_, i = j - 3, (j - 3) % 3
            platz = (zahl_ - i) // 3 + 1
            x = r.left + 92 + platz * (r.width - 120) / 3.4
            neu = j == k - 1
            blit_txt(s, str(zahl_).replace("-", "−"), 30, (x, r.top + 52 + i * 100), GOLD if neu else WEISS, "titel", "center")
        ErklaerBild._unten(s, r, "Sortieren nach dem Rest modulo 3")

    @staticmethod
    def _spalten(s, r, t, kreide, spalten, pfeile):
        """Punkte in Spalten, Pfeile (Spalte, von, nach, Farbe) zwischen Nachbarspalten oder von 0 nach 2."""
        n = len(spalten)
        ort = lambda sp, i: (r.left + r.width * (0.12 + 0.76 * sp / (n - 1)), r.top + 70 + i * 75)
        for a, i, b, j, f in pfeile:
            p, q = ort(a, i), ort(b, j)
            w_ = math.atan2(q[1] - p[1], q[0] - p[0])
            p = (p[0] + 22 * math.cos(w_), p[1] + 22 * math.sin(w_))
            q = (q[0] - 22 * math.cos(w_), q[1] - 22 * math.sin(w_))
            pygame.draw.line(s, f, p, q, 4)
            pygame.draw.polygon(s, f, [q] + [(q[0] - 15 * math.cos(w_ + d), q[1] - 15 * math.sin(w_ + d)) for d in (-0.4, 0.4)])
        for sp, (name, elem) in enumerate(spalten):
            blit_txt(s, name, 26, (ort(sp, 0)[0], r.top + 18), GOLD, "titel", "center")
            for i, e in enumerate(elem):
                pygame.draw.circle(s, (47, 111, 220), ort(sp, i), 20)
                blit_txt(s, e, 22, ort(sp, i), WEISS, "fett", "center")

    @staticmethod
    def komposition(s, r, t, u, kreide):
        wege = [(0, 0, 1), (1, 0, 1), (1, 2, 2)]                   # x über y nach z
        ph = int(t / 2) % 5
        grau, blau = (110, 130, 120), (130, 185, 255)
        M = [("M", "123"), ("N", "abc"), ("O", "XYZ")]
        if ph < 3:
            x, y, z = wege[ph]
            pf = [(0, a, 1, b, grau) for a, b, _ in wege] + [(1, b, 2, c, grau) for _, b, c in wege]
            pf += [(0, x, 1, y, GOLD), (1, y, 2, z, GOLD)]
            text = f"{'123'[x]} → {'abc'[y]} → {'XYZ'[z]},  also ({'123'[x]}, {'XYZ'[z]}) ∈ R ∘ S"
        else:
            M = [M[0], M[2]]
            pf = [(0, a, 1, c, blau) for a, _, c in wege]
            text = "R ∘ S = {(1, Y), (2, Y), (2, Z)}"
        ErklaerBild._spalten(s, r, t, kreide, M, pf)
        ErklaerBild._unten(s, r, text, dy=-30)

    @staticmethod
    def umkehr(s, r, t, u, kreide):
        um = int(t / 3) % 2 == 1
        R = [(0, 0), (1, 0), (1, 2)]
        pf = [(1, b, 0, a, GOLD) if um else (0, a, 1, b, (130, 185, 255)) for a, b in R]
        ErklaerBild._spalten(s, r, t, kreide, [("M", "123"), ("N", "abc")], pf)
        ErklaerBild._unten(s, r, "R⁻¹: alle Pfeile umgedreht" if um else "R", dy=-30)

    @staticmethod
    def ganze_zahlen(s, r, t, u, kreide):
        """ℤ abzählen: 0, 1, −1, 2, −2, … auf dem Zahlenstrahl hin und her."""
        folge = [0, 1, -1, 2, -2, 3, -3]
        k = min(7, 1 + int(t / 1.1))
        ort = lambda z: r.centerx + z * r.width / 7.4
        y = r.top + 120
        pygame.draw.line(s, kreide, (r.left, y), (r.right, y), 3)
        for z in range(-3, 4):
            pygame.draw.circle(s, GOLD if z in folge[:k] else kreide, (ort(z), y), 8)
            blit_txt(s, str(z).replace("-", "−"), 24, (ort(z), y + 30), kreide, "fett", "center")
        for i in range(k - 1):
            a, b = sorted((ort(folge[i]), ort(folge[i + 1])))
            h_ = 24 + (b - a) * 0.28
            pygame.draw.arc(s, (130, 185, 255), (a, y - 12 - h_, b - a, h_ * 2), 0, math.pi, 3)
        c = r.width / 8
        for j, kopf in enumerate(("ℕ", "ℤ")):
            blit_txt(s, kopf, 26, (r.left + c / 2, r.top + 210 + j * 44), GOLD, "titel", "center")
        for i in range(k):
            blit_txt(s, str(i + 1), 24, (r.left + c * (i + 1.5), r.top + 210), kreide, "fett", "center")
            blit_txt(s, str(folge[i]).replace("-", "−"), 24, (r.left + c * (i + 1.5), r.top + 254), (130, 185, 255), "fett", "center")

    @staticmethod
    def cantor(s, r, t, u, kreide):
        liste = ["14159", "71828", "50000", "33333", "61803"]
        k = min(5, int(t / 1.3))
        c = min(46, r.width / 8.5)
        for i, z in enumerate(liste):
            y = r.top + 24 + i * 44
            blit_txt(s, f"{i + 1}.", 20, (r.left + 14, y), GOLD, "fett", "center")
            blit_txt(s, "0,", 28, (r.left + c * 1.5, y), kreide, "fett", "center")
            for j, d in enumerate(z + "…"):
                p = (r.left + c * (j + 2.4), y)
                if i == j < k:
                    pygame.draw.circle(s, (190, 70, 70), p, 19)
                blit_txt(s, d, 28, p, WEISS if i == j else kreide, "fett", "center")
        y = r.top + 270
        pygame.draw.line(s, kreide, (r.left, y - 24), (r.right, y - 24), 2)
        blit_txt(s, "0,", 28, (r.left + c * 1.5, y), GOLD, "fett", "center")
        for j in range(k):
            blit_txt(s, str(int(liste[j][j]) % 8 + 1), 28, (r.left + c * (j + 2.4), y), GOLD, "fett", "center")
        if k == 5:
            ErklaerBild._unten(s, r, "Diese Zahl steht in keiner Zeile!")

    @staticmethod
    def uhr(s, r, t, u, kreide):
        """Zahlenkreis modulo 5: vorwärts bis 12, rückwärts bis −3."""
        pos = ErklaerBild._ring(r, 5, min(r.width * 0.3, 105))
        ph = int(t / 8) % 2
        z = min(12, int((t % 8) / 0.45)) if ph == 0 else -min(3, int((t % 8) / 1.2))
        for i, p in enumerate(pos):
            an = i == z % 5
            pygame.draw.circle(s, GOLD if an else (47, 111, 220), p, 28 if an else 23)
            blit_txt(s, str(i), 28, p, NAVY if an else WEISS, "titel", "center")
        m = (r.centerx, r.top + 24 + min(r.width * 0.3, 105))
        blit_txt(s, str(z).replace("-", "−"), 50, m, kreide, "titel", "center")
        ErklaerBild._unten(s, r, f"{str(z).replace('-', '−')} mod 5 = {z % 5}", dy=-20)

    @staticmethod
    def abelsch(s, r, t, u, kreide):
        """Tafel von (ℤ₄, +): gespiegelte Paare leuchten auf."""
        n, c = 4, min(60, r.width / 5.2)
        ort = lambda i, j: (r.left + c * (j + 1.5), r.top + c * (i + 1.5))
        paare = [(i, j) for j in range(n) for i in range(j)]
        a, b = paare[int(t / 1.5) % len(paare)]
        pygame.draw.line(s, (130, 185, 255), (r.left + c, r.top + c), (r.left + c * 5, r.top + c * 5), 3)
        for i in range(n):
            blit_txt(s, str(i), 26, (r.left + c * (i + 1.5), r.top + c / 2), GOLD, "titel", "center")
            blit_txt(s, str(i), 26, (r.left + c / 2, r.top + c * (i + 1.5)), GOLD, "titel", "center")
            for j in range(n):
                if (i, j) in ((a, b), (b, a)):
                    pygame.draw.circle(s, (60, 140, 80), ort(i, j), c * 0.42)
                blit_txt(s, str((i + j) % n), 26, ort(i, j), kreide, "titel", "center")
        blit_txt(s, "+", 26, (r.left + c / 2, r.top + c / 2), GOLD, "titel", "center")
        ErklaerBild._unten(s, r, f"{a} + {b} = {b} + {a} = {(a + b) % n} in ℤ₄", dy=10)


def haken_zeichnen(s, m, g, gut):
    """Grüner Haken oder rotes Kreuz."""
    x, y = m
    if gut:
        pygame.draw.lines(s, (120, 220, 140), False, [(x - g, y), (x - g * 0.25, y + g * 0.8), (x + g, y - g * 0.8)], 5)
    else:
        for v in (-1, 1):
            pygame.draw.line(s, (240, 110, 100), (x - g * 0.8, y - v * g * 0.8), (x + g * 0.8, y + v * g * 0.8), 5)


class Merkzettel(Szene):
    def __init__(self, app, lid):
        super().__init__(app)
        self.lid = lid
        self.w, self.lv = level_info(lid)
        self.musik = self.w["musik"]
        self.knoepfe = [Knopf((W // 2 - 180, H - 120, 360, 80), "Los geht's!",
                              lambda: app.wechsel(Tutorial(app) if lid == "TUT" else
                                                         Rennen(app, lid) if self.lv[5:6] == ("rennen",) else
                                                         Tunnel(app, lid) if self.lv[5:6] == ("tunnel",) else
                                                         Shooter(app, lid) if self.lv[5:6] == ("shooter",) else
                                                         GraphLauf(app, lid) if self.lv[5:6] == ("graphlauf",) else
                                                         Fangen(app, lid) if self.lv[5:6] == ("fangen",) else
                                                         Flappy(app, lid) if self.lv[5:6] == ("flappy",) else
                                                         GruppenSudoku(app, lid) if self.lv[5:6] == ("sudoku",) else
                                                         SiebRennen(app, lid) if self.lv[5:6] == ("sieb",) else
                                                         ProduktRennen(app, lid) if self.lv[5:6] == ("produkt",) else
                                                         GraphZeichnen(app, lid) if self.lv[5:6] == ("zeichnen",) else
                                                         Turm(app, lid) if lid in TURM_LEVEL else Level(app, lid)),
                              GRUEN, 34, taste=(pygame.K_RETURN, pygame.K_SPACE)),
                        Knopf((20, 20, 150, 60), "◀ Karte", lambda: app.wechsel(Karte(app)), GRAU, 24,
                              taste=(pygame.K_ESCAPE,))]
        einheit = erklaerungen.ZU_LEVEL.get(lid)
        if einheit:
            self.knoepfe.append(Knopf((30, H - 110, 300, 64), "▶ Erklärung ansehen",
                                      lambda: app.wechsel(Erklaerung(app, einheit, lambda: app.wechsel(Merkzettel(app, lid)))),
                                      (47, 111, 220), 24, taste=(pygame.K_e,)))
        if self.lv[4]:
            self.knoepfe.append(Knopf((W - 330, H - 110, 300, 64), "♪ Song zum Kapitel",
                                      lambda v=self.lv[4]: oeffnen(welten.VIDEO.format(v)), (138, 79, 209), 24))

    def update(self, dt):
        super().update(dt)
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)

    def zeichnen(self, s):
        himmel(s, self.w["farbe"], self.t * 30)
        r = pygame.Rect(140, 110, W - 280, 440)
        pygame.draw.rect(s, CREME, r, border_radius=24)
        pygame.draw.rect(s, self.w["farbe"], r, 6, border_radius=24)
        blit_txt(s, f"{self.w['name']}: {self.lv[1]}", 40, (r.centerx, r.top + 25), self.w["farbe"], "titel", "midtop")
        blit_txt(s, "MERKZETTEL", 20, (r.centerx, r.top + 80), GRAU, "fett", "midtop")
        stichpunkte(s, self.lv[3], pygame.Rect(r.left + 40, r.top + 120, r.width - 280, r.height - 140), 28)
        s.blit(anim("tafel").bild(self.t, 230, 6), (r.right - 210, r.bottom - 245))
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


# ---------------------------------------------------------------- Level (Jump & Run)
GRAV, SPRUNG, TEMPO = 2600, 1080, 400


CAMEO_NAMEN = {"turi": "TURI", "biber": "BUSY BEAVER", "ben": "BEN", "mia": "MIA", "kim": "KIM", "sam": "SAM",
               "lea": "LEA", "alex": "ALEX", "elif": "ELIF", "robin": "ROBIN", "kofi": "KOFI", "mei": "MEI"}
CAMEO_GEHEIM = {   # Easter Egg: neben der Figur ducken („kurz hinsetzen und zuhören“) verrät ein Geheimnis
    "turi": "Psst … auf meinem Band stehen alle De-Morgan-Regeln. Spickzettel? Nein: Merkzettel!",
    "biber": "Okay, eine Sekunde Pause. … Genug! Weiter geht's!",
    "ben": "Mein Geheimtrick: Ich rechne erst ein Beispiel mit n = 3 – dann sehe ich das Muster.",
    "mia": "Ich sammle Gegenbeispiele. Mein Lieblingsstück: die leere Menge. Passt in jede Sammlung.",
    "kim": "Ich singe Wahrheitstafeln unter der Dusche. w-w-f-w … das ist die Implikation!",
    "sam": "Ich hab das Skript dreimal gelesen. Beim dritten Mal hab ich Fußnote 7 verstanden.",
    "lea": "Ich zeichne jedes Haus vom Nikolaus ohne abzusetzen. Sogar mit verbundenen Augen.",
    "alex": "Ich fange morgen an zu lernen. Ganz bestimmt. Das gilt für alle Morgen … ∀ Morgen: morgen.",
    "elif": "Ich hab mal in einem fertigen Beweis eine Lücke gefunden. Es war mein eigener.",
    "robin": "Ich male zu jeder Aufgabe erst ein Bild. Mein Skript sieht aus wie ein Comic.",
    "kofi": "Beim Musikhören zähle ich Grade. Ein Takt, ein Knoten. Klappt erstaunlich gut.",
    "mei": "Ich hab für jede Teilmenge meiner Stifte eine Schublade. Das sind 2⁶ = 64 Schubladen.",
}
CAMEO_SPRUECHE = {
    "biber": ["Keine Zeit! Ich muss noch so viele Einsen schreiben!", "Nagen, nagen, nagen … und dann halten? Mal sehen!",
              "Ich bin der fleißigste Biber der Theoretischen Informatik!"],
    "ben": ["Ich hab eine Idee! … ah nee, doch nicht.", "Kontraposition rettet Leben. Oder zumindest Beweise.",
            "Hast du schon den Teleporter gefunden?"],
    "mia": ["Ich finde jedes Gegenbeispiel!", "Eine Aussage für alle n? Zeig mal den Beweis.",
            "Tipp: Erst die Definition nachschlagen!"],
    "kim": ["Wahrheitstafeln sind wie Musik – nur mit w und f.", "Keep calm and check all 2ⁿ rows!",
            "Lauf in mich rein – ich hab Bits für dich!"],
    "sam": ["Ich hab das Skript dreimal gelesen. Mindestens.", "Induktionsbasis nicht vergessen!",
            "Fun Fact: ∅ ⊆ jede Menge."],
    "lea": ["Graphen sind überall – sogar in der Mensa-Schlange.", "Jede Kante genau einmal? Klingt nach Eulertour!",
            "Viel Erfolg bei der Klausur!"],
    "alex": ["Ich lern mit dem Droiden, und du?", "Bijektiv heißt: jeder findet genau einen Partner.",
             "Pause machen ist auch wichtig!"],
    "elif": ["„Trivial“ ist keine Begründung!", "Ich finde in jedem Beweis die Lücke. Meistens freundlich.",
             "Erst verstehen, dann aufschreiben. Dann nochmal lesen."],
    "robin": ["Mal's dir auf! Pfeile helfen fast immer.", "Ein Baum hat keinen Kreis. Und trotzdem Blätter!",
              "Steckst du fest? Such dir einen anderen Weg!"],
    "kofi": ["Erst zählen, dann rechnen.", "Grade zusammenzählen – die Summe ist immer gerade!",
             "Kopfhörer auf, Graph zeichnen, fertig."],
    "mei": ["Die leere Menge zählt auch!", "|P(M)| = 2^|M|. Einfach, oder?", "Erst die Definition, dann der Beweis."],
}


def teleporter_zeichnen(s, x, boden, stil, benutzt, t, name):
    """Beam-Teleporter in drei Bauarten; benutzt = abgeschaltet (grau)."""
    farbe = (120, 230, 255) if not benutzt else (120, 130, 140)
    if stil == "ufo":
        y = boden - 230 + math.sin(t * 2) * 8
        if not benutzt:
            kegel = pygame.Surface((260, 240), pygame.SRCALPHA)
            a = 70 + int(30 * math.sin(t * 5))
            pygame.draw.polygon(kegel, (150, 240, 255, a), [(105, 0), (155, 0), (250, 240), (10, 240)])
            s.blit(kegel, (x - 130, y + 10))
        pygame.draw.ellipse(s, (150, 160, 180), (x - 90, y - 8, 180, 40))
        pygame.draw.ellipse(s, (90, 100, 120), (x - 90, y - 8, 180, 40), 3)
        pygame.draw.ellipse(s, (190, 240, 255) if not benutzt else (150, 160, 170), (x - 42, y - 38, 84, 50))
        for i in range(5):
            an = not benutzt and int(t * 6 + i) % 2
            pygame.draw.circle(s, GOLD if an else (80, 80, 90), (int(x - 60 + i * 30), int(y + 14)), 6)
        pygame.draw.ellipse(s, farbe, (x - 70, boden - 10, 140, 22), 3)
        top = y - 70
    elif stil == "portal":
        cy = boden - 110
        for i in range(10):
            w0 = t * 3 + i * 0.63
            c = pygame.Color(0)
            c.hsva = ((200 + i * 15 + t * 60) % 360 if not benutzt else 0, 60 if not benutzt else 0, 100 if not benutzt else 55, 100)
            pygame.draw.arc(s, c, (x - 70 + i * 3, cy - 110 + i * 4, 140 - i * 6, 220 - i * 8), w0, w0 + 2.2, 5)
        if not benutzt:
            innen = pygame.Surface((110, 190), pygame.SRCALPHA)
            pygame.draw.ellipse(innen, (120, 200, 255, 90 + int(40 * math.sin(t * 4))), innen.get_rect())
            s.blit(innen, (x - 55, cy - 95))
        pygame.draw.rect(s, (90, 90, 110), (x - 80, boden - 6, 160, 14), border_radius=6)
        top = cy - 120
    else:                                                # "pad": Plattform mit Ringen und Hologramm-Funken
        pygame.draw.ellipse(s, (70, 75, 95), (x - 85, boden - 18, 170, 38))
        pygame.draw.ellipse(s, (130, 140, 170), (x - 85, boden - 24, 170, 34))
        pygame.draw.ellipse(s, farbe, (x - 62, boden - 18, 124, 22), 4)
        if not benutzt:
            for j in range(4):
                u = (t * 0.8 + j / 4) % 1
                w_ = int(124 * (1 - u * 0.4))
                rr = pygame.Rect(0, 0, w_, max(6, int(22 * (1 - u * 0.4))))
                rr.center = (x, boden - 8 - u * 200)
                ring = pygame.Surface(rr.size, pygame.SRCALPHA)
                pygame.draw.ellipse(ring, (150, 240, 255, int(220 * (1 - u))), ring.get_rect(), 3)
                s.blit(ring, rr)
            for j in range(10):
                u = (t * 0.6 + j * 0.137) % 1
                pygame.draw.circle(s, (220, 250, 255), (int(x + math.sin(j * 2.3 + t) * 45), int(boden - 10 - u * 220)), 2)
        top = boden - 230
    if not benutzt:
        blit_txt(s, "BEAM-BONUS", 18, (x, top - 34 + math.sin(t * 3) * 5), (120, 230, 255), "titel", "center")
        blit_txt(s, name, 22, (x, top - 10 + math.sin(t * 3) * 5), GOLD, "titel", "center")


SPIEGEL_LEVEL = {"L4", "G6"}                         # nur zweimal als Gag


class Level(Szene):
    def __init__(self, app, lid):
        super().__init__(app)
        self.lid = lid
        self.w, self.lv = level_info(lid)
        self.musik = self.w["musik"]
        self.boss = lid.startswith("BOSS")
        self.gids = self.lv[2]
        self.r = neuer_zufall()
        self.geloeste_typen, self.gestellt = set(), set()
        self.herzen = app.sp.d["herzen"]
        self.max_herzen = self.herzen
        self.fehler = 0
        self.bits = 0
        self.bauen()
        bs = sorted(self.boeden, key=lambda b: b.x)       # manchmal: in einer Lücke wartet unten ein Trampolin
        luecken = [(a.right, b.x) for a, b in zip(bs, bs[1:]) if b.x - a.right > 60]
        self.hoehle = self.r.choice(luecken) if luecken and self.r.random() < 0.5 else None
        self.hoehle_t = None
        if getattr(self, "geheim", None):              # Geheimgang nicht neben ein Terminal legen
            for b in self.boeden:
                for x in range(b.x + 150, b.right - 150, 70):
                    if all(abs(x - st["x"]) > 250 for st in self.stationen) and x > 500:
                        self.geheim[0] = x
                        break
                else:
                    continue
                if self.r.random() < 0.5:
                    break
        self.px, self.py = 120.0, self.boden_y - 1
        self.vx = self.vy = 0.0
        self.am_boden = False
        self.coyote = self.puffer = 0.0
        self.blick = 1
        self.unverwundbar = 0.0
        self.sicher = (self.px, self.py)
        self.kamera = 0.0
        self.meldung = (f"{self.lv[1]}: Löse alle Terminals!", 3.0)
        self.spiegel = lid in SPIEGEL_LEVEL                  # Gag: Spiegelwelt, man läuft nach links
        if self.spiegel:
            self.meldung = (f"{self.lv[1]}: SPIEGELWELT! Hier läuft alles andersherum ←", 4.0)
        self.fertig = False
        self.serie = 0
        self.duckt = False
        self.flieger = []
        self.flieger_takt = 4.0
        self.begleiter = begleiter_liste(app.sp)
        self.sidekick = self.begleiter[0] if self.begleiter else None
        self.schild = "idee" in self.begleiter
        sp_ = app.sp
        self.booster = sp_.d.get("booster", 0) > 0 and lid != "TUT"
        if self.booster:
            sp_.d["booster"] -= 1                        # Bit-Booster: dieses Level zählen gesammelte Bits doppelt
        self.chance = sp_.d.get("chance", 0) > 0 and lid != "TUT"
        self.sam_tipp = "streber" in self.begleiter
        self.sk_pos = [self.px - 90, self.py]
        self.sk_posen = [[self.px - 90 - i * 70, self.py] for i in range(len(self.begleiter))]
        self.partikel = []
        self.links_druck = 0.0
        self.still = 0.0
        self.huepfer = []

    def terminal_zahl(self):
        """Mehr Aufgabentypen, mehr Terminals: 4 bis 6, beim Boss immer 6."""
        return 6 if self.boss else max(4, min(6, len(self.gids)))

    def gid_fuer(self, stufe_max):
        """Aufgabentyp fürs nächste Terminal: zuerst Typen, die in diesem Level noch nicht gelöst wurden."""
        gids = self.gids
        if self.boss and not self.w.get("boss"):         # Welten mit Klausurliste: alle daraus, auch leichte
            gids = [g for g in gids if aufgaben.GEN[g][1] >= 2] or gids
        kand = [g for g in gids if aufgaben.GEN[g][1] <= stufe_max] or list(gids)
        return gid_wahl(self.app.sp, [g for g in kand if g not in self.geloeste_typen] or kand, self.r)

    def bauen(self):
        r = self.r
        n_st = self.terminal_zahl()
        self.boden_y = H - 110
        self.laenge = 1400 + n_st * 1100
        self.boeden, self.plattformen, self.bits_pos, self.gegner, self.stationen = [], [], [], [], []
        x = 0
        st_x = [700 + i * (self.laenge - 1300) / max(1, n_st - 1) for i in range(n_st)] if n_st > 1 else [900]
        while x < self.laenge:
            seg = r.randint(500, 900)
            if any(x - 200 < sx < x + seg + 200 for sx in st_x) or x == 0:
                seg = max(seg, 700)
            self.boeden.append(pygame.Rect(x, self.boden_y, seg, H - self.boden_y))
            if seg > 600 and x > 300 and r.random() < 0.6:
                self.gegner.append({"x": x + seg * 0.5, "x0": x + 80, "x1": x + seg - 80, "v": r.choice([-90, 90]), "tot": 0})
            x += seg
            if x < self.laenge - 400:
                gap = r.randint(100, 190)
                if not any(x - 150 < sx < x + gap + 150 for sx in st_x):
                    x += gap
        for b in self.boeden:                            # Plattformen mit Bits darüber
            for k in range(max(1, b.width // 450)):
                if r.random() < 0.7:
                    pw = r.randint(140, 220)
                    px = b.x + r.randint(40, max(41, b.width - pw - 40))
                    py = self.boden_y - r.choice([120, 140, 160])
                    self.plattformen.append(pygame.Rect(px, py, pw, 26))
                    for i in range(3):
                        self.bits_pos.append([px + 30 + i * (pw - 60) / 2, py - 40, r.choice("01")])
            for i in range(0, b.width - 100, 160):
                if r.random() < 0.35:
                    self.bits_pos.append([b.x + 80 + i, self.boden_y - 45, r.choice("01")])
        for i, sx in enumerate(st_x):
            self.stationen.append({"x": sx, "geloest": False, "stufe": 1 + min(2, i * 3 // n_st), "sperre": 0})
        self.katze_st = self.r.choice(self.stationen) if self.stationen and self.r.random() < 0.6 else None
        self.tor = pygame.Rect(self.laenge - 220, self.boden_y - 200, 40, 200)
        self.ziel_x = self.laenge - 120
        b = r.choice([b for b in self.boeden if b.width > 600 and b.x > 400] or self.boeden)
        self.geheim = [b.x + b.width * 0.3, 0.0, False]   # x, Duckzeit, gefunden
        self.teleporter = None                           # Beam-Minispiel: [x, benutzt]
        kand = [bd for bd in self.boeden if bd.width > 500 and 500 < bd.x < self.laenge - 800
                and not any(bd.x - 150 < st["x"] < bd.right + 150 for st in self.stationen)]
        if kand and not self.boss and r.random() < 0.7:
            bd = r.choice(kand)
            spiele = [Dosenwerfen, Darts, HauDenLukas, Ballons, WhacABug, FormelMemory, BlitzWahrheit, SockenSchubfach,
                      BegriffeBlitz]
            self.teleporter = [bd.x + bd.width * 0.7, False, r.choice(spiele), r.choice(["pad", "portal", "ufo"])]
        # Gastauftritt: eine Figur aus dem Team (oder Turi / Busy Beaver aus der Theoretischen Informatik)
        self.cameo = None
        kand = [bd for bd in self.boeden if bd.width > 400 and 300 < bd.x < self.laenge - 600]
        if kand and r.random() < 0.8:
            bd = r.choice(kand)
            wer = r.choice(["turi", "biber", *STUDIS])
            spruch = r.choice(self.lv[3]) if wer == "turi" and self.lv[3] else r.choice(CAMEO_SPRUECHE[wer])
            self.cameo = {"wer": wer, "x": bd.x + bd.width * 0.4, "x0": bd.x + 60, "x1": bd.right - 60, "dir": 1,
                          "spruch": spruch, "getroffen": False}
        self.boeden.append(pygame.Rect(self.laenge - 400, self.boden_y, 600, H - self.boden_y))
        # Parcours: Kriechtunnel (nur geduckt passierbar) und Treppen (hoch und wieder runter)
        self.decken, self.stufen = [], []
        frei = lambda a, b: not any(a - 200 < st["x"] < b + 200 for st in self.stationen) and \
            not (self.teleporter and a - 200 < self.teleporter[0] < b + 200) and \
            not (self.cameo and a - 150 < self.cameo["x"] < b + 150) and \
            not any(p.right > a - 40 and p.left < b + 40 for p in self.plattformen)
        for bd in [b for b in self.boeden if b.width > 520 and 300 < b.x < self.laenge - 700]:
            wahl = r.random()
            if wahl < 0.4:
                laenge = r.randint(240, 380)
                x0 = bd.x + r.randint(60, bd.width - laenge - 60)
                if frei(x0, x0 + laenge):
                    self.decken.append(pygame.Rect(x0, self.boden_y - 190, laenge, 190 - 66))
                    self.bits_pos += [[x0 + 40 + i * (laenge - 80) / 3, self.boden_y - 30, "01"[i % 2]] for i in range(4)]
                    continue
            if wahl > 0.45:
                n, sb, sh = r.randint(2, 4), 56, 30
                breite = 2 * n * sb + 160
                if bd.width > breite + 120:
                    x0 = bd.x + r.randint(60, bd.width - breite - 60)
                    if frei(x0, x0 + breite):
                        for i in range(n):
                            h_ = (i + 1) * sh
                            self.stufen.append(pygame.Rect(x0 + i * sb, self.boden_y - h_, sb, h_))
                            self.stufen.append(pygame.Rect(x0 + breite - (i + 1) * sb, self.boden_y - h_, sb, h_))
                        self.stufen.append(pygame.Rect(x0 + n * sb, self.boden_y - n * sh, breite - 2 * n * sb, n * sh))
                        self.bits_pos += [[x0 + n * sb + 30 + i * 50, self.boden_y - n * sh - 45, "01"[i % 2]] for i in range(3)]
        # Leitern zu hohen Plattformen (zu hoch zum Springen): oben warten Bits
        self.leitern = []
        for bd in r.sample(self.boeden[1:-1], len(self.boeden[1:-1])):
            if len(self.leitern) >= 2 or bd.width < 560 or not 300 < bd.x < self.laenge - 700:
                continue
            lx = bd.x + r.randint(80, bd.width - 380)
            if frei(lx - 40, lx + 300) and not any(d.right > lx - 60 and d.left < lx + 320 for d in self.decken + self.stufen):
                hoch = self.boden_y - r.choice([290, 320])
                self.plattformen.append(pygame.Rect(lx - 20, hoch, 300, 26))
                self.leitern.append(pygame.Rect(lx, hoch, 46, self.boden_y - hoch))
                self.bits_pos += [[lx + 70 + i * 50, hoch - 40, "01"[i % 2]] for i in range(4)]
        self.kletter = 0
        # Saison: Ostereier verstecken bzw. Schneemänner aufstellen
        thema = self.app.sp.d.get("thema")
        self.eier, self.schneemaenner = [], []
        if thema == "ostern":
            orte = [(p.centerx + r.randint(-40, 40), p.top - 30) for p in self.plattformen] + \
                   [(b.x + r.randint(80, max(81, b.width - 80)), self.boden_y - 20) for b in self.boeden[1:-1]]
            for i, (ex, ey) in enumerate(r.sample(orte, min(3, len(orte)))):
                self.eier.append([ex, ey, 1 + (i + r.randint(0, 3)) % 4, False])
        elif thema == "weihnacht":
            self.schneemaenner = [b.x + b.width // 2 for b in self.boeden[1:-1] if b.width > 600 and r.random() < 0.5]
        # Pfadfinder-Fund: ein verstecktes Kompass-Symbol an kniffliger Stelle
        self.fund = None
        orte = [(d.right - 40, self.boden_y - 30) for d in self.decken] + \
               [(st.centerx, st.top - 260) for st in self.stufen if st.width > 100] + \
               [(p.centerx, p.top - 230) for p in self.plattformen]
        if orte and r.random() < 0.75:
            self.fund = list(r.choice(orte)) + [False]

    def klettern(self, neu, ducken, laeuft=False):
        """Leiter: unten springen = automatisch hochklettern, oben ducken = wieder runter, im Sprung anspringen = festhalten.
        In der Nähe zieht die Leiter den Droiden sanft zur Mitte (magnetisch). True, solange geklettert wird."""
        lei = next((l for l in getattr(self, "leitern", []) if l.left - 50 < self.px < l.right + 50
                    and l.top - 4 <= self.py <= l.bottom + 4), None)
        if lei is None:
            self.kletter = 0
            return False
        if not self.kletter:
            if self.am_boden and not laeuft and abs(self.px - lei.centerx) > 2:    # Magnet: zur Leitermitte ziehen
                self.px += (lei.centerx - self.px) * 0.18
            nah = abs(self.px - lei.centerx) < 40
            if not self.am_boden and nah and lei.top + 10 < self.py < lei.bottom - 10:
                self.kletter = -1                        # angesprungen: festhalten und weiter hoch
            elif neu and self.am_boden and self.py > lei.top + 20:
                self.kletter = -1
            elif ducken and self.am_boden and abs(self.py - lei.top) < 4:
                self.kletter = 1
                self.py += 6                             # unter die Plattformkante, damit er nicht dort landet
            if self.kletter and not getattr(self, "leiter_tipp", False):
                self.leiter_tipp = True
                self.meldung = ("Leiter: unten springen = hoch, oben ducken = runter", 2.5)
        if not self.kletter:
            return False
        self.px += (lei.centerx - self.px) * 0.3
        self.vx, self.vy = 0, 330 * self.kletter
        if self.kletter < 0 and self.py <= lei.top + 2:  # oben angekommen
            self.py, self.vy, self.kletter = lei.top, 0, 0
            self.am_boden = True
        elif self.kletter > 0 and self.py >= lei.bottom - 2:
            self.kletter = 0
        return True

    def wiedereinstieg(self):
        """Nach einem Sturz: auf dem zuletzt betretenen Boden, mit Abstand zu beiden Kanten (nie über dem Loch)."""
        x, y = self.sicher
        b = next((b for b in self.boeden if b.left - 24 <= x <= b.right + 24 and abs(b.top - y) < 6), None)
        if b is not None:
            rand = min(110, b.width / 2)
            x = max(b.left + rand, min(b.right - rand, x))
        return x, y - 5

    def solide(self):
        s = list(self.boeden) + getattr(self, "decken", []) + getattr(self, "stufen", [])   # Plattformen: nur von oben
        if not all(st["geloest"] for st in self.stationen):
            s = s + [self.tor]
        return s

    def schaden(self, grund):
        if self.unverwundbar > 0:
            return
        if self.schild:
            self.schild = False
            self.unverwundbar = 1.0
            self.meldung = ("Pixel fängt den Treffer ab!", 2.0)
            self.app.klang.spiel("plopp")
            return
        if self.app.sp.d.get("god"):
            self.meldung = ("God Mode: kein Schaden", 1.0)
            self.unverwundbar = 0.5
            return
        self.herzen -= 1
        self.app.klang.spiel("aua")
        self.unverwundbar = 1.5
        self.meldung = (grund, 2.0)
        if self.herzen <= 0:
            self.app.wechsel(Ergebnis(self.app, self, False))

    def steuerung(self):
        ein = self.app.ein
        k = pygame.key.get_pressed()
        links = k[pygame.K_LEFT] or k[pygame.K_a]
        rechts = k[pygame.K_RIGHT] or k[pygame.K_d]
        sprung = k[pygame.K_SPACE] or k[pygame.K_UP] or k[pygame.K_w]
        neu_sprung = any(e.key in (pygame.K_SPACE, pygame.K_UP, pygame.K_w) for e in ein.tasten)
        ducken = k[pygame.K_DOWN] or k[pygame.K_s]
        if ein.touch and self.app.sp.d.get("steuerung", "wischen") == "wischen":
            # Halten rechts/links = laufen, nach oben wischen = springen (halten = höher), nach unten = ducken
            # Laufen: jeder gehaltene Finger (auch einer, der gerade hochgewischt hat), außer beim Ducken
            # (frisch aufgesetzte Finger < 0,15 s zählen noch nicht – das könnte ein Tipp zum Springen sein)
            jetzt = pygame.time.get_ticks()
            frei = [p for k_, p in ein.zeiger.items() if ein.wisch.get(k_) != "runter" and p[1] > 90
                    and jetzt - ein.zeit.get(k_, 0) > 150]
            l_, r_ = any(p[0] < W / 2 for p in frei), any(p[0] >= W / 2 for p in frei)
            if l_ != r_:
                self.lauf_richtung, self.lauf_zeit = (-1 if l_ else 1), self.t
            elif not frei and self.t - getattr(self, "lauf_zeit", -9) < 0.12:
                # kurz losgelassen (z. B. zum Tippen mit demselben Finger): Richtung beibehalten
                l_, r_ = self.lauf_richtung < 0, self.lauf_richtung > 0
            if not self.am_boden and getattr(self, "lauf_im_sprung", 0):
                l_, r_ = self.lauf_im_sprung < 0, self.lauf_im_sprung > 0
            links, rechts = links or l_, rechts or r_
            sprung = sprung or "hoch" in ein.wisch.values()
            neu_sprung = neu_sprung or "hoch" in ein.wisch_neu or "tipp" in ein.tipp_neu   # tippen = springen
            if "tipp" in ein.tipp_neu:                   # Tipp wirkt wie ein voll gehaltener Sprung
                self.tipp_bis = self.t + 0.35
                # aus dem Lauf heraus: Richtung bis zur Landung halten
                self.lauf_im_sprung = (rechts - links) if (rechts != links) else 0
            sprung = sprung or self.t < getattr(self, "tipp_bis", 0)
            if "doppel" in ein.tipp_neu:                 # doppelt tippen = kurz ducken
                self.duck_bis = self.t + 0.8
            ducken = ducken or "runter" in ein.wisch.values() or self.t < getattr(self, "duck_bis", 0)
        elif ein.touch:
            tl, tr, ts, td = self.touch_rects()
            links = links or ein.gedrueckt(tl)
            rechts = rechts or ein.gedrueckt(tr)
            sprung = sprung or ein.gedrueckt(ts)
            ducken = ducken or ein.gedrueckt(td)
            neu_sprung = neu_sprung or any(ts.collidepoint(p) for p in ein.tipps)
        if any(e.key == pygame.K_ESCAPE for e in ein.tasten):
            self.app.wechsel(Karte(self.app))
        if getattr(self, "spiegel", False):              # Spiegelwelt: sichtbar links = intern rechts
            links, rechts = rechts, links
        return links, rechts, sprung, neu_sprung, ducken

    def touch_rects(self):
        g = 120
        return (pygame.Rect(20, H - g - 20, g, g), pygame.Rect(40 + g, H - g - 20, g, g),
                pygame.Rect(W - g - 40, H - g - 20, g + 20, g), pygame.Rect(W - 2 * g - 60, H - g - 20, g, g))

    def update(self, dt):
        super().update(dt)
        dt = min(dt, 1 / 30)
        if getattr(self, "grundkurs_anbieten", False):
            self.grundkurs_anbieten = False
            self.app.ueberlagern(Angebot(self.app, self))
            return
        if self.hoehle_t is not None:                    # Fahrt ins Erdreich und Trampolin-Katapult
            self.hoehle_t += dt
            if self.hoehle_t > 3.4:
                self.hoehle_t = None
                a, b = self.hoehle
                self.hoehle = None
                self.px, self.py = b + 70, self.boden_y - 320
                self.vx, self.vy, self.blick = 0, -300, 1
                self.unverwundbar = 2.0
                self.bits += 15
                self.app.sp.ei("Trampolin")
                self.meldung = ("Trampolin im Erdreich: zurück ins Spiel katapultiert! +15 Bits", 3.5)
            return
        links, rechts, sprung, neu, ducken = self.steuerung()
        self.starr = max(0, getattr(self, "starr", 0) - dt)
        if self.starr:                                   # kurz nach dem Wiedereinstieg: gehaltene Tasten nicht übernehmen
            links = rechts = sprung = neu = ducken = False
        if self.klettern(neu, ducken, links or rechts):
            links = rechts = neu = ducken = False
            sprung = True
        if self.am_boden and self.vy >= 0 and not neu:
            self.lauf_im_sprung = 0
        self.easter_eggs(dt, links, rechts, neu)
        unter_decke = any(d.left - 23 < self.px < d.right + 23 and d.bottom <= self.py - 40 for d in getattr(self, "decken", []))
        self.duckt = (ducken and self.am_boden) or unter_decke
        if unter_decke and not getattr(self, "kriech_tipp", False):
            self.kriech_tipp = True
            self.meldung = ("Kriechen: ducken (↓ / nach unten wischen) und weiterlaufen!", 2.5)
        ziel = (rechts - links) * TEMPO * (0.35 if self.duckt else 1) * (1.15 if "rentier" in self.begleiter else 1)
        self.vx += (ziel - self.vx) * min(1, dt * (12 if ziel else 30))   # loslassen = schnell stehen
        if ziel:
            self.blick = 1 if ziel > 0 else -1
        self.puffer = 0.14 if neu else max(0, self.puffer - dt)
        self.coyote = 0.1 if self.am_boden else max(0, self.coyote - dt)
        if self.puffer > 0 and self.coyote > 0:
            self.vy = -SPRUNG
            self.puffer = self.coyote = 0
            self.app.klang.spiel("sprung")
        if not sprung and self.vy < -350:
            self.vy = -350                               # kurzer Druck = kleiner Sprung
        if not self.kletter:
            self.vy = min(self.vy + GRAV * dt, 1600)
        pw, ph = 46, (54 if self.duckt else 92)
        solide = self.solide()
        self.px += self.vx * dt                          # erst x, dann y auflösen
        r = pygame.Rect(self.px - pw / 2, self.py - ph, pw, ph)
        for b in solide:
            if r.colliderect(b) and b in getattr(self, "stufen", []) and r.bottom - b.top <= 34:
                self.py = b.top                              # Treppenstufe: einfach hochsteigen
                r.bottom = b.top
                continue
            if r.colliderect(b):
                if self.vx > 0:
                    r.right = b.left
                elif self.vx < 0:
                    r.left = b.right
                self.px, self.vx = r.centerx, 0
        self.px = max(30, self.px)
        alt_fuss = self.py
        self.py += self.vy * dt
        if self.vy >= 0 and not self.kletter:            # von oben auf Plattform: landen; von unten: durchspringen
            for p in self.plattformen:
                if alt_fuss <= p.top + 1 and self.py >= p.top and p.left < self.px + pw / 2 and self.px - pw / 2 < p.right:
                    self.py, self.vy = p.top, 0
        r = pygame.Rect(self.px - pw / 2, self.py - ph, pw, ph)
        self.am_boden = False
        for b in solide:
            if r.colliderect(b):
                if self.vy > 0:
                    r.bottom = b.top
                    self.am_boden = True
                elif self.vy < 0:
                    r.top = b.bottom
                self.py, self.vy = r.bottom, 0
        fuss = pygame.Rect(self.px - pw / 2, round(self.py) - ph + 1, pw, ph)   # 1 px tiefer: steht er auf etwas?
        if self.vy >= 0 and (any(fuss.colliderect(b) for b in solide) or any(
                abs(self.py - p.top) < 1.5 and p.left < self.px + pw / 2 and self.px - pw / 2 < p.right for p in self.plattformen)):
            self.am_boden = True
        if self.am_boden and any(b.collidepoint(self.px, self.py + 2) for b in self.boeden):
            self.sicher = (self.px, self.py)
        if self.hoehle and self.py > H + 20 and self.hoehle[0] - 30 < self.px < self.hoehle[1] + 30:
            self.hoehle_t = 0.0
            self.app.klang.spiel("plopp")
        elif self.py > getattr(self, "welt_h", H) + 150:   # in die Lücke gefallen
            self.schaden("Abgestürzt! Ein Herz weg.")
            self.px, self.py = self.wiedereinstieg()
            self.vx = self.vy = 0
            self.puffer = 0
            self.starr = 0.5
        self.unverwundbar = max(0, self.unverwundbar - dt)
        tp = getattr(self, "teleporter", None)
        if tp and not tp[1] and self.am_boden and abs(self.px - tp[0]) < 45:
            tp[1] = True                                 # Beam! → Minispiel als Overlay, danach geht es hier weiter
            self.app.klang.spiel("beam")
            self.beam_t = self.t

            def zurueck(bits):
                self.bits += bits
                self.meldung = (f"Zurückgebeamt: +{bits} Bits!", 2.5)
            self.app.ueberlagern(tp[2](self.app, zurueck))
        c = getattr(self, "cameo", None)
        if c:
            if c["wer"] == "biber":                     # der Busy Beaver ist immer beschäftigt
                c["x"] += c["dir"] * 160 * dt
                if not c["x0"] < c["x"] < c["x1"]:
                    c["dir"] *= -1
                    c["x"] = max(c["x0"], min(c["x1"], c["x"]))
            if c["getroffen"] and self.duckt and abs(self.px - c["x"]) < 90 and not c.get("geheim"):
                c["sitz"] = c.get("sitz", 0) + dt
                if c["sitz"] > 1.0:
                    c["geheim"] = True
                    sp = self.app.sp
                    if sp.ei(f"Geheimnis: {CAMEO_NAMEN[c['wer']]}"):
                        c["spruch"] = CAMEO_GEHEIM[c["wer"]]
                        self.meldung = (f"Geheimnis von {CAMEO_NAMEN[c['wer']]} gelüftet! +25 Bits", 3.0)
                    else:
                        c["spruch"] = CAMEO_GEHEIM[c["wer"]]
                    c["spruch_t"] = self.t
                    if all(f"Geheimnis: {n}" in sp.d["eier"] for n in CAMEO_NAMEN.values()) and sp.abzeichen("Vertrauensperson"):
                        self.meldung = ("Alle Geheimnisse gehört! Abzeichen: Vertrauensperson", 4.0)
            if not c["getroffen"] and abs(self.px - c["x"]) < 70 and abs(self.py - self.boden_y) < 160:
                c["getroffen"] = True
                self.bits += 5
                self.app.klang.spiel("richtig")
                self.meldung = (f"{CAMEO_NAMEN[c['wer']]} gibt dir +5 Bits!", 2.5)
        # Begleiter folgt mit Verzögerung; Kim zieht Bits an
        for i, pos in enumerate(getattr(self, "sk_posen", [])):    # Begleiter folgen hintereinander
            zx, zy = self.px - (85 + 75 * i) * self.blick, self.py
            pos[0] += (zx - pos[0]) * min(1, dt * (4 - i * 0.8))
            pos[1] += (zy - pos[1]) * min(1, dt * 6)
        if self.sidekick:
            self.sk_pos = self.sk_posen[0]
            if "kim" in self.begleiter:
                for b in self.bits_pos:
                    if abs(b[0] - self.px) < 220 and abs(b[1] - self.py) < 260:
                        b[0] += (self.px - b[0]) * min(1, dt * 5)
                        b[1] += (self.py - 46 - b[1]) * min(1, dt * 5)
        spur = self.app.sp.d.get("spur", "keine")
        if spur != "keine" and abs(self.vx) > 60 and self.r.random() < 0.6:
            self.partikel.append([self.px - 20 * self.blick, self.py - self.r.uniform(10, 70), self.r.uniform(-40, 40),
                                  self.r.uniform(-60, 0), 0.8, self.r.choice("01")])
        for q in self.partikel:
            q[0] += q[2] * dt
            q[1] += q[3] * dt
            q[4] -= dt
        self.partikel = [q for q in self.partikel if q[4] > 0]
        # Bits einsammeln
        for b in self.bits_pos[:]:
            if abs(b[0] - self.px) < 40 and abs(b[1] - (self.py - 46)) < 60:
                self.bits_pos.remove(b)
                self.bits += 1
                self.app.klang.spiel("bit")
        # Gegner: Kopfrauch-Droiden laufen hin und her; von oben drauf springen besiegt sie
        for g in self.gegner:
            if g["tot"]:
                g["tot"] = max(0, g["tot"] - dt) or -1
                continue
            g["x"] += g["v"] * dt
            if not g["x0"] < g["x"] < g["x1"]:
                g["v"] *= -1
                g["x"] = min(max(g["x"], g["x0"]), g["x1"])
            gr = pygame.Rect(g["x"] - 35, self.boden_y - 80, 70, 80)
            if gr.colliderect(pygame.Rect(self.px - 23, self.py - 92, 46, 92)):
                if self.vy > 100 and self.py < gr.top + 30:
                    g["tot"] = 0.6
                    self.vy = -650
                    self.bits += 5
                    self.app.klang.spiel("plopp")
                    self.meldung = ("Verwirrung besiegt! +5 Bits", 1.5)
                else:
                    self.schaden("Ein Bug hat dich erwischt! Ein Herz weg.")
                    self.vx = -self.blick * 500
                    self.vy = -400
        self.gegner = [g for g in self.gegner if g["tot"] != -1]
        for e in getattr(self, "eier", []):
            if not e[3] and abs(e[0] - self.px) < 45 and abs(e[1] - (self.py - 40)) < 70:
                e[3] = True
                self.bits += 10
                self.app.klang.spiel("richtig")
                sp_ = self.app.sp
                sp_.d["ostereier"] = sp_.d.get("ostereier", 0) + 1
                rest = sum(1 for x in self.eier if not x[3])
                self.meldung = (f"Osterei gefunden! +10 Bits" + (f" · noch {rest}" if rest else " · alle gefunden!"), 2.5)
                if sp_.d["ostereier"] >= 12 and sp_.abzeichen("Ostereier-Profi"):
                    self.meldung = ("12 Ostereier gefunden! Abzeichen: Ostereier-Profi", 3.5)
        f = getattr(self, "fund", None)
        if f and not f[2] and abs(f[0] - self.px) < 45 and abs(f[1] - (self.py - 46)) < 70:
            f[2] = True
            sp = self.app.sp
            sp.d["funde"] = sp.d.get("funde", 0) + 1
            n = sp.d["funde"]
            self.bits += 15
            self.app.klang.spiel("tor")
            text_ = f"Pfadfinder-Fund Nr. {n}! +15 Bits"
            for grenze, titel in ((1, "Pfadfinder-Neuling"), (5, "Pfadfinder"), (15, "Meister-Pfadfinder"), (30, "Legende der Wildnis")):
                if n >= grenze and sp.abzeichen(titel):
                    sp.d.setdefault("pfad_karten", []).append(titel)
                    text_ = f"Pfadfinder-Fund Nr. {n}! Neue Sonderkarte: {titel}"
            self.meldung = (text_, 3.5)
        self.flieger_takt -= dt                          # „Denkblitze“ auf Kopfhöhe: ducken oder drüberspringen
        if self.flieger_takt <= 0:
            self.flieger_takt = self.r.uniform(5, 9)
            if not any(abs(st["x"] - self.px) < 500 for st in self.stationen if not st["geloest"]):
                self.flieger.append([self.kamera + W + 60, self.boden_y - 78])
        # Blitz-Abwehr: waagerecht wischen (Handy) oder E / Shift (Tastatur) → kurzer Energieschild vor dem Droiden
        ein = self.app.ein
        if ("links" in ein.wisch_neu or "rechts" in ein.wisch_neu or
                any(e.key in (pygame.K_e, pygame.K_LSHIFT, pygame.K_RSHIFT) for e in ein.tasten)):
            if self.t > getattr(self, "schild_bis", 0) + 0.3:
                self.schild_bis = self.t + 0.45
                self.app.klang.spiel("plopp")
        schild = self.t < getattr(self, "schild_bis", 0)
        for f in self.flieger[:]:
            if len(f) > 2:                               # abgewehrter Blitz fliegt zurück
                f[0] += 700 * dt
                f[1] -= 260 * dt
                if f[0] > self.kamera + W + 100 or f[1] < -50:
                    self.flieger.remove(f)
                continue
            f[0] -= 330 * dt
            if schild and 0 < f[0] - self.px < 150 and abs(f[1] - (self.py - 60)) < 90:
                f.append("weg")
                self.bits += 5
                self.abgewehrt = getattr(self, "abgewehrt", 0) + 1
                self.meldung = ("Abgewehrt! +5 Bits", 1.2)
                self.app.klang.spiel("richtig")
                continue
            koerper = pygame.Rect(self.px - 23, self.py - (54 if self.duckt else 92), 46, 54 if self.duckt else 92)
            if koerper.colliderect(pygame.Rect(f[0] - 26, f[1] - 13, 52, 26)):
                self.flieger.remove(f)
                self.schaden("Vom Denkblitz getroffen! Ducken, springen – oder wischen/E zum Abwehren.")
            elif f[0] < self.kamera - 100:
                self.flieger.remove(f)
                self.bits += 1
        # Stationen: hineinlaufen öffnet die Aufgabe
        for st in self.stationen:
            st["sperre"] = max(0, st["sperre"] - dt)
            if not st["geloest"] and st["sperre"] == 0 and abs(st["x"] - self.px) < 45 and self.am_boden \
                    and abs(st.get("y", self.boden_y) - self.py) < 40:
                self.station_oeffnen(st)
                break
        if self.px > self.ziel_x and not self.fertig:
            self.fertig = True
            self.app.klang.spiel("tor")
            self.app.wechsel(Ergebnis(self.app, self, True))
        self.kamera += (self.px - W * 0.38 - self.kamera) * min(1, dt * 6)
        self.kamera = max(0, min(self.kamera, self.laenge + 200 - W))
        if self.meldung:
            self.meldung = (self.meldung[0], self.meldung[1] - dt) if self.meldung[1] > 0 else None

    def easter_eggs(self, dt, links, rechts, neu):
        sp = self.app.sp
        # 1) In die falsche Richtung: am Levelanfang nach links drücken
        if links and self.px < 60:
            self.links_druck += dt
            if self.links_druck > 2.0:
                self.links_druck = -1e9
                if sp.ei("Rückwärts"):
                    self.meldung = ("Rückwärts laufen ist die Umkehrfunktion f⁻¹ – +25 Bits", 4.0)
                else:
                    self.meldung = ("f⁻¹ ∘ f = id: Du bist wieder am Anfang.", 3.0)
        # 2) Lange nichts tun: Der Droide schläft ein
        self.still = self.still + dt if not (links or rechts or neu) else 0
        if self.still > 25 and not getattr(self, "geschlafen", False):
            self.geschlafen = True
            if sp.ei("Eingeschlafen"):
                self.meldung = ("Zzz … ∀ Pausen: Pause → Kaffee. +25 Bits", 4.0)
        # 4) Geheimer Eingang: auf dem unscheinbaren ∅ im Boden ducken
        g = getattr(self, "geheim", None)
        if g and not g[2] and self.duckt and abs(self.px - g[0]) < 35:
            g[1] += dt
            if g[1] > 1.2:
                g[2] = True
                for i in range(16):
                    self.bits_pos.append([self.px - 300 + i * 40, self.boden_y - 60 - (i % 4) * 45, "01"[i % 2]])
                sp.ei("Geheimgang")
                self.meldung = ("Geheimer Eingang! ∅ ⊆ jede Menge – sogar diese hier. Bit-Regen!", 4.0)
                self.app.klang.spiel("tor")
        # 3) Zehnmal auf der Stelle hüpfen
        if neu and self.am_boden:
            self.huepfer = [h for h in self.huepfer if abs(h - self.px) < 30] + [self.px]
            if len(self.huepfer) >= 10 and sp.ei("Hüpffolge"):
                self.meldung = ("10 Sprünge: Induktionsbasis ✓, Induktionsschritt ✓. +25 Bits", 4.0)

    def station_oeffnen(self, st):
        sp = self.app.sp
        gid = self.gid_fuer(3 if self.boss else st["stufe"] + 1)
        for _ in range(20):                              # dieselbe Frage nicht zweimal im Level
            a = aufgaben.erzeuge(gid, self.r)
            if a["frage"] not in self.gestellt:
                break
        self.gestellt.add(a["frage"])

        def fertig(richtig, tempo=0):
            if richtig:
                st["geloest"] = True
                self.geloeste_typen.add(gid)
                self.serie += 1
                bonus = 10 + 2 * min(self.serie, 10) + tempo + (5 if "biber" in self.begleiter else 0)
                self.bits += bonus
                self.meldung = (f"Terminal gelöst! +{bonus} Bits" if not all(x["geloest"] for x in self.stationen)
                                else "Alle Terminals gelöst – das Tor ist offen!", 2.5)
            else:
                self.fehler += 1
                self.serie = 0
                st["sperre"] = 1.0
                self.px -= 90
                if self.chance:                          # Zweite Chance: einmal pro Level ohne Herzverlust
                    self.chance = False
                    self.app.sp.d["chance"] -= 1
                    self.app.sp.sichern()
                    self.meldung = ("Zweite Chance! Kein Herz weg – neuer Versuch am Terminal.", 3.0)
                else:
                    self.schaden("Falsch – ein Herz weg. Neuer Versuch am Terminal!")
                if gid in GRUNDKURS_GENS:                # versteckter Grundkurs: nur bei wackeligen Junktoren
                    self.app.sp.d["basis_fehler"] = self.app.sp.d.get("basis_fehler", 0) + 1
                    if self.app.sp.d["basis_fehler"] >= 2 and not self.app.sp.d.get("grundkurs_angeboten"):
                        self.app.sp.d["grundkurs_angeboten"] = True
                        self.app.sp.sichern()
                        self.grundkurs_anbieten = True
        auf = Aufgabe(self.app, a, fertig, self.w["farbe"], self.lv[1], self.lv[3], streng=self.boss, level=self)
        self.app.ueberlagern(auf)

    def zeichnen(self, s):
        if self.hoehle_t is not None:
            return self.hoehle_zeichnen(s)
        self.zeichnen_welt(s)

    def hoehle_zeichnen(self, s):
        t = self.hoehle_t
        pan = min(1.0, t / 0.7)                          # Kamera fährt nach unten ins Erdreich
        self.zeichnen_welt(s)
        y0 = int(H * (1 - pan * pan * (3 - 2 * pan)))
        hoehle = pygame.Surface((W, H))
        hg = hg_bild("hoehle")
        if hg is not None:                               # gemalte Höhle, auf Bildschirmgröße
            hoehle.blit(pygame.transform.smoothscale(hg, (W, H)), (0, 0))
        else:
            hoehle.fill((70, 50, 40))
        # Trampolin: federt beim Aufprall sichtbar ein
        tx, ty = W // 2, H - 150
        druck = 0.0
        if 1.05 < t < 1.45:
            druck = math.sin((t - 1.05) / 0.4 * math.pi)
        tr = anim("trampolin").bild(t, 160, 1)
        tw, th = tr.get_width(), tr.get_height()
        tr = pygame.transform.smoothscale(tr, (int(tw * (1 + 0.08 * druck)), int(th * (1 - 0.3 * druck))))
        hoehle.blit(tr, tr.get_rect(midbottom=(tx, H - 70)))
        ty = H - 70 - tr.get_height() + 30
        druck = int(druck * 24)
        # Droide: fällt aufs Trampolin, federt, wird hochkatapultiert
        if t < 1.1:
            dy = ty - 10 - (1 - min(1, max(0, (t - 0.4) / 0.7)) ** 2) * (ty + 200)
            fig = "fliegen"
        elif t < 1.4:
            dy, fig = ty + druck - 10, "stolpern"
        else:
            u = (t - 1.4) / 1.6
            dy, fig = ty - 10 - u * u * (ty + 400), "jubeln"
        im = anim(fig).bild(t, 150, 8)
        if t > 1.4:
            im = pygame.transform.rotate(im, (t - 1.4) * 400 % 360)
        hoehle.blit(im, im.get_rect(midbottom=(tx, dy)))
        if 0.8 < t:
            blit_txt(hoehle, "Ein Trampolin im Erdreich!", 46, (W // 2, 40), (255, 225, 160), "titel", "midtop")
        s.blit(hoehle, (0, y0))

    def zeichnen_welt(self, s):
        self.welt(s)
        self.anzeige(s)

    def welt(self, s, hg=True):
        """Spiegelwelt: die Welt (nicht die Anzeige) wird gespiegelt, die Schrift darin bleibt lesbar."""
        SPIEGELSCHRIFT[0] = getattr(self, "spiegel", False)
        try:
            self.welt_zeichnen(s, hg)
        finally:
            SPIEGELSCHRIFT[0] = False
        if getattr(self, "spiegel", False):
            s.blit(pygame.transform.flip(s, True, False), (0, 0))

    def welt_zeichnen(self, s, hg=True):
        if hg:
            if not hintergrund(s, self.w["id"], self.kamera):
                himmel(s, self.w["farbe"], self.kamera)
            else:
                HG["aktiv"] = True
        k = self.kamera
        f = self.w["farbe"]
        dunkel = tuple(int(c * 0.6) for c in f)
        for b in self.boeden:
            r = b.move(-k, 0)
            if r.right < 0 or r.left > W:
                continue
            pygame.draw.rect(s, (110, 90, 70), r)
            pygame.draw.rect(s, f, (r.x, r.y, r.width, 22))
            pygame.draw.rect(s, dunkel, (r.x, r.y + 22, r.width, 6))
            for x in range(r.x + 20, r.right - 10, 90):
                blit_txt(s, "01"[(x // 90) % 2], 22, (x, r.y + 50), (150, 130, 105), "mono")
        for d in getattr(self, "decken", []):           # Kriechtunnel
            r = d.move(-k, 0)
            if r.right < 0 or r.left > W:
                continue
            pygame.draw.rect(s, (95, 80, 70), r, border_radius=8)
            for y in range(r.top + 8, r.bottom - 4, 22):
                for x in range(r.left + ((y // 22) % 2) * 24, r.right - 10, 48):
                    pygame.draw.rect(s, (125, 105, 90), (x + 2, y, 44, 18), border_radius=4)
            pygame.draw.rect(s, dunkel, r, 4, border_radius=8)
            schatten = pygame.Surface((r.width, 66), pygame.SRCALPHA)
            schatten.fill((0, 0, 0, 70))
            s.blit(schatten, (r.left, r.bottom))
            blit_txt(s, "↓ KRIECHEN", 18, (r.left - 4, r.top - 14), WEISS, "fett", "midleft")
        for st in getattr(self, "stufen", []):           # Treppen
            r = st.move(-k, 0)
            if r.right < 0 or r.left > W:
                continue
            pygame.draw.rect(s, (110, 90, 70), r)
            pygame.draw.rect(s, f, (r.x, r.y, r.width, 12))
            pygame.draw.line(s, dunkel, (r.x, r.y + 12), (r.right, r.y + 12), 3)
        for sx in getattr(self, "schneemaenner", []):
            if -100 < sx - k < W + 100:
                im = anim("schneemann").bild(self.t, 130)
                s.blit(im, im.get_rect(midbottom=(sx - k, self.boden_y + 6)))
        for ex, ey, nr, weg in getattr(self, "eier", []):
            if not weg and -60 < ex - k < W + 60:
                im = anim(f"osterei_{nr}").bild(self.t, 46)
                s.blit(im, im.get_rect(midbottom=(ex - k, ey + 22 + math.sin(self.t * 3 + ex) * 2)))
        if "osterhase" in self.begleiter:                 # Eierspürnase: Pfeil zum nächsten Ei
            offen = [e for e in getattr(self, "eier", []) if not e[3]]
            if offen:
                e = min(offen, key=lambda e: abs(e[0] - self.px))
                if abs(e[0] - self.px) > W / 2 - 40:
                    rechts_ = e[0] > self.px
                    x = W - 40 if rechts_ else 40
                    pygame.draw.polygon(s, (240, 120, 180), [(x + (14 if rechts_ else -14), 300), (x - (10 if rechts_ else -10), 285),
                                                             (x - (10 if rechts_ else -10), 315)])
                    blit_txt(s, "Ei", 16, (x, 330), (240, 120, 180), "fett", "center")
        fu = getattr(self, "fund", None)
        if fu and not fu[2] and -60 < fu[0] - k < W + 60:
            x, y = fu[0] - k, fu[1] + math.sin(self.t * 2.5) * 6
            glanz = 0.5 + 0.5 * math.sin(self.t * 4)
            pygame.draw.circle(s, (255, 230, 120), (int(x), int(y)), int(20 + glanz * 4), 2)
            pygame.draw.circle(s, (240, 240, 230), (int(x), int(y)), 16)
            pygame.draw.circle(s, (80, 60, 40), (int(x), int(y)), 16, 3)
            w_ = self.t * 1.5
            pygame.draw.polygon(s, ROT, [(x + math.cos(w_) * 12, y + math.sin(w_) * 12), (x + math.cos(w_ + 1.8) * 4, y + math.sin(w_ + 1.8) * 4),
                                         (x + math.cos(w_ - 1.8) * 4, y + math.sin(w_ - 1.8) * 4)])
        tp = getattr(self, "teleporter", None)
        if tp and -300 < tp[0] - k < W + 300:
            teleporter_zeichnen(s, tp[0] - k, self.boden_y, tp[3], tp[1], self.t, tp[2].TITEL)
        c = getattr(self, "cameo", None)
        if c and -200 < c["x"] - k < W + 200:
            x = c["x"] - k
            wer = c["wer"]
            if wer == "biber":
                im = anim("biber_laufen").bild(self.t, 120, 12, c["dir"] < 0)
            elif wer == "turi":
                im = anim("turi_winken").bild(self.t, 190, 8)
            elif wer in ("ben", "kim") and c["getroffen"]:
                im = anim("ben_jubeln" if wer == "ben" else "kim_gruss").bild(self.t, 180, 10)
            else:
                im = anim(f"{wer}_gruss").bild(self.t, 180, 8) if c["getroffen"] else steh_bild(wer, 180)
            s.blit(im, im.get_rect(midbottom=(x, self.boden_y + 4)))
            if abs(self.px - c["x"]) < 420:             # Sprechblase in der Nähe
                txt_ = c["spruch"]
                px = 20
                zeilen = umbrechen(txt_, px, 320, "fett")[:4]
                bh = 18 + len(zeilen) * (px + 6)
                bl = pygame.Rect(0, 0, 350, bh)
                bl.midbottom = (x, self.boden_y - im.get_height() - 18)
                pygame.draw.rect(s, WEISS, bl, border_radius=14)
                pygame.draw.rect(s, NAVY, bl, 2, border_radius=14)
                pygame.draw.polygon(s, WEISS, [(x - 10, bl.bottom - 2), (x + 10, bl.bottom - 2), (x, bl.bottom + 14)])
                blit_txt(s, CAMEO_NAMEN[wer], 16, (bl.left + 12, bl.top - 18), WEISS, "fett")
                for i, z in enumerate(zeilen):
                    sp = SPIEGELSCHRIFT[0]               # gespiegelt wird rechtsbündig zu linksbündig
                    blit_txt(s, z, px, (bl.right - 14 if sp else bl.left + 14, bl.top + 9 + i * (px + 6)), NAVY, "fett",
                             "topright" if sp else "topleft")
                if c["getroffen"] and not c.get("geheim") and (self.t % 3) < 2:
                    blit_txt(s, "psst … setz dich kurz zu mir  ↓", 15, (bl.right - 10, bl.top - 16), GOLD, "fett", "topright")
        g = getattr(self, "geheim", None)
        if g and not g[2]:
            glanz = (self.t % 4) < 0.4                   # alle 4 s kurzes Funkeln
            blit_txt(s, "∅", 30, (g[0] - k, self.boden_y + 38), (230, 210, 150) if glanz else (165, 145, 112),
                     "fett", "center")
            if glanz:
                for w_ in range(4):
                    a_ = w_ * math.pi / 2 + self.t * 6
                    pygame.draw.line(s, (255, 240, 180), (g[0] - k + math.cos(a_) * 18, self.boden_y + 38 + math.sin(a_) * 18),
                                     (g[0] - k + math.cos(a_) * 26, self.boden_y + 38 + math.sin(a_) * 26), 2)
        for l in getattr(self, "leitern", []):          # Leitern: zwei Holme, Sprossen
            r = l.move(-k, 0)
            for x in (r.left + 4, r.right - 4):
                pygame.draw.line(s, (120, 80, 40), (x, r.top), (x, r.bottom), 7)
            for y in range(r.top + 18, r.bottom, 30):
                pygame.draw.line(s, (160, 110, 60), (r.left + 4, y), (r.right - 4, y), 5)
        for p in self.plattformen:
            r = p.move(-k, 0)
            pygame.draw.rect(s, f, r, border_radius=10)
            pygame.draw.rect(s, dunkel, r, 3, border_radius=10)
        for b in self.bits_pos:
            x, y = b[0] - k, b[1] + math.sin(self.t * 4 + b[0]) * 5
            pygame.draw.circle(s, GOLD, (x, y), 17)
            pygame.draw.circle(s, (200, 130, 0), (x, y), 17, 3)
            blit_txt(s, b[2], 20, (x, y), NAVY, "mono", "center")
        for st in self.stationen:
            x, sy = st["x"] - k, st.get("y", self.boden_y)
            col = GRUEN if st["geloest"] else (GOLD if int(self.t * 2) % 2 else (230, 140, 20))
            pygame.draw.rect(s, (70, 75, 95), (x - 12, sy - 100, 24, 100))
            pygame.draw.rect(s, NAVY, (x - 55, sy - 170, 110, 80), border_radius=10)
            pygame.draw.rect(s, col, (x - 47, sy - 162, 94, 64), border_radius=6)
            blit_txt(s, "✓" if st["geloest"] else "?", 46, (x, sy - 130), WEISS, "fett", "center")
            blit_txt(s, "★" * st["stufe"], 18, (x, sy - 192), NAVY, "text", "center")
            if st is getattr(self, "katze_st", None):            # Robo-Katze schläft auf dem Terminal
                wach = abs(self.px - st["x"]) < 260
                im = anim("katze_spielt" if wach else "katze").bild(self.t, 70 if wach else 54, 8)
                hops = abs(math.sin(self.t * 6)) * 14 if wach else 0
                s.blit(im, (x - im.get_width() / 2, sy - 168 - im.get_height() - hops))
        tor = self.tor.move(-k, 0)
        offen = all(st["geloest"] for st in self.stationen)
        if not offen:
            pygame.draw.rect(s, (90, 90, 110), tor, border_radius=6)
            for yy in range(tor.top + 10, tor.bottom, 30):
                pygame.draw.line(s, ROT, (tor.left, yy), (tor.right, yy + 12), 5)
        zx = self.ziel_x - k
        pygame.draw.line(s, NAVY, (zx, self.boden_y), (zx, self.boden_y - 220), 6)
        pygame.draw.polygon(s, GRUEN if offen else GRAU, [(zx, self.boden_y - 220), (zx + 80, self.boden_y - 195),
                                                          (zx, self.boden_y - 170)])
        for g in self.gegner:
            im = anim("bug").bild(self.t if not g["tot"] else 0, 70, 10, g["v"] > 0)   # Gegner: ein niedlicher „Bug“
            if g["tot"]:                                     # besiegt: platt gedrückt
                im = pygame.transform.smoothscale(im, (im.get_width() * 5 // 4, im.get_height() // 3))
            s.blit(im, (g["x"] - k - im.get_width() / 2, self.boden_y - im.get_height() + 4))
        if self.t < getattr(self, "schild_bis", 0):     # Energieschild
            a_ = (self.schild_bis - self.t) / 0.45
            sx, sy = self.px - k + 45, self.py - 60
            for rr, al in ((70, 90), (58, 160)):
                fl = pygame.Surface((rr * 2, rr * 2), pygame.SRCALPHA)
                pygame.draw.arc(fl, (90, 220, 255, int(al * a_)), fl.get_rect(), -1.1, 1.1, 8)
                s.blit(fl, (sx - rr, sy - rr))
        for f in self.flieger:
            x, y = f[0] - k, f[1] + math.sin(self.t * 10) * 3
            pygame.draw.polygon(s, GOLD, [(x - 26, y), (x - 6, y - 13), (x - 8, y - 3), (x + 26, y - 6), (x + 6, y + 13),
                                          (x + 8, y + 3)])
            pygame.draw.polygon(s, (200, 120, 0), [(x - 26, y), (x - 6, y - 13), (x - 8, y - 3), (x + 26, y - 6),
                                                   (x + 6, y + 13), (x + 8, y + 3)], 2)
            blit_txt(s, "?", 22, (x + 30, y - 14), ROT, "fett", "center")
        spur = self.app.sp.d.get("spur", "keine")
        for q in self.partikel:
            x, y, a_ = q[0] - k, q[1], q[4] / 0.8
            if spur == "funken":
                pygame.draw.circle(s, (255, int(160 + 90 * a_), 40), (x, y), max(1, int(5 * a_)))
            elif spur == "binaer":
                blit_txt(s, q[5], 18, (x, y), (40, 170, 70), "mono", "center")
            else:
                pygame.draw.circle(s, pygame.Color(0).lerp((255, 255, 255), 0) if False else
                                   pygame.Color.from_hsva(int((self.t * 200 + q[0]) % 360), 80, 100, 100),
                                   (x, y), max(2, int(8 * a_)))
        for wer, pos in zip(self.begleiter, getattr(self, "sk_posen", [])):
            fig = welten.SIDEKICK_FIGUR.get(wer, wer)
            hoch, wackel = 0, math.sin(self.t * 5) * 3
            if fig == "drohne":                                    # Drohne schwebt über dem Droiden
                hoch, wackel = 120, math.sin(self.t * 3) * 10
            elif fig == "vogel" and (abs(self.vx) > 40 or not self.am_boden):
                fig, hoch, wackel = "vogel_flug", 90, math.sin(self.t * 8) * 8
            im = anim(fig).bild(self.t, 70 if fig != "drohne" else 60, 8, self.blick > 0 if fig != "drohne" else False)
            s.blit(im, (pos[0] - k - im.get_width() / 2, pos[1] - im.get_height() + 4 - hoch + wackel))
        if self.still > 25:
            blit_txt(s, "Z" * (1 + int(self.t * 2) % 3), 34, (self.px - k + 40, self.py - 130), schrift_farbe(), "titel")
        # Spieler
        if self.unverwundbar == 0 or int(self.t * 12) % 2:
            name = self.app.kostuem_anim()
            if name == "laufen":
                im = anim("laufen").bild(self.t, 110, 12 if abs(self.vx) > 30 else 0, self.blick < 0,
                                         nr=None if abs(self.vx) > 30 else 0)
            else:
                im = anim(name).bild(self.t, 110, 8, self.blick < 0)
            if not self.am_boden:
                im = pygame.transform.rotate(im, -8 * self.blick)
            if self.duckt:
                im = pygame.transform.smoothscale(im, (int(im.get_width() * 1.15), int(im.get_height() * 0.6)))
            s.blit(im, (self.px - k - im.get_width() / 2, self.py - im.get_height() + 6))

    def anzeige(self, s):
        # Anzeige (auf gemalten Hintergründen mit dunklem Band, damit die weiße Schrift lesbar bleibt)
        if HG["aktiv"]:
            if not hasattr(self, "_band") or self._band.get_width() != W:
                self._band = pygame.Surface((W, 64), pygame.SRCALPHA)
                for y in range(64):
                    pygame.draw.line(self._band, (10, 14, 40, int(150 * (1 - y / 64) ** 0.7)), (0, y), (W, y))
            s.blit(self._band, (0, 0))
        for i in range(self.max_herzen):
            herz(s, (40 + i * 46, 40), i < self.herzen)
        blit_txt(s, f"Bits: {self.bits}", 28, (W // 2, 20), schrift_farbe(), "fett", "midtop")
        geloest = sum(st["geloest"] for st in self.stationen)
        blit_txt(s, f"Terminals {geloest}/{len(self.stationen)}", 26, (W - 76, 22), schrift_farbe(), "fett", "topright")
        if self.meldung:
            m = txt(self.meldung[0], 28, WEISS, "fett")
            r = m.get_rect(midtop=(W // 2, 70)).inflate(30, 16)
            pygame.draw.rect(s, (*NAVY, 220), r, border_radius=12)
            s.blit(m, m.get_rect(center=r.center))
        if self.app.ein.touch and self.app.sp.d.get("steuerung", "wischen") == "wischen":
            if self.t < 6:                               # kurzer Hinweis zu Levelbeginn
                blit_txt(s, "◀ halten   ·   tippen/↑: Sprung   ·   doppelt tippen/↓: Ducken   ·   halten ▶", 24,
                         (W // 2, H - 40), schrift_farbe(), "fett", "center")
        elif self.app.ein.touch:
            for r, t_ in zip(self.touch_rects(), ("◀", "▶", "Sprung", "Ducken")):
                flaeche = pygame.Surface(r.size, pygame.SRCALPHA)
                pygame.draw.rect(flaeche, (255, 255, 255, 150 if self.app.ein.gedrueckt(r) else 90), flaeche.get_rect(),
                                 border_radius=24)
                s.blit(flaeche, r)
                blit_txt(s, t_, 40 if len(t_) == 1 else 28, r.center, NAVY, "fett", "center")


TURM_LEVEL = {"L3", "M2", "R5", "B3", "G2", "A4"}    # ein Turm pro Welt
TURM_RUNTER = {"A4"}                                 # Spiegel-Gag: dieser Turm geht nach unten


class Turm(Level):
    """Turm-Level: Stockwerke übereinander, verbunden durch Leitern; die Kamera fährt senkrecht mit.
    Auf jedem Stockwerk ein Terminal, oben die Zielflagge (im Spiegel-Turm unten)."""
    STOCK = 250                                          # Stockwerkshöhe: höher als ein Sprung (≈ 224 px)

    def bauen(self):
        r = self.r
        n_st = self.terminal_zahl()
        self.runter = self.lid in TURM_RUNTER
        n = n_st                                         # Stockwerke 0 … n, Ziel auf n (bzw. 0)
        self.top = n * self.STOCK
        self.welt_h = H + self.top
        self.boden_y = H - 110 + self.top
        self.laenge = W - 200                            # Kamera bleibt waagerecht stehen
        y = lambda f: self.boden_y - f * self.STOCK
        self.boeden = [pygame.Rect(-200, self.boden_y, W + 400, 110),
                       pygame.Rect(-60, -400, 60, self.welt_h + 400), pygame.Rect(W, -400, 60, self.welt_h + 400)]
        self.plattformen, self.leitern, self.bits_pos, self.stationen, self.gegner = [], [], [], [], []
        for f in range(1, n + 1):
            lx = 150 if f % 2 else W - 196               # Leitern abwechselnd links und rechts
            self.plattformen.append(pygame.Rect(40, y(f), W - 80, 26))
            self.leitern.append(pygame.Rect(lx, y(f), 46, self.STOCK))
            self.bits_pos += [[W / 2 - 150 + i * 75, y(f - 1) - 45, "01"[(i + f) % 2]] for i in range(5)]
        for i in range(n_st):
            f = n - 1 - i if self.runter else i          # Reihenfolge der Terminals in Laufrichtung
            naechste = self.leitern[f] if f < n else None
            x = W - 300 if naechste and naechste.x < W / 2 else 300
            self.stationen.append({"x": x, "y": y(f), "geloest": False, "stufe": 1 + min(2, i * 3 // n_st), "sperre": 0})
        self.ziel_f = 0 if self.runter else n
        self.flagge = (W / 2, y(self.ziel_f))
        self.tor = pygame.Rect(-5000, 0, 1, 1)
        self.ziel_x = 10 ** 9
        self.katze_st, self.teleporter, self.cameo, self.fund = None, None, None, None
        self.geheim = [-9999, 0.0, True]
        self.decken, self.stufen, self.eier, self.schneemaenner = [], [], [], []
        self.kletter = 0
        self.ky = float(self.top if not self.runter else 0)

    def __init__(self, app, lid):
        super().__init__(app, lid)
        self.hoehle = None
        self.flieger_takt = 10 ** 9                      # keine Denkblitze im Turm
        if self.runter:
            self.px, self.py = W / 2, self.boden_y - self.top - 1
            self.ky = 0.0
            self.meldung = (f"{self.lv[1]}: Der Turm steht kopf – diesmal geht es nach UNTEN!", 4.0)
        else:
            self.meldung = (f"{self.lv[1]}: Turm! Klettere nach oben – an jeder Leiter: springen.", 4.0)
        self.sicher = (self.px, self.py)

    def update(self, dt):
        super().update(dt)
        if self.app.szene is not self or self.fertig:
            return
        ziel = max(0.0, min(self.top, self.py - H * 0.62))
        self.ky += (ziel - self.ky) * min(1, dt * 5)
        fx, fy = self.flagge
        if all(st["geloest"] for st in self.stationen) and abs(self.py - fy) < 6 and abs(self.px - fx) < 70:
            self.fertig = True
            self.app.klang.spiel("tor")
            self.app.wechsel(Ergebnis(self.app, self, True))

    def zeichnen_welt(self, s):
        if not hintergrund(s, self.w["id"], self.ky * 0.2):
            himmel(s, self.w["farbe"], self.ky * 0.2)
        else:
            HG["aktiv"] = True
        if getattr(self, "_gross", None) is None:
            self._gross = pygame.Surface((W, self.welt_h), pygame.SRCALPHA)
        g = self._gross
        g.fill((0, 0, 0, 0))
        self.welt(g, hg=False)
        fx, fy = self.flagge                             # Zielflagge (bunt, sobald alle Terminals gelöst sind)
        offen = all(st["geloest"] for st in self.stationen)
        pygame.draw.line(g, NAVY, (fx, fy), (fx, fy - 170), 6)
        wehen = math.sin(self.t * 5) * 8
        pygame.draw.polygon(g, GRUEN if offen else GRAU, [(fx, fy - 170), (fx + 90, fy - 145 + wehen), (fx, fy - 120)])
        if not offen:
            blit_txt(g, "erst alle Terminals!", 18, (fx, fy - 190), schrift_farbe(), "fett", "center")
        for wand in (pygame.Rect(0, 0, 40, self.welt_h), pygame.Rect(W - 40, 0, 40, self.welt_h)):
            pygame.draw.rect(g, (90, 80, 100), wand)
            for yy in range(0, self.welt_h, 40):     # Mauerwerk
                pygame.draw.line(g, (70, 62, 80), (wand.left, yy), (wand.right, yy), 2)
        s.blit(g, (0, 0), pygame.Rect(0, int(self.ky), W, H))
        self.anzeige(s)


class Tutorial(Level):
    """Festes Übungslevel: Hinweise erscheinen an bestimmten Stellen; kein Herzverlust."""
    WISCHEN = {0: "Laufen: rechte Bildschirmhälfte halten (links = zurück)",
               500: "Springen: kurz tippen oder nach oben wischen (Finger liegen lassen = höher)",
               1600: "Ein Denkblitz! Ducken (2× tippen) – oder zur Seite wischen = Schild"}
    HINWEISE = [   # (ab x, Tastatur, Touch)
        (0, "Laufen: ← → oder A / D", "Laufen: Knöpfe ◀ ▶ links unten"),
        (500, "Springen: Leertaste oder ↑ – lang drücken springt höher", "Springen: Knopf „Sprung“ – lang drücken springt höher"),
        (800, "Spring auf das Podest! Von unten kommst du durch. Sammle die Bits.", "Spring auf das Podest! Von unten kommst du durch. Sammle die Bits."),
        (1250, "Achtung Lücke: Anlauf nehmen und springen!", "Achtung Lücke: Anlauf nehmen und springen!"),
        (1600, "Ein Denkblitz! Ducken mit ↓ – oder mit E abwehren", "Ein Denkblitz! Knopf „Ducken“ halten (oder drüberspringen)"),
        (2000, "Kopfrauch-Droide: Spring ihm von oben auf den Kopf!", "Kopfrauch-Droide: Spring ihm von oben auf den Kopf!"),
        (2500, "Terminal: Lauf hinein und löse die Aufgabe. Schnell = Tempo-Bonus!", "Terminal: Lauf hinein und löse die Aufgabe. Schnell = Tempo-Bonus!"),
        (2850, "Alle Terminals gelöst? Dann öffnet sich das Tor – ab ins Ziel!", "Alle Terminals gelöst? Dann öffnet sich das Tor – ab ins Ziel!"),
    ]

    def __init__(self, app):
        super().__init__(app, "TUT")
        self.meldung = None
        self.flieger_takt = 1e9
        self.blitz_gezeigt = False

    def bauen(self):
        self.boden_y = H - 110
        self.laenge = 3500
        self.boeden = [pygame.Rect(0, self.boden_y, 1400, H - self.boden_y),
                       pygame.Rect(1530, self.boden_y, 2200, H - self.boden_y)]
        self.plattformen = [pygame.Rect(880, self.boden_y - 130, 220, 26)]
        self.bits_pos = [[900 + i * 90, self.boden_y - 170, "01"[i % 2]] for i in range(3)] + \
                        [[600 + i * 80, self.boden_y - 45, "1"] for i in range(3)]
        self.gegner = [{"x": 2250, "x0": 2100, "x1": 2400, "v": -70, "tot": 0}]
        self.stationen = [{"x": 2700, "geloest": False, "stufe": 1, "sperre": 0}]
        self.tor = pygame.Rect(self.laenge - 220, self.boden_y - 200, 40, 200)
        self.ziel_x = self.laenge - 120

    def schaden(self, grund):
        if self.unverwundbar > 0:
            return
        self.unverwundbar = 1.2
        self.app.klang.spiel("aua")
        self.meldung = (grund + " (Im Tutorial kostet das nichts.)", 2.0)

    def update(self, dt):
        if self.px > 1600 and not self.blitz_gezeigt:
            self.blitz_gezeigt = True
            self.flieger.append([self.px + 520, self.boden_y - 78])
        super().update(dt)

    def zeichnen(self, s):
        super().zeichnen(s)
        text_ = None
        for x, k, t_ in self.HINWEISE:
            if self.px >= x:
                text_ = (self.WISCHEN.get(x, t_) if self.app.sp.d.get("steuerung", "wischen") == "wischen" else t_) \
                    if self.app.ein.touch else k
        if text_ and not self.meldung:
            r = pygame.Rect(W // 2 - 520, 120, 1040, 70)
            pygame.draw.rect(s, CREME, r, border_radius=16)
            pygame.draw.rect(s, (47, 111, 220), r, 4, border_radius=16)
            px = passender_text(text_, 30, r.width - 40, "fett")
            blit_txt(s, text_, px, r.center, NAVY, "fett", "center")


def herz(s, mitte, voll):
    x, y = mitte
    farbe = ROT if voll else (200, 200, 205)
    pygame.draw.circle(s, farbe, (x - 9, y - 4), 11)
    pygame.draw.circle(s, farbe, (x + 9, y - 4), 11)
    pygame.draw.polygon(s, farbe, [(x - 20, y), (x + 20, y), (x, y + 20)])


# ---------------------------------------------------------------- Aufgabe (Overlay)
class Aufgabe(Szene):
    VORAB = True
    ZEIT = {"wf": 20, "mc": 35, "zahl": 50, "tabelle": 90, "belegung": 45, "ordnen": 90, "venn": 60, "schaltung": 100}         # Sekunden bei Stufe 1; je Stufe +40 %

    def __init__(self, app, a, fertig, farbe, titel, merk=None, streng=False, level=None, abbruch=None):
        super().__init__(app)
        self.a, self.fertig_cb, self.farbe, self.titel, self.merk = a, fertig, farbe, titel, merk
        self.limit = self.ZEIT[a["typ"]] * (1 + 0.4 * (a.get("stufe", 1) - 1))
        if level is not None and "katze" in getattr(level, "begleiter", []):
            self.limit *= 1.3                            # Terminal-Katze: Zeitpolster
        self.vorab = list(a.get("vorab", ())) if self.VORAB else []      # geführte Aufgabe: Zwischenfragen, Fehler kosten nichts
        self.vorab_nr, self.vorab_weg, self.vorab_hinweis = 0, set(), ""
        if self.vorab:
            self.limit += 40
        if a["typ"] == "schaltung":          # Gatter einsetzen, Schalter umlegen, Lampe beobachten
            self.plaetze = ["" if x in ("", "not") else None for x in a["soll"]]
            self.schalter = {v: False for v in a["vars"]}
            self.versuche, self.probe, self.probe_text = 0, None, ""
        self.streng = streng                 # Boss/Prüfung: abgelaufene Zeit zählt als falsch
        self.level = level
        self.abbruch = abbruch               # Quiz/Bonus: jederzeit beenden
        self.bonus = 0
        self.eingabe = ""
        self.ergebnis = None                 # None, True, False
        self.weg = set()                     # durch 50:50 entfernte Optionen
        self.tipp = False
        self.panel = pygame.Rect(60, 40, W - 120, H - 80)
        if a["typ"] == "tabelle":            # Wahrheitstabelle: Zellen antippen (? → w → f → w …)
            self.zellen = [[None] * len(a["zeilen"]) for _ in a["spalten"]]
            self.falsch_zellen, self.versuche = set(), 0
        if a["typ"] == "belegung":           # Belegung angeben: je Variable w/f umschalten
            self.bel = [None] * len(a["vars"])
        if a["typ"] == "venn":               # Flächen im Venn-Diagramm antippen
            self.venn_wahl, self.venn_falsch = set(), set()
        if a["typ"] == "ordnen":             # Beweisschritte in Reihenfolge antippen
            self.mischung = list(range(len(a["schritte"])))
            while self.mischung == sorted(self.mischung):
                random.shuffle(self.mischung)
            self.gewaehlt = []
        self.aufbauen()

    def aufbauen(self):
        p, a = self.panel, self.a
        self.knoepfe = []
        if self.ergebnis is not None:
            self.knoepfe.append(Knopf((p.centerx - 170, p.bottom - 100, 340, 76), "Weiter", self.schliessen,
                                      GRUEN if self.ergebnis else self.farbe, 32, taste=(pygame.K_RETURN, pygame.K_SPACE)))
            return
        unten = p.bottom - 30
        if self.vorab_nr < len(self.vorab):
            return self.vorab_knoepfe(unten)
        if a["typ"] == "schaltung":
            self.schaltung_knoepfe(unten)
        elif a["typ"] == "wf":
            bw = (p.width - 120) // 2
            self.knoepfe += [Knopf((p.left + 40, unten - 100, bw, 100), "wahr", lambda: self.antwort(True), GRUEN, 38,
                                   taste=(pygame.K_w, pygame.K_t, pygame.K_j, pygame.K_1)),
                             Knopf((p.left + 80 + bw, unten - 100, bw, 100), "falsch", lambda: self.antwort(False), ROT, 38,
                                   taste=(pygame.K_f, pygame.K_n, pygame.K_2))]
        elif a["typ"] == "tabelle":
            for (j, i), r_ in self.tabelle_zellen().items():
                wert = self.zellen[j][i]
                farbe = ROT if (j, i) in self.falsch_zellen else NAVY if wert is None else (70, 90, 150)
                self.knoepfe.append(Knopf(r_, "?" if wert is None else WF(wert), lambda j=j, i=i: self.zelle(j, i),
                                          farbe, 28))
            self.knoepfe.append(Knopf((p.right - 290, unten - 90, 250, 84), "Prüfen", self.tabelle_pruefen, GRUEN, 32,
                                      taste=(pygame.K_RETURN,)))
        elif a["typ"] == "belegung":
            n = len(a["vars"])
            bw = 220
            x0 = p.left + 40
            for i, v in enumerate(a["vars"]):
                wv = self.bel[i]
                self.knoepfe.append(Knopf((x0 + i * (bw + 20), unten - 100, bw, 100),
                                          f"{v} = {'?' if wv is None else WF(wv)}", lambda i=i: self.bel_um(i),
                                          NAVY if wv is None else GRUEN if wv else ROT, 38,
                                          taste=(pygame.K_1 + i,)))
            self.knoepfe.append(Knopf((p.right - 290, unten - 100, 250, 100), "Prüfen", self.bel_ok, GOLD, 34,
                                      taste=(pygame.K_RETURN,)))
        elif a["typ"] == "venn":
            self.knoepfe.append(Knopf((p.right - 290, unten - 90, 250, 84), "Prüfen", self.venn_ok, GOLD, 32,
                                      taste=(pygame.K_RETURN,)))
        elif a["typ"] == "ordnen":
            n = len(a["schritte"])
            bh = 48
            y0 = unten - 96 - n * (bh + 8)
            for k, i in enumerate(self.mischung):
                nr = self.gewaehlt.index(i) + 1 if i in self.gewaehlt else None
                t_ = (f"{nr}.  " if nr else "") + a["schritte"][i]
                px = passender_text(t_, 22, p.width - 130, "fett")
                self.knoepfe.append(Knopf((p.left + 40, y0 + k * (bh + 8), p.width - 80, bh), t_,
                                          lambda i=i: self.ordnen_tipp(i), (70, 90, 150) if nr else NAVY, px,
                                          aktiv=nr is None))
            self.knoepfe.append(Knopf((p.left + 40, unten - 84, 260, 76), "↺ Neu ordnen", self.ordnen_reset, GRAU, 26))
            self.knoepfe.append(Knopf((p.right - 290, unten - 84, 250, 76), "Prüfen", self.ordnen_ok, GOLD, 32,
                                      taste=(pygame.K_RETURN,)))
        elif a["typ"] == "mc":
            n = len(a["optionen"])
            bw, bh = (p.width - 100) // 2, 92
            for i, o in enumerate(a["optionen"]):
                x = p.left + 40 + (i % 2) * (bw + 20)
                y = unten - (2 - i // 2) * (bh + 16) + 16 if n > 2 else unten - bh
                self.knoepfe.append(Knopf((x, y, bw, bh), f"{'ABCD'[i]}:  {o}", lambda i=i: self.antwort(i), self.farbe, 28,
                                          aktiv=i not in self.weg, taste=(pygame.K_1 + i, pygame.K_a + i)))
        else:
            tasten = list("1234567890") + ["−", "⌫"]
            kw = (p.width - 80 - 11 * 8) // 12
            for i, t_ in enumerate(tasten):
                x = p.left + 40 + i * (kw + 8)
                self.knoepfe.append(Knopf((x, unten - 170, kw, 80), t_, lambda t_=t_: self.taste(t_), NAVY, 34))
            self.knoepfe.append(Knopf((p.right - 300, unten - 76, 260, 76), "OK", self.zahl_ok, GRUEN, 34))
        sp = self.app.sp
        if self.abbruch:
            self.knoepfe.append(Knopf((W - 250, 0, 180, 38), "✕ Beenden", self.abbruch, ROT, 20, taste=(pygame.K_ESCAPE,)))
        zeichnung = bool(a.get("graph") or a.get("leute") or a["typ"] == "schaltung" or a.get("venn") or a["typ"] == "venn" or a.get("graphen"))
        platz = [0]

        def seite():                                     # rechte Spalte; bei Zeichnungen in einer Reihe oben, nicht darüber
            n = platz[0]
            platz[0] += 1
            return (p.right - 260 - n * 240, p.top + 20) if zeichnung else (p.right - 260, p.top + 20 + 66 * n)
        if a["typ"] == "mc" and sp.d["joker"] > 0 and not self.weg and not a.get("leute"):
            self.knoepfe.append(Knopf((*seite(), 230, 56), f"50:50 ({sp.d['joker']})", self.joker, GOLD, 24))
        else:
            platz[0] += 0 if zeichnung else 1
        if self.merk:
            self.knoepfe.append(Knopf((*seite(), 230, 56), "Merkzettel", self.tipp_um, GRAU, 24))
        elif not zeichnung:
            platz[0] += 1
        if a["typ"] == "mc" and self.level is not None and self.level.sam_tipp and len(self.weg) < len(a["optionen"]) - 2:
            self.knoepfe.append(Knopf((*seite(), 230, 56), "Scouts Tipp", self.sam, (47, 168, 79), 24))
        if a["typ"] in ("mc", "wf", "zahl") and sp.d.get("anruf", 0) > 0 and not getattr(self, "anruf", None) \
                and self.ergebnis is None:
            self.knoepfe.append(Knopf((*seite(), 230, 56), f"☎ Turi ({sp.d['anruf']})", self.turi_anrufen,
                                      (138, 79, 209), 24))

    def rand_rechts(self):
        """Platz, den Zeichnung oder Figur neben Lösung und Erklärung brauchen."""
        return 390 if self.a.get("graph") or self.a.get("leute") else 300

    def frage_oben(self):
        """Bei einem Graphen liegen die Knöpfe in einer Reihe über der Frage, sonst rechts daneben."""
        return 86 if (self.a.get("graph") or self.a.get("leute") or self.a["typ"] == "schaltung") and self.ergebnis is None else 70

    def frage_platz(self):
        """Höhe, die die Frage bis zu den Antwort-Elementen hat."""
        p, a = self.panel, self.a
        if self.ergebnis is not None:                    # Platz bis „Weiter“ minus Lösung und Erklärung
            rest = 20 + 62 + len(zeilen_fuer("Lösung: " + self.loesung_text(), 30, p.width - self.rand_rechts())) * int(30 * 1.35)
            rest += 10 + len(zeilen_fuer(a.get("erklaerung", ""), 26, p.width - self.rand_rechts())) * int(26 * 1.35)
            return p.bottom - 100 - (p.top + self.frage_oben()) - rest - 8
        tops = [k.rect.top for k in self.knoepfe if k.rect.top > p.top + 220]
        return (min(tops) if tops else p.bottom - 40) - (p.top + self.frage_oben()) - 12

    def frage_px(self, breite):
        px = 32
        while px > 18:
            hoehe = len(zeilen_fuer(self.a["frage"], px, breite)) * int(px * 1.35)
            if hoehe <= self.frage_platz():
                break
            px -= 1
        return px

    # ---- geführte Aufgaben: Zwischenfragen
    def vorab_knoepfe(self, unten):
        v = self.vorab[self.vorab_nr]
        n, p = len(v["optionen"]), self.panel
        for i, o in enumerate(v["optionen"]):
            self.knoepfe.append(Knopf((p.left + 40, unten - (n - i) * 84 + 12, p.width - 400, 72), f"{'ABCD'[i]}:  {o}", lambda i=i: self.vorab_antwort(i),
                                      self.farbe, 28, aktiv=i not in self.vorab_weg, taste=(pygame.K_1 + i, pygame.K_a + i)))

    def vorab_antwort(self, i):
        v = self.vorab[self.vorab_nr]
        if i == v["loesung"]:
            self.app.klang.spiel("bit")
            self.vorab_nr, self.vorab_weg, self.vorab_hinweis = self.vorab_nr + 1, set(), "Genau! " + v["erklaerung"]
        else:
            self.app.klang.spiel("plopp")
            self.vorab_weg.add(i)
            self.vorab_hinweis = "Noch nicht. Probier eine andere Antwort, das kostet nichts."
        self.aufbauen()

    def leute_zeichnen(self, s):
        """Die drei Verdächtigen rechts im Bild; nach der Antwort winkt die gesuchte Person."""
        p, leute = self.panel, self.a["leute"]
        feld = pygame.Rect(p.right - 350, p.top + (110 if self.ergebnis is None else 230), 320, 190)
        pygame.draw.rect(s, (225, 235, 250), feld, border_radius=16)
        pygame.draw.rect(s, (190, 205, 230), feld, 2, border_radius=16)
        gesucht = self.a["daten"]["drei"].index(self.a["optionen"][self.a["loesung"]])
        for i, wer in enumerate(leute):
            x = feld.left + 60 + i * 100
            war_es = self.ergebnis is not None and i == gesucht
            im = anim(f"{wer}_gruss").bild(self.t, 130, 8) if war_es else anim(f"{wer}_gruss").bild(0, 130, nr=0)
            s.blit(im, im.get_rect(midbottom=(x, feld.bottom - 34)))
            blit_txt(s, self.a["daten"]["drei"][i], 18, (x, feld.bottom - 17), GRUEN if war_es else NAVY, "fett", "center")

    # ---- Schaltungen
    def schaltung_geo(self):
        """Platz i → Mittelpunkt; dazu je Variable ein Schalter (Variable, y) und die Lampe. Eingänge links, letztes Gatter rechts.
        Kommt eine Variable mehrfach vor, steht ihr Schalter in der ersten Zeile, und die Leitung verzweigt sich."""
        p, plan = self.panel, self.a["plan"]
        ein, pos, tiefe = [], {}, lambda t: 0 if t[0] == "ein" else 1 + max(tiefe(t[2]), tiefe(t[3]))
        n = sum(1 for x in self.a["soll"] if x in ("", "not"))
        oben, hoehe = p.top + 222, p.height - 330
        x0, x1 = p.left + 250, p.right - 190
        stufen = tiefe(plan)

        def setzen(t):
            if t[0] == "ein":
                y = oben + hoehe * (len(ein) + 0.5) / n
                ein.append((t[2], y))
                pos[t[1]] = (x0, y)
                return y
            y = (setzen(t[2]) + setzen(t[3])) / 2
            pos[t[1]] = (x0 + (x1 - x0) * tiefe(t) / (stufen + 0.6), y)
            return y
        y = setzen(plan)
        return pos, [e for k, e in enumerate(ein) if e[0] not in [v for v, _ in ein[:k]]], (x1, y)

    def schaltung_knoepfe(self, unten):
        p = self.panel
        self.knoepfe.append(Knopf((p.right - 290, unten - 84, 250, 84), "Prüfen", self.schaltung_pruefen, GOLD, 32, taste=(pygame.K_RETURN,),
                                  aktiv=self.probe is None))

    def schaltung_tipp(self, q):
        pos, ein, _lampe = self.schaltung_geo()
        for i, (x, y) in pos.items():
            if pygame.Rect(x - 46, y - 34, 92, 68).collidepoint(q):
                folge = ["", "not"] if self.a["soll"][i] in ("", "not") else [None, "and", "or"]
                self.plaetze[i] = folge[(folge.index(self.plaetze[i]) + 1) % len(folge)] or folge[0 if len(folge) == 2 else 1]
                self.probe_text = ""
                self.app.klang.spiel("klick")
                return
        for v, y in ein:
            if pygame.Rect(self.panel.left + 30, y - 32, 140, 64).collidepoint(q):
                self.schalter[v] = not self.schalter[v]
                self.app.klang.spiel("plopp")
                return

    def schaltung_pruefen(self):
        f = aufgaben.schaltung_formel(self.a["plan"], self.plaetze)
        if f is None:
            self.probe_text = "Da fehlt noch ein Gatter. Tippe auf die Fragezeichen."
            self.app.klang.spiel("plopp")
            return
        vs = self.a["vars"]
        self.probe = {"alle": [dict(zip(vs, w)) for w in itertools.product((False, True), repeat=len(vs))], "nr": -1, "t": 0.0, "f": f}
        self.aufbauen()

    def schaltung_takt(self, dt):
        """Prüfen: alle Belegungen nacheinander anlegen; bei der ersten falschen stehen bleiben."""
        pr = self.probe
        pr["t"] -= dt
        if pr["t"] > 0:
            return
        pr["nr"] += 1
        if pr["nr"] == len(pr["alle"]):
            self.probe = None
            self.antwort("ok")
            self.bonus = self.bonus if self.versuche == 0 else 0
            return
        pr["t"] = 0.45
        b = pr["alle"][pr["nr"]]
        self.schalter = dict(b)
        ist, soll = aufgaben.wert(pr["f"], b), aufgaben.wert(self.a["formel"], b)
        self.app.klang.spiel("bit")
        if ist != soll:
            self.probe = None
            self.versuche += 1
            self.probe_text = f"Bei {', '.join(f'{v} = {WF(x)}' for v, x in b.items())} soll F = {WF(soll)} sein, die Lampe zeigt aber {WF(ist)}."
            self.app.klang.spiel("falsch")
            if self.versuche >= 3:
                self.antwort("falsch")
            else:
                self.aufbauen()

    def schaltung_zeichnen(self, s):
        p, a = self.panel, self.a
        plaetze = a["soll"] if self.ergebnis is False else self.plaetze
        pos, ein, lampe = self.schaltung_geo()
        AN, AUS = (245, 180, 20), (120, 130, 150)
        strom = {}

        def leitung(x, y, w_):                            # waagerecht, senkrecht, waagerecht
            m = (x[0] + y[0]) / 2
            pts = [x, (m, x[1]), (m, y[1]), y]
            if w_:
                pygame.draw.lines(s, (255, 232, 150), False, pts, 12)
            pygame.draw.lines(s, AN if w_ else AUS, False, pts, 5)

        def zug(pts, w_):
            if w_:
                pygame.draw.lines(s, (255, 232, 150), False, pts, 12)
            pygame.draw.lines(s, AN if w_ else AUS, False, pts, 5)

        def eingaenge(t):
            return [(t[2], pos[t[1]])] if t[0] == "ein" else eingaenge(t[2]) + eingaenge(t[3])
        quelle, xz = dict(ein), p.left + 180              # xz: hier verzweigt sich die Leitung einer mehrfach gebrauchten Variablen
        zweige = [(v, quelle[v], q) for v, q in eingaenge(a["plan"]) if q[1] != quelle[v]]
        for v, y0, q in zweige:
            zug([(xz, y0), (xz, q[1]), (q[0] - 34, q[1])], self.schalter[v])
        for v, q in eingaenge(a["plan"]):
            if q[1] == quelle[v]:
                bogen = [(xz - 10 * math.cos(k * math.pi / 8), q[1] - 10 * math.sin(k * math.pi / 8)) for k in range(9)] \
                    if any(y0 < q[1] < z[1] for _, y0, z in zweige) else []          # kreuzt nur, ist nicht verbunden
                zug([(p.left + 146, q[1]), *bogen, (q[0] - 34, q[1])], self.schalter[v])
        for v, y0, _ in zweige:
            pygame.draw.circle(s, AN if self.schalter[v] else AUS, (xz, y0), 8)

        def rechnen(t):
            i = t[1]
            if t[0] == "ein":
                w_ = self.schalter[t[2]]
                strom[i] = (not w_) if plaetze[i] == "not" else w_
                return strom[i]
            x, y = rechnen(t[2]), rechnen(t[3])
            for k, (kind, w_) in enumerate(((t[2], x), (t[3], y))):
                leitung((pos[kind[1]][0] + 34, pos[kind[1]][1]), (pos[i][0] - 34, pos[i][1] - 14 + 28 * k), w_)
            strom[i] = None if x is None or y is None or plaetze[i] is None else (x and y) if plaetze[i] == "and" else (x or y)
            return strom[i]
        aus = rechnen(a["plan"])
        leitung((pos[a["plan"][1]][0] + 34, lampe[1]), (lampe[0] - 40, lampe[1]), aus)
        for i, q in pos.items():
            gatter_zeichnen(s, q, plaetze[i], self.t)
        for v, y in ein:
            schalter_zeichnen(s, v, (p.left + 100, y), self.schalter[v])
        lampe_zeichnen(s, lampe, aus, self.t)

    def gatter_legende(self, s):
        p = self.panel
        x = p.left + 40
        for art, text_ in (("and", "Und: beide w"), ("or", "Oder: mindestens ein w"), ("not", "Nicht: dreht um")):
            gatter_zeichnen(s, (x + 34, p.top + 172), art, 0, 0.8)
            blit_txt(s, text_, 20, (x + 72, p.top + 172), NAVY, "fett", "midleft")
            x += 92 + font(20, "fett").size(text_)[0] + 18

    def tabelle_geo(self):
        p, a = self.panel, self.a
        n = len(a["vars"]) + len(a["spalten"])
        breite = p.width - 380
        cw = min(200, breite // n)
        return p.left + 40, p.top + 150, cw, 64, 10

    def tabelle_zellen(self):
        x0, y0, cw, rh, gap = self.tabelle_geo()
        nv = len(self.a["vars"])
        return {(j, i): pygame.Rect(x0 + (nv + j) * cw + 4, y0 + 50 + i * rh, cw - 8, rh - gap)
                for j in range(len(self.a["spalten"])) for i in range(len(self.a["zeilen"]))}

    def zelle(self, j, i):
        z = self.zellen[j][i]
        self.zellen[j][i] = True if z is None else (not z)
        self.falsch_zellen.discard((j, i))
        self.aufbauen()

    def tabelle_pruefen(self):
        a = self.a
        falsch = {(j, i) for j, sp in enumerate(a["werte"]) for i, w_ in enumerate(sp) if self.zellen[j][i] != w_}
        self.versuche += 1
        if not falsch:
            self.antwort("ok")
            if self.versuche > 1:
                self.bonus = 0                   # Tempo-Bonus nur beim ersten Versuch
        elif self.versuche >= 3:
            self.antwort("falsch")
        else:
            self.falsch_zellen = falsch
            self.app.klang.spiel("falsch")
            self.aufbauen()

    def tabelle_zeichnen(self, s):
        a = self.a
        x0, y0, cw, rh, gap = self.tabelle_geo()
        koepfe = a["vars"] + a["spalten"][:-1] + ["F"]
        for k, kopf in enumerate(koepfe):
            px_ = passender_text(kopf, 26, cw - 10, "fett")
            blit_txt(s, kopf, px_, (x0 + k * cw + cw // 2, y0 + 20), NAVY, "fett", "center")
        pygame.draw.line(s, NAVY, (x0, y0 + 42), (x0 + len(koepfe) * cw, y0 + 42), 3)
        nv = len(a["vars"])
        pygame.draw.line(s, NAVY, (x0 + nv * cw, y0), (x0 + nv * cw, y0 + 50 + len(a["zeilen"]) * rh), 3)
        for i, z in enumerate(a["zeilen"]):
            for k, v in enumerate(z):
                blit_txt(s, WF(v), 30, (x0 + k * cw + cw // 2, y0 + 50 + i * rh + (rh - gap) // 2), NAVY, "mono", "center")
            if self.ergebnis is not None:            # Lösung zeigen, eigene Fehler rot umranden
                for j, sp in enumerate(a["werte"]):
                    r_ = pygame.Rect(x0 + (nv + j) * cw + 4, y0 + 50 + i * rh, cw - 8, rh - gap)
                    pygame.draw.rect(s, (47, 168, 79) if sp[i] else (210, 80, 80), r_, border_radius=12)
                    if self.zellen[j][i] != sp[i]:
                        pygame.draw.rect(s, ROT, r_.inflate(6, 6), 4, border_radius=14)
                    blit_txt(s, WF(sp[i]), 28, r_.center, WEISS, "fett", "center")
        if self.ergebnis is None and self.versuche:
            blit_txt(s, f"Rot = noch falsch. Versuch {self.versuche + 1} von 3", 22,
                     (x0, y0 + 60 + len(a["zeilen"]) * rh), ROT, "fett")

    def sam(self):
        falsch = [i for i in range(len(self.a["optionen"])) if i != self.a["loesung"] and i not in self.weg]
        self.weg.add(random.choice(falsch))
        self.level.sam_tipp = False
        self.aufbauen()

    def taste(self, t_):
        if t_ == "⌫":
            self.eingabe = self.eingabe[:-1]
        elif t_ == "−":
            self.eingabe = self.eingabe[1:] if self.eingabe.startswith("-") else "-" + self.eingabe
        elif len(self.eingabe) < 9:
            self.eingabe += t_

    def bel_um(self, i):
        self.bel[i] = True if self.bel[i] is None else not self.bel[i]
        self.aufbauen()

    def venn_rect(self):
        p = self.panel
        return pygame.Rect(p.left + 60, p.top + 190, min(600, p.width - 420), p.height - 230)

    def venn_ok(self):
        self.venn_falsch = self.venn_wahl ^ set(self.a["loesung"])
        self.antwort(sorted(self.venn_wahl))

    def ordnen_tipp(self, i):
        if i not in self.gewaehlt:
            self.gewaehlt.append(i)
        self.aufbauen()

    def ordnen_reset(self):
        self.gewaehlt = []
        self.aufbauen()

    def ordnen_ok(self):
        if len(self.gewaehlt) == len(self.a["schritte"]):
            self.antwort(list(self.gewaehlt))

    def bel_ok(self):
        if None not in self.bel:
            self.antwort(list(self.bel))

    def zahl_ok(self):
        if self.eingabe == "42" and self.a["loesung"] != 42 and self.app.sp.ei("42"):
            self.app.eier_meldung("42 ist die Antwort auf alles – nur nicht auf diese Frage. +25 Bits", "42")
        if self.eingabe.strip("-"):
            self.antwort(int(self.eingabe))

    def joker(self):
        sp = self.app.sp
        falsch = [i for i in range(len(self.a["optionen"])) if i != self.a["loesung"]]
        self.weg = set(random.sample(falsch, min(2, len(falsch) - 1 if len(falsch) > 2 else 1)))
        sp.d["joker"] -= 1
        sp.sichern()
        self.aufbauen()

    def turi_anrufen(self):
        """Anruf-Joker: 85 % richtig und sicher, 10 % falsch, aber Turi gibt zu, es nicht zu wissen,
        5 % falsch, obwohl Turi sich sicher ist."""
        sp = self.app.sp
        sp.d["anruf"] -= 1
        sp.sichern()
        a, z = self.a, random.random()
        richtig = z < 0.85

        def antwort_text(wahr):
            if a["typ"] == "wf":
                w = a["loesung"] if wahr else not a["loesung"]
                return "wahr" if w else "falsch"
            if a["typ"] == "zahl":
                gueltig = {a["loesung"], *a.get("gueltig", ())}          # falsch heißt: auch keine andere gültige Lösung
                daneben = [a["loesung"] + d for d in range(-120, 121) if a["loesung"] + d not in gueltig and a["loesung"] + d >= min(0, a["loesung"])]
                return str(a["loesung"] if wahr else random.choice(sorted(daneben, key=lambda x: abs(x - a["loesung"]))[:4]))
            i = a["loesung"] if wahr else random.choice([j for j in range(len(a["optionen"])) if j != a["loesung"] and j not in self.weg])
            return f"{'ABCD'[i] if len(a['optionen']) <= 4 else i + 1}: {a['optionen'][i]}"
        if richtig:
            text_ = f"Klarer Fall – das ist {antwort_text(True)}. Da bin ich mir sicher!"
        elif z < 0.95:
            text_ = f"Hmm … ehrlich gesagt weiß ich es nicht. Vielleicht {antwort_text(False)}? Aber verlass dich nicht drauf."
        else:
            text_ = f"Ganz sicher: {antwort_text(False)}! Hundertprozentig!"
        self.anruf = (text_, self.t)
        self.app.klang.spiel("plopp")
        self.aufbauen()

    def tipp_um(self):
        self.tipp = not self.tipp

    def antwort(self, x):
        self.ergebnis = x == self.a["loesung"] or x in self.a.get("gueltig", ())
        rest = max(0.0, 1 - self.t / self.limit)
        self.bonus = round(20 * rest) if self.ergebnis else 0     # Tempo-Bonus: bis zu 20 Bits
        self.gegeben = x
        self.app.klang.spiel("richtig" if self.ergebnis else "falsch")
        self.app.sp.antwort(self.a["gen"], self.ergebnis)
        self.app.sp.sichern()
        self.aufbauen()

    def loesung_text(self):
        a = self.a
        if a["typ"] == "tabelle":
            return "letzte Spalte " + " ".join(WF(x) for x in a["werte"][-1])
        if a["typ"] == "wf":
            return "wahr" if a["loesung"] else "falsch"
        if a["typ"] == "mc":
            return a["optionen"][a["loesung"]]
        if a["typ"] == "schaltung":
            return "deine Schaltung passt bei jeder Belegung" if self.ergebnis else "siehe Schaltung"
        if a["typ"] == "venn":
            return "siehe Diagramm (markierte Flächen)"
        if a["typ"] == "ordnen":
            if self.ergebnis:
                return "genau diese Reihenfolge ✓"
            kurz = lambda t: t if len(t) <= 40 else t[:38] + " …"
            return "\n" + "\n".join(f"{i + 1}. {kurz(t)}" for i, t in enumerate(a["schritte"]))
        if a["typ"] == "belegung":
            fmt = lambda b: ", ".join(f"{v} = {WF(x)}" for v, x in zip(a["vars"], b))
            if self.ergebnis:
                return fmt(self.gegeben) + (f"  (auch möglich: {fmt(next(g for g in a['gueltig'] if g != self.gegeben))})"
                                            if len(a["gueltig"]) > 1 else "")
            return "z. B. " + fmt(a["gueltig"][0])
        if a.get("gueltig"):
            if self.ergebnis and getattr(self, "gegeben", None) in a["gueltig"]:
                return f"{self.gegeben} (weitere: {', '.join(map(str, [g for g in a['gueltig'] if g != self.gegeben][:3]))}, …)"
            return "z. B. " + ", ".join(map(str, a["gueltig"][:3]))
        return str(a["loesung"])

    def schliessen(self):
        self.app.schliessen_overlay()
        self.fertig_cb(self.ergebnis, self.bonus)

    def update(self, dt):
        super().update(dt)
        ein = self.app.ein
        if self.ergebnis is None and self.streng and self.t > self.limit:
            self.antwort(object())                       # Zeit abgelaufen: falsch
            self.zeit_um = True
            return
        if self.a["typ"] == "schaltung":
            if self.probe is not None:
                self.schaltung_takt(dt)
                return
            for q in ein.tipps:
                if self.ergebnis is None and not (self.tipp and self.merk):
                    self.schaltung_tipp(q)
        if self.a["typ"] == "venn" and self.ergebnis is None:
            for p in ein.tipps:
                m = venn_region(self.a["n"], self.venn_rect(), p)
                if m is not None:
                    self.venn_wahl ^= {m}
                    self.app.klang.spiel("klick")
        if self.a["typ"] == "zahl" and self.ergebnis is None:
            for e in ein.tasten:
                if e.unicode and e.unicode.isdigit():
                    self.taste(e.unicode)
                elif e.key == pygame.K_MINUS or e.unicode == "-":
                    self.taste("−")
                elif e.key == pygame.K_BACKSPACE:
                    self.taste("⌫")
                elif e.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
                    self.zahl_ok()
                    return
        knoepfe_pruefen(self.knoepfe, ein, self.app.klang)

    def zeichnen(self, s):
        dim = pygame.Surface((W, H), pygame.SRCALPHA)
        dim.fill((0, 0, 0, 140))
        s.blit(dim, (0, 0))
        p = self.panel
        pygame.draw.rect(s, CREME, p, border_radius=26)
        rand = self.farbe if self.ergebnis is None else (GRUEN if self.ergebnis else ROT)
        pygame.draw.rect(s, rand, p, 8, border_radius=26)
        kopf = f"TERMINAL · {self.titel}   " + "★" * self.a.get("stufe", 1)
        platz = p.width - 72 - 250                                       # rechts Platz für Tipp-/50:50-Knopf
        blit_txt(s, kopf, passender_text(kopf, 22, platz, "fett"), (p.left + 36, p.top + 26), GRAU, "fett")
        if self.ergebnis is None:                        # Zeitbalken unter dem Panelrand
            rest = max(0.0, 1 - self.t / self.limit)
            farbe = GRUEN if rest > 0.5 else GOLD if rest > 0.2 else ROT
            pygame.draw.rect(s, (220, 220, 225), (p.left + 30, p.top + 12, p.width - 60, 8), border_radius=4)
            pygame.draw.rect(s, farbe, (p.left + 30, p.top + 12, int((p.width - 60) * rest), 8), border_radius=4)
            if rest > 0:
                lab = f" Tempo-Bonus +{round(20 * rest)} "              # mittig auf dem Zeitbalken, kollidiert mit nichts
                bild = font(15, "fett").render(lab, True, WEISS)
                hg = bild.get_rect(center=(p.centerx, p.top + 16)).inflate(10, 2)
                pygame.draw.rect(s, farbe, hg, border_radius=8)
                s.blit(bild, bild.get_rect(center=hg.center))
            elif self.streng:
                pass
        breite = p.width - 360 if self.ergebnis is None or (self.a.get("graph") or self.a.get("leute") or self.a.get("venn") or self.a["typ"] == "venn") else p.width - 80
        if self.a.get("graphen"):
            breite = p.width - 80
        if self.a.get("leute"):
            breite = p.width - 410
        if self.a.get("graphen") and self.ergebnis is None and not (self.tipp and self.merk):
            n_g = len(self.a["graphen"])
            gb = (p.width - 80 - (n_g - 1) * 16) // n_g
            for i, (n, E, ger) in enumerate(self.a["graphen"]):
                r_ = pygame.Rect(p.left + 40 + i * (gb + 16), p.top + 198, gb, 196)
                graph_zeichnen(s, n, E, r_, ger, 15)
                pygame.draw.rect(s, (230, 235, 245), (r_.left + 6, r_.top + 6, 34, 30), border_radius=8)
                blit_txt(s, str(i + 1), 22, (r_.left + 23, r_.top + 21), (60, 70, 100), "fett", "center")
        if self.a.get("graph") and not (self.tipp and self.merk and self.ergebnis is None):
            oben = p.top + 130 if self.ergebnis is None else p.top + 220
            if self.a.get("graph2"):                     # Isomorphie: G und H untereinander
                oben, schritt = p.top + (84 if self.ergebnis is None else 70), 204 if self.ergebnis is None else 222
                n_, F, namen = self.a["graph2"]
                for i, (E, nm) in enumerate(((self.a["graph"][1], None), (F, namen))):
                    r_ = pygame.Rect(p.right - 320, oben + i * schritt, 290, schritt - 8)
                    graph_zeichnen(s, n_, E, r_, False, 17, nm)
                    blit_txt(s, "GH"[i], 26, (r_.left + 14, r_.top + 8), (60, 70, 100), "fett")
            else:
                graph_zeichnen(s, *self.a["graph"], pygame.Rect(p.right - 320, oben, 290, 260))
        if self.a.get("venn") and not (self.tipp and self.merk and self.ergebnis is None):
            r_v = pygame.Rect(p.right - 330, p.top + 110, 300, 240) if self.ergebnis is None else \
                pygame.Rect(p.right - 255, p.top + 300, 225, 190)
            venn_zeichnen(s, self.a["venn"][0], set(self.a["venn"][1]), r_v)
        if self.a["typ"] == "venn" and not (self.tipp and self.merk and self.ergebnis is None):
            if self.ergebnis is None:
                venn_zeichnen(s, self.a["n"], self.venn_wahl, self.venn_rect())
            else:
                venn_zeichnen(s, self.a["n"], set(self.a["loesung"]), pygame.Rect(p.right - 255, p.top + 300, 225, 190))
        if self.tipp and self.merk and self.ergebnis is None:
            stichpunkte(s, self.merk, pygame.Rect(p.left + 40, p.top + 70, breite, p.height - 100), 26, (47, 111, 220), 6)
            return self.knoepfe_zeichnen(s)
        y = p.top + self.frage_oben()
        if self.a.get("leute"):
            self.leute_zeichnen(s)
        if self.vorab_nr < len(self.vorab):              # Zwischenfrage der geführten Aufgabe
            v = self.vorab[self.vorab_nr]
            y += textblock(s, v["frage"], 28, pygame.Rect(p.left + 40, y, p.width - 420, 300)) + 8
            textblock(s, self.vorab_hinweis, 22, pygame.Rect(p.left + 40, y, p.width - 420, 90),
                      (210, 80, 80) if self.vorab_weg else (30, 130, 60))
            return self.knoepfe_zeichnen(s)
        if self.a["typ"] == "schaltung":
            return self.schaltung_bild(s)
        if self.a["typ"] == "tabelle":
            textblock(s, self.a["frage"], 30, pygame.Rect(p.left + 40, y, p.width - 80, 80))
            self.tabelle_zeichnen(s)
            if self.ergebnis is not None:
                rx = p.right - 320
                blit_txt(s, "Richtig!" if self.ergebnis else "Leider falsch.", 44, (rx, p.top + 150),
                         GRUEN if self.ergebnis else ROT, "titel")
                if self.ergebnis and self.bonus:
                    blit_txt(s, f"Tempo-Bonus +{self.bonus}", 24, (rx, p.top + 210), GRUEN, "fett")
                if not self.a.get("graph"):
                    s.blit(anim("jubeln" if self.ergebnis else "kopfrauchen").bild(self.t, 170, 10), (rx + 40, p.top + 250))
            elif self.app.sp.d.get("god"):
                blit_txt(s, f"[God Mode] {self.loesung_text()}", 22, (p.left + 40, p.top + 40), ROT, "fett")
            return self.knoepfe_zeichnen(s)
        y += textblock(s, self.a["frage"], self.frage_px(breite), pygame.Rect(p.left + 40, y, breite, 400))
        if self.ergebnis is None and self.app.sp.d.get("god"):
            blit_txt(s, f"[God Mode] Lösung: {self.loesung_text().replace(chr(10), "  ")[:140]}", 22, (p.left + 40, p.top + 40), ROT, "fett")
        if self.ergebnis is None:
            if self.a["typ"] == "zahl":
                r = pygame.Rect(p.left + 40, p.bottom - 116, 360, 76)
                pygame.draw.rect(s, WEISS, r, border_radius=12)
                pygame.draw.rect(s, NAVY, r, 3, border_radius=12)
                cur = "|" if int(self.t * 2) % 2 else ""
                blit_txt(s, (self.eingabe.replace("-", "−") or "") + cur, 40, (r.left + 20, r.centery), NAVY, "fett", "midleft")
                blit_txt(s, "Antwort:", 22, (r.left, r.top - 30), GRAU, "fett")
        else:
            y += 20
            if self.ergebnis:
                kopf = "Richtig!" + (f"   Tempo-Bonus +{self.bonus} Bits" if self.bonus else "")
                blit_txt(s, kopf, passender_text(kopf, 44, p.width - self.rand_rechts() - 10, "titel"), (p.left + 40, y), GRUEN, "titel")
                if not (self.a.get("graph") or self.a.get("leute") or self.a.get("venn") or self.a["typ"] == "venn"):                # sonst stünde der Droide auf der Zeichnung
                    s.blit(anim(jubel_anim()).bild(self.t, 170, 10), (p.right - 200, p.bottom - 290))
            else:
                blit_txt(s, "Zeit abgelaufen!" if getattr(self, "zeit_um", False) else "Leider falsch.", 44,
                         (p.left + 40, y), ROT, "titel")
                if self.a.get("gegenbeispiel") and not getattr(self, "zeit_um", False):   # Mia hat ein Gegenbeispiel
                    mentor_zeichnen(s, "mia", "Gegenbeispiel: " + self.a["gegenbeispiel"], (p.right - 20, p.bottom - 90),
                                    self.t, namensfarbe=GRAU)
                elif not (self.a.get("graph") or self.a.get("leute") or self.a.get("venn") or self.a["typ"] == "venn"):                # sonst stünde der Droide auf der Zeichnung
                    s.blit(anim("kopfrauchen").bild(self.t, 170, 10), (p.right - 200, p.bottom - 290))
            y += 62
            y += textblock(s, f"Lösung: {self.loesung_text()}", 30, pygame.Rect(p.left + 40, y, p.width - self.rand_rechts(), 200), NAVY)
            y += 10
            textblock(s, self.a.get("erklaerung", ""), 26, pygame.Rect(p.left + 40, y, p.width - self.rand_rechts(), 260), (47, 111, 220))
        an = getattr(self, "anruf", None)
        if an and self.ergebnis is None:
            box = pygame.Rect(p.left + 200, p.bottom - 330, p.width - 500, 96)
            fig = anim("turi_winken").bild(self.t, 130, 8)
            s.blit(fig, fig.get_rect(bottomright=(box.left - 10, box.bottom + 20)))
            pygame.draw.rect(s, (245, 235, 255), box, border_radius=16)
            pygame.draw.rect(s, (138, 79, 209), box, 3, border_radius=16)
            blit_txt(s, "☎ TURI AM TELEFON", 16, (box.left + 14, box.top + 8), (138, 79, 209), "fett")
            sichtbar = T(an[0])[:int((self.t - an[1]) * 40)]           # Turi spricht nach und nach
            textblock(s, sichtbar, 22, pygame.Rect(box.left + 14, box.top + 30, box.width - 28, box.height - 34), NAVY)
        self.knoepfe_zeichnen(s)

    def schaltung_bild(self, s):
        p = self.panel
        textblock(s, self.a["frage"], 32, pygame.Rect(p.left + 40, p.top + 84, p.width - 80, 50))
        self.schaltung_zeichnen(s)
        fuss = pygame.Rect(p.left + 40, p.bottom - 112, p.width - 360, 90)
        if self.ergebnis is None:
            self.gatter_legende(s)
            if self.probe is not None:
                text_, farbe = f"Teste Belegung {max(1, self.probe['nr'] + 1)} von {len(self.probe['alle'])} …", NAVY
            elif self.probe_text:
                text_, farbe = self.probe_text + (f"  Versuch {self.versuche + 1} von 3." if self.versuche else ""), ROT
            else:
                text_, farbe = "Tippe auf die Plätze, um Gatter einzusetzen. Mit den Schaltern links probierst du Belegungen aus.", GRAU
            textblock(s, text_, 22, fuss, farbe)
            if self.app.sp.d.get("god"):
                blit_txt(s, "[God Mode] " + " ".join(x or "–" for x in self.a["soll"]), 22, (p.left + 40, p.top + 46), ROT, "fett")
        else:
            kopf = "Richtig!" + (f"   Tempo-Bonus +{self.bonus} Bits" if self.bonus else "") if self.ergebnis else \
                "Zeit abgelaufen! So geht es:" if getattr(self, "zeit_um", False) else "Leider falsch. So geht es:"
            blit_txt(s, kopf, 34, (p.left + 40, p.top + 128), GRUEN if self.ergebnis else ROT, "titel")
            textblock(s, self.a["erklaerung"], 20, pygame.Rect(p.left + 40, p.top + 176, p.width - 80, 60), (47, 111, 220))
        self.knoepfe_zeichnen(s)

    def knoepfe_zeichnen(self, s):
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


# ---------------------------------------------------------------- Bauteile für Schaltungen (Symbole nach IEC wie im Skript)
def gatter_zeichnen(s, mitte, art, t, f=1.0):
    """art: "and", "or", "not", "" (Leitung ohne Gatter) oder None (leerer Platz)."""
    x, y = mitte
    r_ = pygame.Rect(0, 0, int(68 * f), int(56 * f))
    r_.center = (x, y)
    if art in ("", None):
        pygame.draw.rect(s, (255, 250, 225) if art is None else (240, 242, 247), r_, border_radius=10)
        for k in range(0, r_.width, 12):                 # gestrichelter Rand: hier kann etwas hin
            for yy in (r_.top, r_.bottom - 2):
                pygame.draw.line(s, (170, 150, 90) if art is None else (175, 182, 198), (r_.left + k, yy), (min(r_.right, r_.left + k + 6), yy), 2)
        if art is None:
            blit_txt(s, "?", int(34 + 4 * math.sin(t * 4)), r_.center, (170, 130, 30), "fett", "center")
        else:
            pygame.draw.line(s, (120, 130, 150), (r_.left, y), (r_.right, y), 3)
            blit_txt(s, "¬ ?", 15, (x, y - 14), (130, 138, 155), "fett", "center")
        return
    pygame.draw.rect(s, WEISS, r_, border_radius=6)
    pygame.draw.rect(s, NAVY, r_, 3, border_radius=6)
    blit_txt(s, {"and": "&", "or": "≥1", "not": "1"}[art], int(28 * f), r_.center, NAVY, "fett", "center")
    if art == "not":                                     # Kreis am Ausgang: Negation
        pygame.draw.circle(s, WEISS, (r_.right + int(6 * f), y), int(7 * f))
        pygame.draw.circle(s, NAVY, (r_.right + int(6 * f), y), int(7 * f), 3)


def schalter_zeichnen(s, name, mitte, an):
    x, y = mitte
    blit_txt(s, name, 28, (x - 46, y), NAVY, "fett", "center")
    r_ = pygame.Rect(x - 26, y - 18, 72, 36)
    pygame.draw.rect(s, GRUEN if an else (150, 156, 170), r_, border_radius=18)
    pygame.draw.rect(s, NAVY, r_, 3, border_radius=18)
    pygame.draw.circle(s, WEISS, (r_.right - 18 if an else r_.left + 18, y), 13)
    blit_txt(s, WF(an), 20, (r_.left + 20 if an else r_.right - 20, y), WEISS, "fett", "center")


def lampe_zeichnen(s, mitte, an, t):
    """Lampe mit Gesicht: strahlt bei w, schläft bei f, schaut fragend, solange ein Gatter fehlt."""
    x, y = mitte
    if an:
        for k in range(10):
            w_ = k * math.pi / 5 + t * 0.6
            a_, b_ = 56, 70 + 6 * math.sin(t * 5 + k)
            pygame.draw.line(s, GOLD, (x + a_ * math.cos(w_), y + a_ * math.sin(w_)), (x + b_ * math.cos(w_), y + b_ * math.sin(w_)), 5)
        y += int(3 * math.sin(t * 8))
    sockel = pygame.Rect(x - 17, y + 34, 34, 26)
    pygame.draw.rect(s, (140, 146, 160), sockel, border_radius=6)
    for k in (8, 16):
        pygame.draw.line(s, (95, 100, 115), (sockel.left, sockel.top + k), (sockel.right, sockel.top + k), 3)
    pygame.draw.circle(s, (255, 222, 70) if an else (214, 220, 232), (x, y), 42)
    pygame.draw.circle(s, NAVY, (x, y), 42, 3)
    pygame.draw.circle(s, (255, 250, 210) if an else (238, 241, 248), (x - 16, y - 20), 8)
    for d in (-14, 14):
        if an:
            pygame.draw.circle(s, NAVY, (x + d, y - 4), 6)
            pygame.draw.circle(s, WEISS, (x + d + 2, y - 6), 2)
            pygame.draw.circle(s, (250, 150, 110), (x + d * 2 - (2 if d > 0 else -2), y + 8), 5)
        elif an is None:
            pygame.draw.circle(s, NAVY, (x + d, y - 4), 5)
        else:
            pygame.draw.arc(s, NAVY, (x + d - 8, y - 10, 16, 12), math.pi, 2 * math.pi, 3)
    if an:
        pygame.draw.arc(s, NAVY, (x - 16, y - 8, 32, 30), math.pi, 2 * math.pi, 4)
    else:
        pygame.draw.circle(s, NAVY, (x, y + 16), 5, 2)
        if an is False:
            for k in range(2):
                z = (t * 0.5 + k * 0.5) % 1
                blit_txt(s, "z", int(16 + 12 * z), (x + 36 + 22 * z, y - 34 - 34 * z), (110, 120, 150), "fett", "center")
    blit_txt(s, "wahr" if an else "?" if an is None else "falsch", 22, (x, y + 76), GRUEN if an else GRAU, "fett", "center")


# ---------------------------------------------------------------- Ergebnis, Quiz, Shop, Sammlung, Bonus, Erfolge
# ---------------------------------------------------------------- Rennen (andere Perspektive: Straße von der Seite)
class Rennen(Szene):
    """Formel-Rallye: Das Droiden-Auto fährt nach rechts, jede Spur trägt am Tor eine Antwort.
    Spur wechseln (↑/↓, Wischen oder auf die Spur tippen), durch das Tor mit der richtigen Antwort fahren.
    → / Leertaste: Gas geben, wenn man sich sicher ist. 10 Tore = Ziel, falsche Tore kosten ein Herz."""
    TORE = 10
    STRASSE = (300, 690)              # Oberkante/Unterkante der Fahrbahn
    AUTO_X = 230
    NAME = "FORMEL-RALLYE"
    STUFE = 1
    T_MINUS, T_PLUS = (pygame.K_UP, pygame.K_w), (pygame.K_DOWN, pygame.K_s)
    T_LOS = (pygame.K_RIGHT, pygame.K_d, pygame.K_SPACE, pygame.K_RETURN)
    W_MINUS, W_PLUS = "hoch", "runter"
    GAS_TXT = "→ / Leertaste"
    ZEIGE_GAS = True
    HINWEIS = "Schild antippen = Turbo durchs Tor · Bits sammeln, Bugs ausweichen"

    def __init__(self, app, lid):
        super().__init__(app)
        self.lid = lid
        self.w, self.lv = level_info(lid)
        self.musik = self.w["musik"]
        self.boss = False
        self.gids = self.lv[2]
        self.r = neuer_zufall()
        self.herzen = self.max_herzen = app.sp.d["herzen"]
        self.fehler = 0
        self.bits = 0
        self.tor_nr = 0
        self.weg = 0.0                # gefahrene Strecke (für Streifen und Panorama)
        self.spur = 0.0               # aktuelle (gleitende) Spur des Autos
        self.ziel_spur = 0
        self.schleudern = 0.0
        self.meldung = None           # (bis, text, farbe, erklärung)
        self.funken = []
        self.ende = None
        self.dinge = []               # [x, spur, art]: "bit" einsammeln, "bug" ausweichen
        self.gas = False              # wird schon vor dem ersten update gezeichnet
        self.knoepfe = [Knopf((20, 20, 150, 56), "◀ Karte", lambda: app.wechsel(Karte(app)), GRAU, 22,
                              taste=(pygame.K_ESCAPE,))]
        self.neue_frage()

    # ---- Aufgaben
    def passt(self, a):
        if a.get("graph") or a.get("graphen") or a["typ"] not in ("wf", "mc", "zahl"):
            return False
        if len(zeilen_fuer(a["frage"], 32, W - 440)) > 3:              # passt nicht auf die Fragetafel
            return False
        if a["typ"] == "mc":
            return all(font(20, "fett").size(str(o))[0] < 420 for o in a["optionen"])
        return True

    def neue_frage(self):
        for _ in range(40):
            gid = gid_wahl(self.app.sp, self.gids, self.r, self.STUFE)  # im Rennen nur leichte Aufgaben
            a = aufgaben.erzeuge(gid, self.r)
            if self.passt(a):
                break
        if a["typ"] == "wf":
            opts, ok = ["wahr", "falsch"], 0 if a["loesung"] else 1
        elif a["typ"] == "mc":
            opts, ok = [str(o) for o in a["optionen"]], a["loesung"]
        else:                          # Zahl: richtige Zahl und Nachbarn auf die Spuren verteilen
            z = a["loesung"]
            gueltig = set(a.get("gueltig", ())) | {z}       # mehrere richtige Antworten: keine davon als „falsch“ anbieten
            weite = 7
            kand = []
            while len(kand) < 2:                           # viele gültige Antworten: Suchbereich vergrößern
                kand = [z + d for d in range(-weite + 1, weite + 1) if z + d >= 0 and z + d not in gueltig]
                weite *= 2
            opts = [z] + self.r.sample(kand, 2)
            self.r.shuffle(opts)
            ok = opts.index(z)
            opts = [str(o) for o in opts]
        self.a, self.opts, self.ok = a, opts, ok
        self.tor_x = float(W + 120) + 500             # erst die Frage lesen, dann kommt das Tor ins Bild
        zeit = 6.5 + 0.03 * len(a["frage"])
        self.tempo = (self.tor_x - self.AUTO_X) / zeit
        self.losgefahren = False
        self.turbo_weg = 0.0
        self.ziel_spur = min(self.ziel_spur, len(opts) - 1)

    def dinge_bewegen(self, dx):
        for d in self.dinge:
            d[0] -= dx
        n = len(self.opts)
        y_auto = round(self.spur)
        for d in self.dinge:
            if d[2] and abs(d[0] - self.AUTO_X) < 60 and d[1] == y_auto:
                if d[2] == "bit":
                    self.bits += 2
                    self.app.klang.spiel("bit")
                elif self.schleudern <= 0:
                    self.bits = max(0, self.bits - 5)
                    self.schleudern = 0.9
                    self.app.klang.spiel("aua")
                d[2] = None
        self.dinge = [d for d in self.dinge if d[0] > -100 and d[2] and d[1] < n]
        # neue Dinge nur zwischen Auto und Tor, mit Abstand zum Tor
        letzte = max([d[0] for d in self.dinge], default=0)
        if letzte < W + 60 and self.tor_x > W + 350 and self.r.random() < 0.5:
            art = "bug" if self.r.random() < 0.35 else "bit"
            self.dinge.append([W + 120 + self.r.uniform(0, 200), self.r.randrange(n), art])

    def schild_rects(self):
        rs = []
        for i, opt in enumerate(self.opts):
            y, h = self.spur_y(i)
            px = passender_text(opt, 28, 420, "fett")
            r = pygame.Rect(0, 0, max(150, font(px, "fett").size(opt)[0] + 40), min(74, h - 14))
            r.midleft = (int(self.tor_x) - 6, y)
            rs.append(r)
        return rs

    def spur_aus_tipp(self, p):
        n = len(self.opts)
        if self.STRASSE[0] <= p[1] <= self.STRASSE[1] and p[0] < W - 180:
            return min(n - 1, int((p[1] - self.STRASSE[0]) / ((self.STRASSE[1] - self.STRASSE[0]) / n)))
        return None

    def gas_rect(self):
        return pygame.Rect(W - 170, self.STRASSE[1] - 140, 150, 130)

    def spur_y(self, i, n=None):
        n = n or len(self.opts)
        o, u = self.STRASSE
        h = (u - o) / n
        return o + h * (i + 0.5), h

    # ---- Ablauf
    def update(self, dt):
        super().update(dt)
        e = self.app.ein
        knoepfe_pruefen(self.knoepfe, e, self.app.klang)
        if self.ende is not None:
            if self.t > self.ende[1]:
                self.app.wechsel(Ergebnis(self.app, self, self.ende[0]))
            return
        n = len(self.opts)
        los = False
        for ev in e.tasten:
            if ev.key in self.T_MINUS:
                self.ziel_spur = max(0, self.ziel_spur - 1)
            elif ev.key in self.T_PLUS:
                self.ziel_spur = min(n - 1, self.ziel_spur + 1)
            elif ev.key in self.T_LOS:
                los = True
            elif pygame.K_1 <= ev.key < pygame.K_1 + n:
                self.ziel_spur, los = ev.key - pygame.K_1, True
        for wi in e.wisch_neu:
            if wi == self.W_MINUS:
                self.ziel_spur = max(0, self.ziel_spur - 1)
            elif wi == self.W_PLUS:
                self.ziel_spur = min(n - 1, self.ziel_spur + 1)
        for p in e.tipps:
            if self.gas_rect().collidepoint(p):
                los = True
                continue
            for i, r in enumerate(self.schild_rects()):                # Schild antippen = diese Spur, los!
                if r.inflate(30, 10).collidepoint(p):
                    self.ziel_spur, los = i, True
                    break
            else:
                i = self.spur_aus_tipp(p)
                if i is not None:
                    self.ziel_spur = i
        if los and self.meldung is None:
            if not self.losgefahren:
                self.app.klang.spiel("turbo")
            self.losgefahren = True                    # Turbo bis zum Tor
        tasten = pygame.key.get_pressed()
        halten = any(tasten[k] for k in self.T_LOS) or \
            any(self.gas_rect().collidepoint(p) for p in e.zeiger.values())
        self.spur += (self.ziel_spur - self.spur) * min(1.0, dt * 10)
        if self.meldung and self.t < self.meldung[0]:
            v = 120.0                                  # kurze Pause nach dem Tor: Auflösung lesen
        else:
            self.meldung = None
            turbo = self.losgefahren or halten
            v = self.tempo * (3.0 if turbo else 1.0)
            if turbo and self.tor_x > self.AUTO_X + 300:
                self.turbo_weg += v * dt               # Strecke im Turbo → Bonus, wenn das Tor richtig ist
            self.tor_x -= v * dt
            self.dinge_bewegen(v * dt)
        self.gas = self.meldung is None and (self.losgefahren or halten)
        self.weg += (v + 260) * dt
        self.schleudern = max(0.0, self.schleudern - dt)
        for f in self.funken:
            f[0] += f[2] * dt; f[1] += f[3] * dt; f[3] += 500 * dt; f[4] -= dt
        self.funken = [f for f in self.funken if f[4] > 0]
        if self.meldung is None and self.tor_x <= self.AUTO_X + 40:
            self.durchfahren(round(self.spur))

    def durchfahren(self, spur):
        richtig = spur == self.ok
        self.app.sp.antwort(self.a["gen"], richtig)
        self.tor_nr += 1
        y, _ = self.spur_y(spur)
        if richtig:
            self.app.klang.spiel("richtig")
            self.bits += 10
            for _ in range(40):
                w_ = self.r.uniform(0, 2 * math.pi)
                self.funken.append([self.AUTO_X + 60, y, math.cos(w_) * 320, math.sin(w_) * 320 - 200, 0.9,
                                    self.r.choice([GOLD, GRUEN, WEISS])])
            bonus = int(self.turbo_weg / 60)
            self.bits += bonus
            self.meldung = (self.t + 1.0, "Richtig!" + (f"  Turbo-Bonus +{bonus}" if bonus else ""), GRUEN, "")
        else:
            self.app.klang.spiel("falsch")
            self.fehler += 1
            self.herzen -= 1
            self.schleudern = 1.2
            self.meldung = (self.t + 3.5, f"Richtig wäre: {self.opts[self.ok]}", ROT, self.a.get("erklaerung", ""))
        if self.herzen <= 0:
            self.ende = (False, self.t + 2.0)
        elif self.tor_nr >= self.TORE:
            self.ende = (True, self.t + 2.0)
        else:
            alt = self.meldung
            self.neue_frage()
            self.tor_x = float(W + 120) + 380          # das neue Tor taucht erst nach der Auflösung auf
            self.meldung = alt

    # ---- Zeichnen
    def zeichnen(self, s):
        if not hintergrund(s, self.w["id"], self.weg):
            himmel(s, self.w["farbe"], self.weg * 0.1)
        o, u = self.STRASSE
        n = len(self.opts)
        # hinterer Grünstreifen mit Bäumen (langsamer = weiter weg)
        pygame.draw.rect(s, (96, 170, 78), (0, o - 64, W, 64))
        pygame.draw.rect(s, (80, 150, 66), (0, o - 64, W, 6))
        for x in range(-int(self.weg * 0.6) % 220 - 220, W + 220, 220):
            pygame.draw.rect(s, (110, 75, 45), (x + 96, o - 70, 10, 26))
            for dx, dy, rr, c in ((86, -84, 26, (46, 120, 60)), (112, -90, 30, (58, 140, 66)), (100, -108, 24, (72, 160, 76))):
                pygame.draw.circle(s, c, (x + dx, o + dy), rr)
        # Asphalt mit leichtem Verlauf (oben dunkler = weiter weg)
        for k in range(0, u - o, 6):
            c = 64 + int(18 * k / (u - o))
            pygame.draw.rect(s, (c, c + 2, c + 10), (0, o + k, W, 6))
        for x in range(-int(self.weg * 1.3) % 90, W, 90):                       # Asphalt-Körnung
            for j in range(4):
                yy = o + 20 + ((x * 7 + j * 131) % (u - o - 40))
                pygame.draw.circle(s, (92, 94, 104), (x + j * 21, yy), 2)
        # Bordsteine rot/weiß
        for x in range(-int(self.weg) % 120 - 120, W, 120):
            for yy in (o - 12, u):
                pygame.draw.rect(s, (220, 50, 50), (x, yy, 60, 12))
                pygame.draw.rect(s, WEISS, (x + 60, yy, 60, 12))
        pygame.draw.rect(s, (96, 170, 78), (0, u + 12, W, H - u))
        # Spurmarkierungen
        for i in range(1, n):
            y = o + (u - o) * i / n
            for x in range(-int(self.weg) % 120 - 120, W, 120):
                pygame.draw.rect(s, (240, 240, 240), (x, int(y) - 3, 64, 6), border_radius=3)
        # Fahrtwind beim Gasgeben
        if getattr(self, "gas", False) and self.meldung is None:
            for k in range(14):
                yy = o + ((k * 97 + int(self.t * 60)) % (u - o))
                xx = W - ((k * 211 + int(self.t * 1900)) % (W + 300))
                pygame.draw.line(s, (220, 225, 240), (xx, yy), (xx + 120, yy), 2)
        # Torbrücke mit Schildern
        if self.tor_x < W + 400 and not (self.meldung and self.meldung[2] == GRUEN and self.tor_x > W):
            tx = int(self.tor_x)
            if self.tor_nr == self.TORE - 1:                                   # letztes Tor: Ziellinie
                for k in range((u - o) // 20 + 1):
                    for j in range(2):
                        pygame.draw.rect(s, WEISS if (k + j) % 2 else NAVY, (tx - 40 + j * 20, o + k * 20, 20, 20))
            for yy in (o - 120, u - 10):                                       # Pfosten oben/unten mit Fuß
                pygame.draw.rect(s, (40, 44, 56), (tx - 34, yy + 100 if yy > o else yy, 20, 30 if yy > o else 120),
                                 border_radius=4)
            pygame.draw.rect(s, (90, 96, 112), (tx - 30, o - 120, 12, u - o + 120))
            pygame.draw.rect(s, (130, 136, 150), (tx - 30, o - 120, 4, u - o + 120))
            pygame.draw.rect(s, (60, 64, 78), (tx - 40, o - 126, 40, 14), border_radius=4)
            for k in range(3):                                                 # Lauflichter oben
                an = int(self.t * 6 + k) % 3 == 0
                pygame.draw.circle(s, GOLD if an else (90, 80, 40), (tx - 30 + k * 8 + 6, o - 119), 3)
            for i, (opt, r) in enumerate(zip(self.opts, self.schild_rects())):
                y = r.centery
                px = passender_text(opt, 28, 420, "fett")
                if i == self.ziel_spur and self.meldung is None:
                    pygame.draw.rect(s, GOLD, r.inflate(14, 14), 5, border_radius=14)
                richtig_zeigen = self.meldung and self.tor_nr and i == self.ok
                grund = (36, 140, 80) if richtig_zeigen else (28, 92, 170)
                pygame.draw.rect(s, (0, 0, 0), r.move(5, 6), border_radius=10)          # Schatten
                pygame.draw.rect(s, grund, r, border_radius=10)
                pygame.draw.rect(s, WEISS, r.inflate(-8, -8), 3, border_radius=8)
                pygame.draw.polygon(s, WEISS, [(r.right + 2, y - 10), (r.right + 16, y), (r.right + 2, y + 10)])
                blit_txt(s, opt, px, r.center, WEISS, "fett", "center")
        for x, sp_, art in self.dinge:
            yy, hh = self.spur_y(sp_)
            if art == "bit":
                pygame.draw.circle(s, (180, 120, 10), (int(x), int(yy)), 17)
                pygame.draw.circle(s, GOLD, (int(x), int(yy)), 14)
                blit_txt(s, "1", 20, (int(x), int(yy)), WEISS, "titel", "center")
            else:
                b = anim("bug").bild(self.t, int(min(80, hh * 0.7)), 8)
                s.blit(b, b.get_rect(center=(int(x), int(yy))))
        # Auto mit Schatten, Abgas und Federung
        y = o + (self.spur + 0.5) * (u - o) / n
        _, h = self.spur_y(0)
        hoehe = int(min(150, h * 1.05))
        self.auto_zeichnen(s, y + hoehe * 0.36, hoehe)
        for f in self.funken:
            pygame.draw.circle(s, f[5], (int(f[0]), int(f[1])), 4)
        if self.ende and self.ende[0]:                                         # Konfetti im Ziel
            for k in range(60):
                xx = (k * 173 + int(self.t * 80)) % W
                yy = (k * 89 + int(self.t * (160 + k % 5 * 30))) % H
                pygame.draw.rect(s, [GOLD, ROT, GRUEN, (47, 111, 220), WEISS][k % 5], (xx, yy, 8, 12))
        self.hud_zeichnen(s)

    AUTO_RAEDER = ((98, 207, 1.0), (328, 210, 0.94))              # Radmitten in auto_karosserie.png und Größe
    auto_bilder = {}

    def auto_zeichnen(self, s, boden, hoehe):
        """Auto aus Karosserie und rollenden Rädern (auto_bauen.py): Raddrehung aus gefahrenem Weg und Radradius."""
        m = round(hoehe * 0.9 / 258, 3)
        if m not in self.auto_bilder:
            lade = lambda n: pygame.image.load(A("fig", f"auto_{n}.png")).convert_alpha()
            karo, rad, felge = lade("karosserie"), lade("rad"), lade("felge")
            raeder = []
            for _x, _y, g in self.AUTO_RAEDER:
                bilder = [pygame.transform.rotozoom(felge, -w, m * g) for w in range(0, 360, 6)]
                unscharf = pygame.Surface(pygame.transform.rotozoom(felge, 0, m * g).get_size(), pygame.SRCALPHA)
                for k in range(12):                                # schnelle Fahrt: Speichen verwischen
                    b = pygame.transform.rotozoom(felge, k * 6, m * g)
                    b.set_alpha(max(22, 255 // (k + 1)))
                    unscharf.blit(b, b.get_rect(center=unscharf.get_rect().center))
                raeder.append((pygame.transform.rotozoom(rad, 0, m * g), bilder, unscharf))
            self.auto_bilder[m] = karo, raeder
        karo, raeder = self.auto_bilder[m]
        radius = 49.5 * m
        dt = max(1e-3, self.t - getattr(self, "_auto_t", self.t - 1 / 60))
        weg = self.weg - getattr(self, "_auto_weg", self.weg)
        if self.t != getattr(self, "_auto_t", None):
            v = weg / dt if 0 <= weg < 400 else 0.0
            # höchstens 26° je Bild: sonst scheinen die fünf Speichen (72°) bei wenigen Bildern pro Sekunde rückwärts zu laufen
            self._auto_grad = getattr(self, "_auto_grad", 0.0) + min(26.0, math.degrees(max(0.0, weg) / radius))
            alt = getattr(self, "_auto_v", v)
            self._auto_v = alt + (v - alt) * min(1, dt * 8)
            nase = max(-1.0, min(1.0, (v - alt) / 250)) * 5 if dt < 0.2 else 0      # Beschleunigen hebt die Nase, Bremsen senkt sie
            lenk = (self.spur - self.ziel_spur) * 5                                  # Spurwechsel: leicht in die Fahrtrichtung neigen
            ziel = max(-7.0, min(7.0, nase + lenk))
            self._auto_neig = getattr(self, "_auto_neig", 0.0) + (ziel - getattr(self, "_auto_neig", 0.0)) * min(1, dt * 9)
        self._auto_t, self._auto_weg = self.t, self.weg
        v = getattr(self, "_auto_v", 0.0)
        neig = getattr(self, "_auto_neig", 0.0)
        if self.schleudern > 0:
            neig += math.sin(self.schleudern * 18) * 20 * self.schleudern
        faehrt = min(1.0, v / 120)
        federn = (math.sin(self.weg * 0.045) * 1.6 + math.sin(self.weg * 0.11) * 0.8) * faehrt + math.sin(self.t * 34) * 0.5
        breite, mitte = karo.get_width() * m, self.AUTO_X - 18
        sch = pygame.Surface((int(breite * 0.98), int(20 * m * 2)), pygame.SRCALPHA)
        pygame.draw.ellipse(sch, (0, 0, 0, 90), sch.get_rect())
        s.blit(sch, sch.get_rect(center=(mitte, boden)))
        for k in range(6):                                                     # Abgaswölkchen
            ph = (self.t * (3 if getattr(self, "gas", False) else 1.6) + k / 6) % 1
            c = int(200 + 40 * ph)
            pygame.draw.circle(s, (c, c, c), (int(mitte - breite * 0.49 - ph * 120), int(boden - 38 * m - ph * 20)),
                               int(4 + 14 * ph), 0 if ph < 0.7 else 2)
        w = math.radians(neig)
        dreh = lambda dx, dy: (mitte + dx * math.cos(w) + dy * math.sin(w), boden - radius - dx * math.sin(w) + dy * math.cos(w))
        achse = 207                                                            # Höhe der Hinterachse im Bild
        im = pygame.transform.rotozoom(karo, neig, m)
        cx, cy = dreh(0, (karo.get_height() / 2 - achse) * m)
        s.blit(im, im.get_rect(center=(cx, cy + federn)))
        schleudert = self.schleudern > 0
        for (rx, ry, g), (rad, bilder, unscharf) in zip(self.AUTO_RAEDER, raeder):
            dx, dy = (rx - karo.get_width() / 2) * m, (ry - achse) * m
            x, y = dreh(dx, dy) if schleudert else (mitte + dx, boden - radius * g)      # Räder bleiben auf der Straße
            s.blit(rad, rad.get_rect(center=(x, y)))
            grad = getattr(self, "_auto_grad", 0.0) / g % 360
            b = bilder[int(grad / 6) % len(bilder)]
            s.blit(b, b.get_rect(center=(x, y)))
            tempo = min(1.0, max(0.0, (v / radius - 14) / 12))                 # ab etwa zwei Umdrehungen pro Sekunde verwischen
            if tempo > 0:
                unscharf.set_alpha(int(200 * tempo))
                s.blit(unscharf, unscharf.get_rect(center=(x, y)))

    def hud_zeichnen(self, s):
        o, u = self.STRASSE
        # Fragetafel
        p = pygame.Rect(190, 14, W - 380, 200)
        pygame.draw.rect(s, CREME, p, border_radius=18)
        pygame.draw.rect(s, self.w["farbe"], p, 5, border_radius=18)
        blit_txt(s, f"{self.NAME} · Tor {min(self.tor_nr + 1, self.TORE)}/{self.TORE}", 20, (p.left + 24, p.top + 12),
                 GRAU, "fett")
        if self.meldung:
            blit_txt(s, self.meldung[1], 34, (p.centerx, p.top + 44), self.meldung[2], "titel" if self.meldung[1].isascii() or self.meldung[1].startswith("Richtig!") else "fett", "midtop")
            if self.meldung[3]:
                textblock(s, self.meldung[3], 22, pygame.Rect(p.left + 30, p.top + 96, p.width - 60, 100), NAVY, True)
        else:
            textblock(s, self.a["frage"], 32, pygame.Rect(p.left + 30, p.top + 44, p.width - 60, 150), NAVY, True)
            if not self.losgefahren:
                blit_txt(s, self.HINWEIS, 18,
                         (p.centerx, p.bottom - 14), GRAU, "fett", "midbottom")
        for i in range(self.max_herzen):
            herz(s, (W - 160 + (i % 5) * 32, 40 + (i // 5) * 34), i < self.herzen)
        bits_pille(s, self.bits)
        # GAS-Knopf (blinkt, solange das Tor wartet)
        g = self.gas_rect()
        bereit = self.tor_x < W and not self.losgefahren and self.meldung is None
        if self.ZEIGE_GAS:
            pygame.draw.rect(s, (40, 40, 48), g, border_radius=16)
            if bereit and int(self.t * 3) % 2:
                pygame.draw.rect(s, GOLD, g, 4, border_radius=16)
            blit_txt(s, "GAS", 34, (g.centerx, g.centery - 14), GOLD, "titel", "center")
            blit_txt(s, self.GAS_TXT, 16, (g.centerx, g.bottom - 24), WEISS, "fett", "center")
        if self.ende:
            blit_txt(s, "ZIEL!" if self.ende[0] else "Motorschaden …", 80, (W // 2, H // 2), GOLD if self.ende[0] else ROT,
                     "titel", "center")
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


class SiebRennen(Rennen):
    """Siebformel wie in der Klausur: Text lesen, die 7 Zahlen in die Formel für |A ∪ B ∪ C| eintragen.
    Jedes Tor füllt die nächste Lücke – kein Kopfrechnen, nur die richtige Zahl aus dem Text finden."""
    NAME = "SIEBFORMEL-RALLYE"
    TORE = 7
    GESCHICHTEN = [  # (A, B, C, Einleitung, Namen der Mengen, Frage)
        ("S", "G", "K", "Im Spieleclub spielen …", ("Schach", "Go", "Skat"), "Wie viele spielen mindestens eins?"),
        ("L", "M", "G", "In der Klausur lösen …", ("die Logik-Aufgabe", "die Mengen-Aufgabe", "die Graphen-Aufgabe"),
         "Wie viele lösen mindestens eine?"),
        ("K", "T", "S", "In der Mensa nehmen …", ("Kaffee", "Tee", "Saft"), "Wie viele nehmen mindestens ein Getränk?"),
    ]

    def __init__(self, app, lid):
        r = neuer_zufall()
        while True:
            t = r.randint(1, 5)
            ab, ac, bc = (t + r.randint(1, 8) for _ in range(3))
            a, b, c = ab + ac - t + r.randint(2, 15), ab + bc - t + r.randint(2, 15), ac + bc - t + r.randint(2, 15)
            werte = [a, b, c, ab, ac, bc, t]
            if len(set(werte)) == 7:
                break
        A, B, C, einl, (na, nb, nc), frage = r.choice(self.GESCHICHTEN)
        self.werte = werte
        self.namen = [f"|{A}|", f"|{B}|", f"|{C}|", f"|{A}∩{B}|", f"|{A}∩{C}|", f"|{B}∩{C}|", f"|{A}∩{B}∩{C}|"]
        self.links = f"|{A} ∪ {B} ∪ {C}| = "
        self.ops = ["", " + ", " + ", " − ", " − ", " − ", " + "]
        self.text = f"{einl}   {frage}"
        self.liste = [f"{na} ({A}): {a}", f"{na} und {nb}: {ab}",
                      f"{nb} ({B}): {b}", f"{na} und {nc}: {ac}",
                      f"{nc} ({C}): {c}", f"{nb} und {nc}: {bc}",
                      "", f"alle drei: {t}"]
        self.eingetragen = []
        super().__init__(app, lid)

    def passt(self, a):
        return True

    def ergebnis(self):
        return sum(self.werte[:3]) - sum(self.werte[3:6]) + self.werte[6]

    def neue_frage(self):
        k = len(self.eingetragen) if hasattr(self, "eingetragen") else 0
        z = self.werte[k]
        andere = [w for w in self.werte if w != z]
        opts = [z] + self.r.sample(andere, 2)
        self.r.shuffle(opts)
        self.a = {"gen": self.lv[2][0], "frage": "", "typ": "zahl", "loesung": z,
                  "erklaerung": f"{self.namen[k]} = {z} steht im Text."}
        self.opts, self.ok = [str(o) for o in opts], opts.index(z)
        self.tor_x = float(W + 120) + (900 if k == 0 else 500)
        self.tempo = (self.tor_x - self.AUTO_X) / (14.0 if k == 0 else 7.0)
        self.losgefahren = False
        self.turbo_weg = 0.0
        self.ziel_spur = min(self.ziel_spur, len(self.opts) - 1)

    def durchfahren(self, spur):
        self.eingetragen.append(self.werte[len(self.eingetragen)])     # Lücke wird in jedem Fall gefüllt
        super().durchfahren(spur)

    def hud_zeichnen(self, s):
        super().hud_zeichnen(s)
        p = pygame.Rect(190, 14, W - 380, 250)
        pygame.draw.rect(s, CREME, p, border_radius=18)
        pygame.draw.rect(s, self.w["farbe"], p, 5, border_radius=18)
        blit_txt(s, f"{self.NAME} · Lücke {min(len(self.eingetragen) + 1, self.TORE)}/{self.TORE}", 18, (p.left + 24, p.top + 10), GRAU, "fett")
        liste = getattr(self, "liste", None)
        if liste:
            blit_txt(s, self.text, 20, (p.left + 24, p.top + 32), NAVY, "fett")
            sp_w = (p.width - 48) // 2
            for k, z in enumerate(liste):
                if z:
                    px = passender_text("• " + z, 20, sp_w - 10, "text")
                    blit_txt(s, "• " + z, px, (p.left + 24 + (k % 2) * sp_w, p.top + 58 + (k // 2) * 23), NAVY, "text")
        else:
            textblock(s, self.text, 21, pygame.Rect(p.left + 24, p.top + 34, p.width - 48, 110), NAVY)
        teile = [(self.links, None)]
        for i, n in enumerate(self.namen):
            teile.append((self.ops[i], None))
            teile.append((n, i))
        x, y = p.left + 24, p.top + (156 if liste else 150)
        px = 22
        for txt_, i in teile:
            if i is not None and i < len(self.eingetragen):
                txt_ = str(self.eingetragen[i])
            bw = font(px, "fett").size(txt_)[0]
            if x + bw > p.right - 24:
                x, y = p.left + 60, y + 40
            if i is not None:
                aktiv = i == len(self.eingetragen)
                farbe = (200, 235, 200) if i < len(self.eingetragen) else (255, 225, 120) if aktiv else (225, 225, 235)
                pygame.draw.rect(s, farbe, (x - 4, y - 4, bw + 8, 34), border_radius=8)
                if aktiv and int(self.t * 3) % 2:
                    pygame.draw.rect(s, GOLD, (x - 4, y - 4, bw + 8, 34), 3, border_radius=8)
            blit_txt(s, txt_, px, (x, y), NAVY, "fett")
            x += bw + 8 * (i is not None)
        if len(self.eingetragen) == self.TORE:
            blit_txt(s, f"= {self.ergebnis()}", 26, (x + 10, y - 2), GRUEN, "titel")
        if self.meldung:
            blit_txt(s, self.meldung[1], 26, (p.right - 24, p.top + 8), self.meldung[2], "titel" if self.meldung[1].isascii() or self.meldung[1].startswith("Richtig!") else "fett", "topright")


class ProduktRennen(SiebRennen):
    """Produktformel wie in der Klausur: Wie viele Varianten gibt es? |A × B × C × D| = |A| · |B| · |C| · |D|."""
    NAME = "PRODUKT-RALLYE"
    TORE = 4
    GESCHICHTEN = [
        (("F", "S", "H", "G"), "Ein Handy gibt es in {0} Farben (F), mit {1} Speichergrößen (S), {2} Hüllen (H) und {3} Garantie-Optionen (G). "
                               "Wie viele verschiedene Handy-Varianten gibt es?"),
        (("B", "K", "S", "G"), "In der Mensa wählst du aus {0} Brotsorten (B), {1} Käsesorten (K), {2} Soßen (S) und {3} Getränken (G). "
                               "Wie viele verschiedene Menüs gibt es?"),
        (("Z", "B", "R", "F"), "Ein Passwort besteht aus einer Ziffer ({0} Möglichkeiten, Z), einem Buchstaben ({1}, B), "
                               "einem Sonderzeichen ({2}, R) und einer Farbe ({3}, F). Wie viele Passwörter gibt es?"),
        (("H", "T", "S", "M"), "Für den Droiden gibt es {0} Hüte (H), {1} T-Shirts (T), {2} Schuhe (S) und {3} Mützenfarben (M). "
                               "Wie viele verschiedene Outfits gibt es?"),
    ]

    def __init__(self, app, lid):
        r = neuer_zufall()
        self.werte = r.sample(range(2, 13), 4)
        namen, text = r.choice(self.GESCHICHTEN)
        self.namen = [f"|{n}|" for n in namen]
        self.links = f"|{' × '.join(namen)}| = "
        self.ops = ["", " · ", " · ", " · "]
        self.text = text.format(*self.werte)
        self.eingetragen = []
        Rennen.__init__(self, app, lid)

    def ergebnis(self):
        return math.prod(self.werte)


_ego_arme = {}


def ego_arm(s, hand, sx, schwung):
    """LEMMAs Arm in der Ego-Sicht (arm_bauen.py): Hand an Position hand, pendelt beim Rennen mit (schwung -1…1)."""
    grad, mass = round(schwung * 7), 1.0 - 0.02 * round(schwung * 3)               # vorne etwas kleiner (weiter weg)
    if (sx, grad, mass) not in _ego_arme:
        if sx not in _ego_arme:
            roh = pygame.image.load(A("fig", "ego_arm.png")).convert_alpha()
            _ego_arme[sx] = roh if sx > 0 else pygame.transform.flip(roh, True, False)
        _ego_arme[sx, grad, mass] = pygame.transform.rotozoom(_ego_arme[sx], -sx * grad, mass)
    roh, im = _ego_arme[sx], _ego_arme[sx, grad, mass]
    w = math.radians(-sx * grad)
    dx, dy = -sx * (roh.get_width() / 2 - 120) * mass, -(roh.get_height() / 2 - 100) * mass      # Hand relativ zur Bildmitte
    hx, hy = dx * math.cos(w) + dy * math.sin(w), -dx * math.sin(w) + dy * math.cos(w)
    s.blit(im, im.get_rect(center=(hand[0] - hx, hand[1] - hy)))


class Tunnel(Rennen):
    """Ego-Perspektive: LEMMA rennt durch einen Tunnel, vorne tauchen Türen mit den Antworten auf.
    ←/→ (oder Wischen / Tür antippen) wählt die Tür, ↑ / Leertaste = Sprint."""
    NAME = "RELATIONEN-TUNNEL"
    STUFE = 2
    T_MINUS, T_PLUS = (pygame.K_LEFT, pygame.K_a), (pygame.K_RIGHT, pygame.K_d)
    T_LOS = (pygame.K_UP, pygame.K_w, pygame.K_SPACE, pygame.K_RETURN)
    W_MINUS, W_PLUS = "links", "rechts"
    GAS_TXT = "↑ / Leertaste"
    HINWEIS = "Tür antippen = Sprint hindurch · Bits sammeln, Bugs ausweichen"
    BREITE, HOEHE = 1.0, 0.62         # halbe Tunnelbreite/-höhe (Welteinheiten)
    TIEFE_PX = 320.0                  # so viele „Rennen-Pixel“ entsprechen einer Welteinheit Tiefe

    def F(self):
        return W * 0.46

    def proj(self, x, y, z):
        f = self.F() / max(z, 0.05)
        return W / 2 + (x - self.kamera_x()) * f, H * 0.56 + y * f

    def kamera_x(self):
        n = len(self.opts)
        return ((self.spur + 0.5) / n * 2 - 1) * self.BREITE * 0.75

    def spur_x(self, i):
        n = len(self.opts)
        return ((i + 0.5) / n * 2 - 1) * self.BREITE

    def tiefe(self, x_px):
        return 1.0 + max(0.0, x_px - self.AUTO_X - 40) / self.TIEFE_PX

    def tuer_rect(self, i, z):
        n = len(self.opts)
        b = self.BREITE * 2 / n
        x0, x1 = self.spur_x(i) - b / 2 + 0.05, self.spur_x(i) + b / 2 - 0.05
        (l, o), (r, u) = self.proj(x0, -0.32, z), self.proj(x1, self.HOEHE, z)
        return pygame.Rect(int(l), int(o), max(1, int(r - l)), max(1, int(u - o)))

    def schild_rects(self):
        z = self.tiefe(self.tor_x)
        return [self.tuer_rect(i, z) for i in range(len(self.opts))] if z < 12 else []

    def spur_aus_tipp(self, p):
        if p[1] < 230 or self.gas_rect().collidepoint(p):
            return None
        n = len(self.opts)
        return max(0, min(n - 1, int(p[0] / W * n)))

    def zeichnen(self, s):
        B, Hh = self.BREITE, self.HOEHE
        farbe = self.w["farbe"]
        s.fill(tuple(min(255, v // 2 + 30) for v in farbe))       # Wände ganz vorne
        pygame.draw.polygon(s, (36, 40, 60), [(0, 0), (W, 0), self.proj(B, -Hh, 0.4), self.proj(-B, -Hh, 0.4)])
        pygame.draw.polygon(s, (66, 70, 88), [(0, H), (W, H), self.proj(B, Hh, 0.4), self.proj(-B, Hh, 0.4)])
        weg = self.weg / 150.0
        ringe = [k - (weg % 1.0) for k in range(1, 26)]
        ringe = [z for z in ringe if z > 0.35]
        # von hinten nach vorne: Boden (Kacheln), Decke, Wände mit Paneelen
        n = len(self.opts)
        neon = tuple(min(255, v + 80) for v in farbe)
        symbole = "∀∃∈⊆∪∩→↔¬∧∨≡∅ℕ"
        if getattr(self, "_kegel", None) is None:
            self._kegel = pygame.Surface((W, H), pygame.SRCALPHA)
        kegel = self._kegel
        kegel.fill((0, 0, 0, 0))
        for k in range(len(ringe) - 1, 0, -1):
            z1, z0 = ringe[k], ringe[k - 1]
            nebel = max(0.0, min(1.0, 1 - z0 / 22))
            nr = int(k + weg)
            def c(rgb, h=1.0):
                return tuple(max(0, min(255, int(v * nebel * h + 14 * (1 - nebel)))) for v in rgb)
            wand = tuple(min(255, v // 2 + 40) for v in farbe)
            for i in range(n):                                              # Bodenkacheln je Spur
                xa, xb = -B + 2 * B * i / n, -B + 2 * B * (i + 1) / n
                hell = 1.0 if (nr + i) % 2 else 0.8
                pygame.draw.polygon(s, c((78, 82, 104), hell), [self.proj(xa, Hh, z1), self.proj(xb, Hh, z1),
                                                                self.proj(xb, Hh, z0), self.proj(xa, Hh, z0)])
            pygame.draw.polygon(s, c((40, 44, 66)), [self.proj(-B, -Hh, z1), self.proj(B, -Hh, z1),
                                                     self.proj(B, -Hh, z0), self.proj(-B, -Hh, z0)])
            for xw in (-B, B):
                hell = 1.0 if nr % 2 else 0.88
                pygame.draw.polygon(s, c(wand, hell), [self.proj(xw, -Hh, z1), self.proj(xw, Hh, z1),
                                                       self.proj(xw, Hh, z0), self.proj(xw, -Hh, z0)])
                pygame.draw.line(s, c((20, 24, 40)), self.proj(xw, -Hh, z0), self.proj(xw, Hh, z0), max(1, int(4 / z0)))
                pygame.draw.line(s, c(neon), self.proj(xw, 0.05, z1), self.proj(xw, 0.05, z0), max(1, int(7 / z0)))
                pygame.draw.line(s, c((28, 30, 44)), self.proj(xw, -0.55, z1), self.proj(xw, -0.55, z0), max(1, int(9 / z0)))
                if nr % 2 == 0:                                             # Kabelkanal mit Statuslämpchen
                    lx, ly = self.proj(xw, -0.55, z0)
                    pygame.draw.circle(s, c((90, 255, 160) if nr % 4 else (255, 120, 90)), (int(lx), int(ly)), max(1, int(5 / z0)))
                if nr % 4 == 0 and z0 > 0.9:                                # Mathe-Symbol an der Wand
                    zm = (z0 + z1) / 2
                    sx, sy = self.proj(xw, -0.3, zm)
                    px = max(8, min(90, int(self.F() * 0.22 / zm)))
                    blit_txt(s, symbole[nr // 4 % len(symbole)], px, (sx + (-1 if xw < 0 else 1) * 0, sy),
                             c((255, 230, 150)), "titel", "center")
            if nr % 3 == 0:                                                 # Deckenlampe mit Lichtschein
                l0, l1 = self.proj(-0.25, -Hh + 0.01, z1), self.proj(0.25, -Hh + 0.01, z1)
                pygame.draw.line(s, c((255, 250, 220)), l0, l1, max(2, int(10 / z1)))
                if z1 < 9:                                                  # Lichtkegel auf den Boden
                    b0, b1 = self.proj(-0.6, Hh, z1), self.proj(0.6, Hh, z1)
                    pygame.draw.polygon(kegel, (255, 245, 200, int(28 * nebel)), [l0, l1, b1, b0])
            for i in range(1, n):                                           # Spurlinien
                xg = -B + 2 * B * i / n
                if nr % 2 == 0:
                    pygame.draw.line(s, c((240, 220, 120)), self.proj(xg, Hh, z1), self.proj(xg, Hh, z0), max(1, int(5 / z1)))
        s.blit(kegel, (0, 0))
        # Dinge (Bits / Bugs) im Tunnel
        for x, sp_, art in sorted(self.dinge, key=lambda d: -d[0]):
            z = self.tiefe(x)
            if z > 14:
                continue
            px_, py_ = self.proj(self.spur_x(sp_), Hh - 0.15, z)
            g = max(4, min(46, int(self.F() * 0.12 / z)))
            if art == "bit":
                pygame.draw.circle(s, (180, 120, 10), (int(px_), int(py_)), g)
                pygame.draw.circle(s, GOLD, (int(px_), int(py_)), int(g * 0.8))
            else:
                b = anim("bug").bild(self.t, max(8, g * 3), 8)
                s.blit(b, b.get_rect(midbottom=(int(px_), int(py_ + g))))
        # Türen
        z = self.tiefe(self.tor_x)
        if z < 16 and not (self.meldung and self.meldung[2] == GRUEN and self.tor_x > W):
            nebel = max(0.25, min(1.0, 1 - z / 18))
            wand_o, wand_u = self.proj(-B, -Hh, z), self.proj(B, Hh, z)
            pygame.draw.rect(s, tuple(int(v * nebel) for v in (60, 64, 86)),
                             (wand_o[0], wand_o[1], wand_u[0] - wand_o[0], wand_u[1] - wand_o[1]))
            for i, (opt, r) in enumerate(zip(self.opts, self.schild_rects())):
                richtig_zeigen = self.meldung and self.tor_nr and i == self.ok
                grund = (36, 140, 80) if richtig_zeigen else (28, 92, 170)
                rahmen = r.inflate(max(4, r.width // 8), max(4, r.width // 10))
                rahmen.bottom = r.bottom
                pygame.draw.rect(s, tuple(int(v * nebel) for v in (30, 32, 44)), rahmen, border_radius=max(2, r.width // 12))
                for k in range(6):                                          # Türblatt mit Verlauf
                    hh = r.height / 6
                    hell = 1.25 - k * 0.07
                    pygame.draw.rect(s, tuple(min(255, int(v * nebel * hell)) for v in grund),
                                     (r.left, int(r.top + k * hh), r.width, int(hh) + 1))
                for fx in (0.12, 0.55):                                     # Kassetten
                    pygame.draw.rect(s, tuple(int(v * nebel * 0.75) for v in grund),
                                     (int(r.left + r.width * 0.12), int(r.top + r.height * fx), int(r.width * 0.76),
                                      int(r.height * 0.33)), max(1, r.width // 45), border_radius=max(1, r.width // 30))
                lampe = (90, 255, 140) if richtig_zeigen else (255, 210, 90)
                pygame.draw.circle(s, tuple(int(v * nebel) for v in lampe), (r.centerx, rahmen.top - max(3, r.width // 14)),
                                   max(2, r.width // 14))
                if i == self.ziel_spur and self.meldung is None:
                    pygame.draw.rect(s, GOLD, r.inflate(8, 8), max(2, r.width // 35), border_radius=max(2, r.width // 12))
                gross = max(5, min(60, int(r.height * 0.22)))
                breite_ = max(10, r.width - 12)
                px = passender_text(opt, gross, breite_, "fett", 4)          # ferne Türen sind klein
                zeilen = [opt]
                if px < gross * 0.7 and " " in opt:              # lange Formel: lieber umbrechen als winzig
                    px = int(gross * 0.7)
                    zeilen = umbrechen(opt, px, breite_, "fett")[:4]
                    while len(zeilen) > 1 and px > 10 and (len(zeilen) * px * 1.15 > r.height * 0.6
                                                          or max(font(px, "fett").size(z)[0] for z in zeilen) > breite_):
                        px -= 1
                        zeilen = umbrechen(opt, px, breite_, "fett")[:4]
                hz = px * 1.15
                for k, z in enumerate(zeilen):
                    blit_txt(s, z, px, (r.centerx, r.top + r.height * 0.42 + (k - (len(zeilen) - 1) / 2) * hz),
                             tuple(int(255 * nebel) for _ in range(3)), "fett", "center")
                pygame.draw.circle(s, GOLD, (int(r.right - r.width * 0.15), int(r.top + r.height * 0.6)),
                                   max(2, r.width // 30))                     # Türknauf
        # Ego-Sicht: LEMMAs Hände wippen unten im Bild
        wipp = math.sin(self.t * (16 if self.gas else 10)) * 14
        if self.schleudern > 0:
            wipp += math.sin(self.schleudern * 30) * 30
        tempo = 16 if self.gas else 10
        for sx, ph in ((-1, 0), (1, math.pi)):                               # LEMMAs Arme schwingen beim Rennen
            schwung = math.sin(self.t * tempo + ph)
            hx = W / 2 + sx * (W * 0.25 + schwung * 30)
            hy = H - 175 - schwung * 50 + wipp * 0.3
            ego_arm(s, (hx, hy), sx, schwung)
        if self.gas and self.meldung is None:                                # Sprint: Tempo-Linien zum Rand
            for k in range(16):
                w_ = k / 16 * 2 * math.pi + self.t
                r0 = 120 + (self.t * 900 + k * 70) % 420
                c0 = (W / 2 + math.cos(w_) * r0, H * 0.56 + math.sin(w_) * r0 * 0.6)
                c1 = (W / 2 + math.cos(w_) * (r0 + 90), H * 0.56 + math.sin(w_) * (r0 + 90) * 0.6)
                pygame.draw.line(s, (210, 220, 240), c0, c1, 2)
        for f in self.funken:
            pygame.draw.circle(s, f[5], (int(W / 2 + (f[0] - self.AUTO_X) * 1.5), int(f[1] + 120)), 5)
        if self.ende and self.ende[0]:
            for k in range(60):
                xx = (k * 173 + int(self.t * 80)) % W
                yy = (k * 89 + int(self.t * (160 + k % 5 * 30))) % H
                pygame.draw.rect(s, [GOLD, ROT, GRUEN, (47, 111, 220), WEISS][k % 5], (xx, yy, 8, 12))
        self.hud_zeichnen(s)


# ---------------------------------------------------------------- Beam-Minispiele (Teleporter im Level)
class Dosenwerfen(Szene):
    """Geschicklichkeit: Zielkreuz pendelt waagerecht, Tipp hält es an; dann pendelt es senkrecht, Tipp = Wurf.
    3 Bälle, 6 Dosen (Pyramide 3-2-1). Getroffene Dosen fliegen, Dosen darüber fallen mit."""
    TITEL = "DOSENWERFEN"
    WUERFE = 3

    def __init__(self, app, fertig):
        super().__init__(app)
        self.fertig = fertig
        self.r = neuer_zufall()
        self.boden = H - 170
        dw, dh = 70, 92
        self.dosen = []                                  # [x, y, vx, vy, dreh, w, umgefallen, reihe, spalte]
        for reihe, anz in enumerate((3, 2, 1)):
            for k in range(anz):
                x = W / 2 + (k - (anz - 1) / 2) * (dw + 6)
                y = self.boden - dh * (reihe + 1)
                self.dosen.append([x, y, 0.0, 0.0, 0.0, 0.0, False, reihe, k])
        self.dw, self.dh = dw, dh
        self.wurf = 0
        self.phase = "x"                                 # x → y → flug → (nächster Wurf) … → ende
        self.zx, self.zy = W / 2, self.boden - 150
        self.phase_t = 0.0
        self.ball = None
        self.bits = 0
        self.ende_t = None
        self.tempo = 1.0

    def gefallen(self):
        return sum(d[6] for d in self.dosen)

    def tipp(self):
        e = self.app.ein
        return bool(e.tipps) or any(ev.key in (pygame.K_SPACE, pygame.K_RETURN, pygame.K_UP) for ev in e.tasten)

    def update(self, dt):
        super().update(dt)
        self.phase_t += dt
        sp = 2.2 + 0.5 * self.wurf                       # jeder Wurf pendelt etwas schneller
        if self.phase == "x":
            self.zx = W / 2 + math.sin(self.phase_t * sp) * 330
            if self.tipp() and self.phase_t > 0.2:
                self.phase, self.phase_t = "y", 0.0
                self.app.klang.spiel("klick")
        elif self.phase == "y":
            self.zy = self.boden - 150 + math.sin(self.phase_t * sp * 1.1) * 160
            if self.tipp() and self.phase_t > 0.2:
                self.phase, self.phase_t = "flug", 0.0
                self.ball = (W / 2, H + 40, self.zx, self.zy)
                self.app.klang.spiel("sprung")
        elif self.phase == "flug":
            if self.phase_t >= 0.45:
                self.treffer(self.zx, self.zy)
                self.wurf += 1
                self.ball = None
                if self.wurf >= self.WUERFE or self.gefallen() == len(self.dosen):
                    self.phase, self.ende_t = "ende", self.t + 2.2
                else:
                    self.phase, self.phase_t = "x", 0.0
        elif self.phase == "ende":
            if self.t > self.ende_t or (self.tipp() and self.t > self.ende_t - 1.4):
                self.app.schliessen_overlay()
                self.fertig(self.bits)
                return
        for d in self.dosen:                             # fliegende Dosen
            if d[6]:
                d[0] += d[2] * dt; d[1] += d[3] * dt; d[3] += 1800 * dt; d[4] += d[5] * dt

    def treffer(self, x, y):
        getroffen = [d for d in self.dosen if not d[6] and abs(d[0] - x) < self.dw * 0.6 and d[1] - 10 < y < d[1] + self.dh + 10]
        if not getroffen:
            self.app.klang.spiel("plopp")
            return
        self.app.klang.spiel("dose")
        neu = set()
        for d in getroffen:
            neu.add(id(d))
        # alles, was auf einer getroffenen Dose steht, fällt mit
        geaendert = True
        while geaendert:
            geaendert = False
            for d in self.dosen:
                if d[6] or id(d) in neu:
                    continue
                if any(id(u) in neu and u[7] == d[7] - 1 and abs(u[0] - d[0]) < self.dw for u in self.dosen):
                    neu.add(id(d)); geaendert = True
        for d in self.dosen:
            if id(d) in neu:
                d[6] = True
                d[2] = (d[0] - x) * 6 + self.r.uniform(-120, 120) + 260
                d[3] = -self.r.uniform(500, 800)
                d[5] = self.r.uniform(-600, 600)
                self.bits += 5
        if self.gefallen() == len(self.dosen):
            self.bits += 20                              # alle abgeräumt

    def zeichnen(self, s):
        s.fill((30, 20, 50))
        for k in range(14):                              # Jahrmarkt-Streifen
            pygame.draw.rect(s, (200, 50, 70) if k % 2 else (245, 230, 210), (k * W / 14, 0, W / 14 + 1, 120))
        for k in range(15):
            pygame.draw.circle(s, (200, 50, 70) if k % 2 else (245, 230, 210), (int(k * W / 14), 120), int(W / 28))
        for k in range(20):                              # Lichterkette
            an = (k + int(self.t * 4)) % 3 == 0
            pygame.draw.circle(s, GOLD if an else (120, 90, 40), (int(20 + k * (W - 40) / 19), 160), 7)
        pygame.draw.rect(s, (120, 80, 45), (W / 2 - 280, self.boden, 560, 40))       # Theke
        pygame.draw.rect(s, (90, 58, 32), (W / 2 - 280, self.boden + 40, 560, H - self.boden))
        for d in self.dosen:
            dose = pygame.Surface((self.dw, self.dh), pygame.SRCALPHA)
            farbe = [(220, 60, 60), (47, 111, 220), (47, 168, 79)][d[7]]
            pygame.draw.rect(dose, farbe, (0, 6, self.dw, self.dh - 12), border_radius=8)
            pygame.draw.rect(dose, (210, 210, 220), (0, 0, self.dw, 12), border_radius=6)
            pygame.draw.rect(dose, (210, 210, 220), (0, self.dh - 12, self.dw, 12), border_radius=6)
            pygame.draw.rect(dose, WEISS, (8, 22, 12, self.dh - 44), border_radius=5)
            blit_txt(dose, "∅∀∃"[d[7]], 34, (self.dw / 2 + 6, self.dh / 2), WEISS, "titel", "center")
            if d[4]:
                dose = pygame.transform.rotate(dose, d[4])
            s.blit(dose, dose.get_rect(center=(d[0], d[1] + self.dh / 2)))
        if self.ball:                                    # Ball fliegt im Bogen und wird kleiner
            u = min(1.0, self.phase_t / 0.45)
            x0, y0, x1, y1 = self.ball
            x = x0 + (x1 - x0) * u
            y = y0 + (y1 - y0) * u - math.sin(u * math.pi) * 160
            rr = int(40 - 22 * u)
            pygame.draw.circle(s, (250, 250, 250), (int(x), int(y)), rr)
            pygame.draw.circle(s, ROT, (int(x), int(y)), rr, 4)
        if self.phase in ("x", "y"):                     # Zielkreuz
            farbe = GOLD if self.phase == "x" else (80, 230, 255)
            pygame.draw.circle(s, farbe, (int(self.zx), int(self.zy)), 26, 4)
            pygame.draw.line(s, farbe, (self.zx - 40, self.zy), (self.zx + 40, self.zy), 3)
            pygame.draw.line(s, farbe, (self.zx, self.zy - 40), (self.zx, self.zy + 40), 3)
            if self.phase == "y":
                pygame.draw.line(s, (80, 230, 255), (self.zx, self.boden - 320), (self.zx, self.boden + 10), 1)
        blit_txt(s, "BEAM-BONUS: DOSENWERFEN", 34, (W / 2, 200), GOLD, "titel", "midtop")
        hinweis = {"x": "Tippen (oder Leertaste), wenn das Kreuz über den Dosen ist …",
                   "y": "… und nochmal tippen für die Höhe!", "flug": "", "ende": ""}[self.phase]
        blit_txt(s, hinweis, 26, (W / 2, 250), WEISS, "fett", "midtop")
        for k in range(self.WUERFE):
            pygame.draw.circle(s, (250, 250, 250) if k >= self.wurf else (90, 90, 100), (40 + k * 46, H - 40), 18)
        blit_txt(s, f"+{self.bits} Bits", 34, (W - 30, H - 60), GOLD, "titel", "topright")
        if self.phase == "ende":
            t_ = "ALLE ABGERÄUMT!" if self.gefallen() == len(self.dosen) else f"{self.gefallen()} von {len(self.dosen)} Dosen"
            blit_txt(s, t_, 64, (W / 2, H / 2 - 40), GOLD, "titel", "center")


class Shooter(Szene):
    """Perspektive von unten: Zahlen fallen herab; schieße genau die Elemente der gesuchten Menge ab.
    Steuerung: ←/→ bzw. Finger/Maus ziehen, Leertaste/Tippen = Schuss. 5 Wellen."""
    WELLEN = 5
    OPS = {"∪": lambda a, b: a | b, "∩": lambda a, b: a & b, "\\": lambda a, b: a - b}

    def __init__(self, app, lid):
        super().__init__(app)
        self.lid = lid
        self.w, self.lv = level_info(lid)
        self.musik = self.w["musik"]
        self.boss = False
        self.r = neuer_zufall()
        self.herzen = self.max_herzen = app.sp.d["herzen"]
        self.fehler = 0
        self.bits = 0
        self.welle = 0
        self.x = W / 2
        self.schuesse = []                               # [x, y]
        self.zahlen = []                                 # [x, y, wert, v, getroffen_t, ok]
        self.funken = []
        self.meldung = None
        self.ende = None
        self.cooldown = 0.0
        self.sterne = [(self.r.uniform(0, W), self.r.uniform(0, H), self.r.uniform(20, 120)) for _ in range(90)]
        self.knoepfe = [Knopf((20, 20, 150, 56), "◀ Karte", lambda: app.wechsel(Karte(app)), GRAU, 22,
                              taste=(pygame.K_ESCAPE,))]
        self.neue_welle()

    def neue_welle(self):
        r = self.r
        while True:
            A, B = set(r.sample(range(1, 13), r.randint(3, 5))), set(r.sample(range(1, 13), r.randint(3, 5)))
            op = r.choice(list(self.OPS))
            T = self.OPS[op](A, B)
            if 1 <= len(T) <= 6:
                break
        self.A, self.B, self.op, self.T = A, B, op, T
        andere = [z for z in (A | B | set(r.sample(range(1, 13), 4))) if z not in T]
        werte = list(T) + r.sample(andere, min(len(andere), max(3, 8 - len(T))))
        r.shuffle(werte)
        tempo = 55 + 12 * self.welle
        self.zahlen = [[r.uniform(120, W - 120), -60 - i * 95, z, tempo * r.uniform(0.9, 1.15), None, z in T]
                       for i, z in enumerate(werte)]
        self.verpasst = []

    def update(self, dt):
        super().update(dt)
        e = self.app.ein
        knoepfe_pruefen(self.knoepfe, e, self.app.klang)
        if self.ende is not None:
            if self.t > self.ende[1]:
                self.app.wechsel(Ergebnis(self.app, self, self.ende[0]))
            return
        k = pygame.key.get_pressed()
        self.x += ((k[pygame.K_RIGHT] or k[pygame.K_d]) - (k[pygame.K_LEFT] or k[pygame.K_a])) * 620 * dt
        for p in e.zeiger.values():                      # Finger/Maus in der unteren Hälfte: Raumschiff folgt
            if p[1] > H / 2 and not self.schnell_rect().collidepoint(p):
                self.x += (p[0] - self.x) * min(1.0, dt * 12)
        self.x = max(60, min(W - 60, self.x))
        self.cooldown -= dt
        schuss = any(ev.key in (pygame.K_SPACE, pygame.K_UP, pygame.K_w, pygame.K_RETURN) for ev in e.tasten) or \
            any(240 < p[1] < H / 2 and not self.schnell_rect().collidepoint(p) for p in e.tipps)   # obere Hälfte = Schuss
        if schuss and self.cooldown <= 0 and self.meldung is None:
            self.schuesse.append([self.x, H - 150])
            self.cooldown = 0.18
            self.app.klang.spiel("laser")
        for s_ in self.schuesse:
            s_[1] -= 1100 * dt
        self.schuesse = [s_ for s_ in self.schuesse if s_[1] > -20]
        for f in self.funken:
            f[0] += f[2] * dt; f[1] += f[3] * dt; f[4] -= dt
        self.funken = [f for f in self.funken if f[4] > 0]
        if self.meldung:
            if self.t > self.meldung[0]:
                self.meldung = None
                self.welle += 1
                if self.welle >= self.WELLEN:
                    self.ende = (True, self.t + 1.5)
                else:
                    self.neue_welle()
            return
        for z in self.zahlen:
            if z[4] is not None:
                continue
            z[1] += z[3] * dt * (3.0 if self.schnell() else 1.0)
            for s_ in self.schuesse:
                if abs(s_[0] - z[0]) < 42 and abs(s_[1] - z[1]) < 42:
                    z[4] = self.t
                    s_[1] = -999
                    self.explosion(z[0], z[1], GRUEN if z[5] else ROT)
                    self.app.klang.spiel("explosion")
                    if z[5]:
                        self.bits += 5
                        self.app.klang.spiel("richtig")
                    else:
                        self.fehler += 1
                        self.herzen -= 1
                        self.app.klang.spiel("aua")
                        if self.herzen <= 0:
                            self.ende = (False, self.t + 1.5)
                    break
            if z[4] is None and z[1] > H - 120:          # unten angekommen
                z[4] = self.t
                if z[5]:
                    self.fehler += 1
                    self.verpasst.append(z[2])
                    self.app.klang.spiel("falsch")
                else:
                    self.bits += 1                       # richtig durchgelassen
        if all(z[4] is not None for z in self.zahlen) and self.ende is None:
            erg = "{" + ", ".join(map(str, sorted(self.T))) + "}"
            txt_ = f"A {self.op} B = {erg}" + (f"   – verpasst: {', '.join(map(str, self.verpasst))}" if self.verpasst else "  ✓")
            self.meldung = (self.t + 2.6, txt_)

    def schnell_rect(self):
        return pygame.Rect(W - 150, H - 230, 130, 100)

    def schnell(self):
        """Vorspulen: ⏩-Knopf halten oder F (beim Fangen auch Leertaste/↑)."""
        k = pygame.key.get_pressed()
        tasten = k[pygame.K_f] or (isinstance(self, Fangen) and (k[pygame.K_SPACE] or k[pygame.K_UP]))
        return tasten or any(self.schnell_rect().collidepoint(p) for p in self.app.ein.zeiger.values())

    def schnell_zeichnen(self, s):
        r_ = self.schnell_rect()
        an = self.schnell()
        pygame.draw.rect(s, (70, 60, 20) if an else (40, 40, 48), r_, border_radius=16)
        pygame.draw.rect(s, GOLD, r_, 4 if an else 2, border_radius=16)
        for k in range(2):
            x = r_.centerx - 22 + k * 22
            pygame.draw.polygon(s, GOLD, [(x, r_.centery - 22), (x + 22, r_.centery - 6), (x, r_.centery + 10)])
        blit_txt(s, "halten / F", 16, (r_.centerx, r_.bottom - 16), WEISS, "fett", "center")

    def explosion(self, x, y, farbe):
        for _ in range(26):
            w_ = self.r.uniform(0, 2 * math.pi)
            v = self.r.uniform(120, 420)
            self.funken.append([x, y, math.cos(w_) * v, math.sin(w_) * v, 0.6, farbe])

    def zeichnen(self, s):
        s.fill((8, 10, 28))
        for x, y, v in self.sterne:                      # Sterne ziehen vorbei
            yy = (y + self.t * v) % H
            c = int(80 + v)
            pygame.draw.circle(s, (c, c, min(255, c + 40)), (int(x), int(yy)), 2 if v > 80 else 1)
        for x, y, wert, v, tt, ok in self.zahlen:
            if tt is not None:
                continue
            pygame.draw.circle(s, (70, 60, 110), (int(x), int(y)), 40)
            pygame.draw.circle(s, (150, 130, 220), (int(x), int(y)), 40, 4)
            for j in range(5):                           # Krater
                pygame.draw.circle(s, (55, 48, 90), (int(x + math.cos(j * 1.3) * 22), int(y + math.sin(j * 2.1) * 20)), 6)
            blit_txt(s, str(wert), 38, (x, y), WEISS, "titel", "center")
        for x, y in self.schuesse:
            pygame.draw.line(s, (120, 240, 255), (x, y), (x, y + 26), 6)
            pygame.draw.line(s, WEISS, (x, y), (x, y + 14), 2)
        for f in self.funken:
            pygame.draw.circle(s, f[5], (int(f[0]), int(f[1])), 4)
        im = anim("fliegen").bild(self.t, 120, 8)        # LEMMA mit Raketenrucksack
        s.blit(im, im.get_rect(midbottom=(self.x, H - 30)))
        pygame.draw.line(s, (255, 80, 80), (0, H - 118), (W, H - 118), 2)
        # Aufgabe
        p = pygame.Rect(190, 14, W - 380, 150)
        pygame.draw.rect(s, CREME, p, border_radius=18)
        pygame.draw.rect(s, self.w["farbe"], p, 5, border_radius=18)
        blit_txt(s, f"MENGEN-SHOOTER · Welle {min(self.welle + 1, self.WELLEN)}/{self.WELLEN}", 20, (p.left + 24, p.top + 12),
                 GRAU, "fett")
        blit_txt(s, f"A = {menge(self.A)}     B = {menge(self.B)}", 28, (p.centerx, p.top + 44), NAVY, "fett", "midtop")
        if self.meldung:
            blit_txt(s, self.meldung[1], passender_text(self.meldung[1], 30, p.width - 48, "titel"), (p.centerx, p.top + 92),
                     GRUEN if "✓" in self.meldung[1] else ROT, "titel", "midtop")
        else:
            auftrag = f"Schieß alle Elemente von  A {self.op} B  ab – die anderen durchlassen!"
            blit_txt(s, auftrag, passender_text(auftrag, 26, p.width - 48, "fett"), (p.centerx, p.top + 92),
                     (47, 111, 220), "fett", "midtop")
        self.schnell_zeichnen(s)
        for i in range(self.max_herzen):
            herz(s, (W - 160 + (i % 5) * 32, 40 + (i // 5) * 34), i < self.herzen)
        bits_pille(s, self.bits)
        blit_txt(s, "Unten ziehen / ← → = bewegen · oben tippen / Leertaste = Schuss", 18, (20, H - 24), (150, 160, 200), "fett", "midleft")
        if self.app.ein.touch:                           # Handy: die beiden Zonen dezent markieren
            pygame.draw.line(s, (70, 80, 130), (0, H // 2), (W, H // 2), 1)
            blit_txt(s, "↑ hier tippen = Schuss", 16, (W - 20, H // 2 - 8), (120, 130, 180), "fett", "bottomright")
            blit_txt(s, "↓ hier ziehen = bewegen", 16, (W - 20, H // 2 + 8), (120, 130, 180), "fett", "topright")
        if self.ende:
            blit_txt(s, "GESCHAFFT!" if self.ende[0] else "Abgeschossen …", 80, (W // 2, H // 2), GOLD if self.ende[0] else ROT,
                     "titel", "center")
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


class GraphLauf(Szene):
    """Draufsicht auf einen Graphen: LEMMA läuft Kante für Kante – jede Kante genau einmal (Eulerweg).
    Erst Startknoten antippen, dann jeweils einen Nachbarn. Steckt man fest, kostet das ein Herz (Neustart der Runde)."""
    RUNDEN = 4

    def __init__(self, app, lid):
        super().__init__(app)
        self.lid = lid
        self.w, self.lv = level_info(lid)
        self.musik = self.w["musik"]
        self.boss = False
        self.r = neuer_zufall()
        self.herzen = self.max_herzen = app.sp.d["herzen"]
        self.fehler = 0
        self.bits = 0
        self.runde = 0
        self.ende = None
        self.meldung = None
        self.funken = []
        self.knoepfe = [Knopf((20, 20, 150, 56), "◀ Karte", lambda: app.wechsel(Karte(app)), GRAU, 22,
                              taste=(pygame.K_ESCAPE,))]
        self.neuer_graph()

    def neuer_graph(self):
        r = self.r
        n = r.randint(5, 6 + min(2, self.runde))
        while True:                                      # Zufallsspaziergang ohne doppelte Kanten = Eulerweg
            v = r.randrange(n)
            E = set()
            for _ in range(60):
                frei = [u for u in range(n) if u != v and frozenset((u, v)) not in E]
                if not frei or len(E) >= n + 2 + self.runde:
                    break
                u = r.choice(frei)
                E.add(frozenset((u, v)))
                v = u
            beteiligt = set().union(*E) if E else set()
            if len(beteiligt) == n and len(E) >= n:
                break
        self.n, self.E = n, [tuple(sorted(e)) for e in E]
        mx, my, rx, ry = W / 2, 400, min(W * 0.36, 430), 190
        w0 = r.uniform(0, 2 * math.pi)
        self.pos = [(mx + math.cos(w0 + 2 * math.pi * i / n) * rx * r.uniform(0.85, 1.0),
                     my + math.sin(w0 + 2 * math.pi * i / n) * ry * r.uniform(0.85, 1.0)) for i in range(n)]
        self.neu_starten()

    def neu_starten(self):
        self.benutzt = set()
        self.pfad = []                                   # besuchte Knoten in Reihenfolge
        self.lauf = None                                 # (von, nach, start_t)

    def grad(self, v):
        return sum(v in e for e in self.E)

    def nachbarn_frei(self, v):
        return [u for e in self.E if v in e and e not in self.benutzt for u in e if u != v]

    def update(self, dt):
        super().update(dt)
        e = self.app.ein
        knoepfe_pruefen(self.knoepfe, e, self.app.klang)
        for f in self.funken:
            f[0] += f[2] * dt; f[1] += f[3] * dt; f[3] += 400 * dt; f[4] -= dt
        self.funken = [f for f in self.funken if f[4] > 0]
        if self.ende is not None:
            if self.t > self.ende[1]:
                self.app.wechsel(Ergebnis(self.app, self, self.ende[0]))
            return
        if self.meldung:
            if self.t > self.meldung[0]:
                aktion = self.meldung[2]
                self.meldung = None
                aktion()
            return
        if self.lauf:
            if self.t - self.lauf[2] >= 0.35:
                self.lauf = None
                self.pruefen()
            return
        ziel = None
        for p in e.tipps:
            for i, q in enumerate(self.pos):
                if math.hypot(p[0] - q[0], p[1] - q[1]) < 46:
                    ziel = i
        for ev in e.tasten:
            if pygame.K_1 <= ev.key <= pygame.K_9 and ev.key - pygame.K_1 < self.n:
                ziel = ev.key - pygame.K_1
        if ziel is None:
            return
        if not self.pfad:
            self.pfad = [ziel]
            self.app.klang.spiel("klick")
            return
        v = self.pfad[-1]
        kante = tuple(sorted((v, ziel)))
        if kante in self.E and kante not in self.benutzt:
            self.benutzt.add(kante)
            self.pfad.append(ziel)
            self.lauf = (v, ziel, self.t)
            self.app.klang.spiel("sprung")
        else:
            self.app.klang.spiel("plopp")

    def pruefen(self):
        if len(self.benutzt) == len(self.E):
            self.bits += 15 + 3 * len(self.E)
            self.app.klang.spiel("tor")
            for _ in range(60):
                w_ = self.r.uniform(0, 2 * math.pi)
                x, y = self.pos[self.pfad[-1]]
                self.funken.append([x, y, math.cos(w_) * 300, math.sin(w_) * 300 - 200, 1.0, self.r.choice([GOLD, GRUEN, WEISS])])
            self.runde += 1
            if self.runde >= self.RUNDEN:
                self.ende = (True, self.t + 1.8)
            else:
                self.meldung = (self.t + 1.6, "Eulerweg geschafft! Jede Kante genau einmal.", self.neuer_graph, GRUEN)
        elif not self.nachbarn_frei(self.pfad[-1]):
            self.fehler += 1
            self.herzen -= 1
            self.app.klang.spiel("aua")
            ungerade = [i + 1 for i in range(self.n) if self.grad(i) % 2]
            tipp = (f"Ungeraden Grad haben {', '.join(map(str, ungerade))} – starte an einem davon!" if ungerade
                    else "Alle Grade gerade: Du kannst überall starten und musst dorthin zurück.")
            if self.herzen <= 0:
                self.ende = (False, self.t + 2.0)
            else:
                self.meldung = (self.t + 2.8, "Sackgasse! " + tipp, self.neu_starten, ROT)

    def zeichnen(self, s):
        himmel(s, self.w["farbe"], self.t * 20)
        brett = pygame.Rect(60, 175, W - 120, H - 195)
        pygame.draw.rect(s, (34, 70, 48), brett, border_radius=26)            # Spielbrett wie eine Wiese
        pygame.draw.rect(s, (24, 52, 34), brett, 8, border_radius=26)
        for k in range(0, brett.width, 60):
            pygame.draw.line(s, (40, 80, 55), (brett.left + k, brett.top + 8), (brett.left + k, brett.bottom - 8), 1)
        for a, b in self.E:                                                    # Wege
            p, q = self.pos[a], self.pos[b]
            weg = (a, b) in self.benutzt
            pygame.draw.line(s, (20, 30, 25), p, q, 20)
            pygame.draw.line(s, (240, 200, 90) if weg else (200, 190, 170), p, q, 12)
            if not weg:
                for j in range(1, 6):                                          # Pflastersteine
                    m = (p[0] + (q[0] - p[0]) * j / 6, p[1] + (q[1] - p[1]) * j / 6)
                    pygame.draw.circle(s, (170, 160, 140), (int(m[0]), int(m[1])), 3)
        for i, (x, y) in enumerate(self.pos):
            rest = len(self.nachbarn_frei(i))
            farbe = (47, 111, 220) if rest else (110, 110, 125)
            if self.pfad and self.pfad[-1] == i:
                farbe = GOLD
            pygame.draw.circle(s, (15, 20, 30), (int(x) + 3, int(y) + 5), 34)
            pygame.draw.circle(s, farbe, (int(x), int(y)), 34)
            pygame.draw.circle(s, WEISS, (int(x), int(y)), 34, 4)
            blit_txt(s, str(i + 1), 30, (x, y), WEISS, "titel", "center")
            blit_txt(s, f"Grad {self.grad(i)}", 16, (x, y + 48), (220, 235, 220), "fett", "center")
        # LEMMA
        if self.pfad:
            if self.lauf:
                u = min(1.0, (self.t - self.lauf[2]) / 0.35)
                p, q = self.pos[self.lauf[0]], self.pos[self.lauf[1]]
                x, y = p[0] + (q[0] - p[0]) * u, p[1] + (q[1] - p[1]) * u
                links = q[0] < p[0]
                im = anim("laufen").bild(self.t, 90, 14, links)
            else:
                x, y = self.pos[self.pfad[-1]]
                im = anim("winken").bild(self.t, 90, 8)
            s.blit(im, im.get_rect(midbottom=(x, y - 20)))
        for f in self.funken:
            pygame.draw.circle(s, f[5], (int(f[0]), int(f[1])), 4)
        p = pygame.Rect(190, 14, W - 380, 140)
        pygame.draw.rect(s, CREME, p, border_radius=18)
        pygame.draw.rect(s, self.w["farbe"], p, 5, border_radius=18)
        blit_txt(s, f"GRAPH-LAUF · Runde {min(self.runde + 1, self.RUNDEN)}/{self.RUNDEN} · Kanten {len(self.benutzt)}/{len(self.E)}",
                 20, (p.left + 24, p.top + 12), GRAU, "fett")
        if self.meldung:
            textblock(s, self.meldung[1], 28, pygame.Rect(p.left + 30, p.top + 46, p.width - 60, 90), self.meldung[3], True)
        elif not self.pfad:
            textblock(s, "Lauf jede Kante genau einmal ab (Eulerweg)! Tippe zuerst den Startknoten an.", 28,
                      pygame.Rect(p.left + 30, p.top + 46, p.width - 60, 90), NAVY, True)
        else:
            textblock(s, "Tippe einen Nachbarknoten an – über eine Kante, die noch nicht gelb ist.", 28,
                      pygame.Rect(p.left + 30, p.top + 46, p.width - 60, 90), NAVY, True)
        for i in range(self.max_herzen):
            herz(s, (W - 160 + (i % 5) * 32, 40 + (i // 5) * 34), i < self.herzen)
        bits_pille(s, self.bits)
        if self.ende:
            blit_txt(s, "ALLE WEGE GEFUNDEN!" if self.ende[0] else "Keine Herzen mehr …", 70, (W // 2, H // 2),
                     GOLD if self.ende[0] else ROT, "titel", "center")
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


FALLSCHIRM_FARBEN = [((235, 85, 85), (250, 235, 225)), ((70, 140, 230), (240, 245, 255)), ((250, 170, 40), (255, 245, 210)),
                     ((120, 200, 90), (240, 255, 230)), ((170, 100, 220), (245, 235, 255))]


def kirmes_hintergrund(s, t):
    """Jahrmarkt: Nachthimmel-Verlauf, Zeltdach mit Wimpeln, Lichterkette, Holzboden."""
    for y in range(0, H, 6):
        u = y / H
        pygame.draw.rect(s, (int(25 + 35 * u), int(18 + 20 * u), int(55 + 25 * u)), (0, y, W, 6))
    for k in range(30):                                      # Sterne
        x, y = (k * 211) % W, 120 + (k * 97) % 260
        if (k + int(t * 2)) % 7:
            pygame.draw.circle(s, (230, 230, 255), (x, y), 2)
    n = 16
    for k in range(n):                                       # Zeltdach mit Bögen
        x0 = k * W / n
        pygame.draw.rect(s, (200, 50, 60) if k % 2 else (245, 235, 215), (x0, 0, W / n + 1, 60))
        pygame.draw.circle(s, (200, 50, 60) if k % 2 else (245, 235, 215), (int(x0 + W / n / 2), 60), int(W / n / 2))
    for k in range(25):                                      # Lichterkette
        x = k * W / 24
        y = 118 + math.sin(k / 24 * math.pi * 3) * 10
        an = (k + int(t * 3)) % 3
        pygame.draw.circle(s, [GOLD, (255, 120, 120), (120, 220, 255)][an], (int(x), int(y)), 6)
    pygame.draw.rect(s, (95, 65, 40), (0, H - 70, W, 70))
    for x in range(0, W, 60):
        pygame.draw.line(s, (75, 50, 30), (x, H - 70), (x, H), 2)


def fallschirm(s, x, y, text_, t, farbwahl=0):
    """Zahl an einem gestreiften Fallschirm: Kappe mit Bahnen und gewelltem Saum, Leinen, Kiste; schwingt leicht."""
    w_ = math.sin(t * 2.2 + x * 0.01) * 0.12                # Pendeln
    a, b = FALLSCHIRM_FARBEN[farbwahl % len(FALLSCHIRM_FARBEN)]
    cx, cy = x + math.sin(w_) * 80, y - 92                   # Kappenmitte (Aufhängung unten bei x, y - 22)
    rx, ry = 58, 40
    bahnen = 6
    pkt = lambda u, rr=1.0: (cx + math.cos(math.pi + u * math.pi + w_) * rx * rr, cy + math.sin(math.pi + u * math.pi + w_) * ry * rr)
    for i in range(bahnen):
        u0, u1 = i / bahnen, (i + 1) / bahnen
        poly = [(cx + math.sin(w_) * 4, cy + 6)] + [pkt(u0 + (u1 - u0) * k / 6) for k in range(7)]
        pygame.draw.polygon(s, a if i % 2 == 0 else b, poly)
    l, r_ = pkt(0.0), pkt(1.0)
    saum = []
    for k in range(bahnen * 4 + 1):                          # gewellter Saum zwischen den Rändern
        u = k / (bahnen * 4)
        sx, sy = l[0] + (r_[0] - l[0]) * u, l[1] + (r_[1] - l[1]) * u
        saum.append((sx, sy + 7 * abs(math.sin(u * bahnen * math.pi))))
    pygame.draw.polygon(s, a, [l] + saum + [r_])
    pygame.draw.lines(s, (60, 50, 60), False, saum, 2)
    pygame.draw.lines(s, (60, 50, 60), False, [pkt(k / 24) for k in range(25)], 2)
    glanz = pygame.Surface((rx, ry), pygame.SRCALPHA)
    pygame.draw.ellipse(glanz, (255, 255, 255, 60), glanz.get_rect())
    s.blit(glanz, (cx - rx * 0.7, cy - ry * 0.95))
    haken = (x, y - 26)
    for k in range(0, len(saum), 4):                         # Leinen von den Saumspitzen
        pygame.draw.line(s, (80, 80, 90), saum[k], haken, 1)
    kiste = pygame.Rect(0, 0, 64, 56)
    kiste.midtop = (x, y - 28)
    pygame.draw.rect(s, (40, 30, 20), kiste.move(3, 4), border_radius=8)
    pygame.draw.rect(s, (200, 150, 90), kiste, border_radius=8)
    pygame.draw.rect(s, (150, 100, 55), kiste, 3, border_radius=8)
    pygame.draw.line(s, (170, 120, 70), (kiste.left + 4, kiste.top + 10), (kiste.right - 4, kiste.top + 10), 2)
    px = passender_text(text_, 32, kiste.width - 10, "titel")
    blit_txt(s, text_, px, (kiste.centerx, kiste.centery + 4), NAVY, "titel", "center")


class Fangen(Shooter):
    """Seitenansicht: Zahlen fallen vom Himmel. LEMMA fängt mit dem Korb nur die Teiler von n – den Rest ausweichen."""
    def neue_welle(self):
        r = self.r
        n = r.choice([12, 18, 20, 24, 28, 30, 36, 40, 42, 45, 48, 60])
        T = {d for d in range(1, n + 1) if n % d == 0 and d <= 30}
        andere = [z for z in range(2, 31) if n % z]
        werte = r.sample(sorted(T), min(len(T), 5)) + r.sample(andere, 4)
        r.shuffle(werte)
        self.n_ziel, self.T = n, set(werte) & T
        self.A = self.B = set()
        tempo = 50 + 9 * self.welle
        self.zahlen = [[r.uniform(140, W - 140), -60 - i * 150, z, tempo * r.uniform(0.9, 1.15), None, z in T]
                       for i, z in enumerate(werte)]
        self.verpasst = []

    def update(self, dt):
        Szene.update(self, dt)
        e = self.app.ein
        knoepfe_pruefen(self.knoepfe, e, self.app.klang)
        if self.ende is not None:
            if self.t > self.ende[1]:
                self.app.wechsel(Ergebnis(self.app, self, self.ende[0]))
            return
        k = pygame.key.get_pressed()
        self.x += ((k[pygame.K_RIGHT] or k[pygame.K_d]) - (k[pygame.K_LEFT] or k[pygame.K_a])) * 700 * dt
        for p in e.zeiger.values():
            if p[1] > 200 and not self.schnell_rect().collidepoint(p):
                self.x += (p[0] - self.x) * min(1.0, dt * 12)
        self.x = max(60, min(W - 60, self.x))
        for f in self.funken:
            f[0] += f[2] * dt; f[1] += f[3] * dt; f[4] -= dt
        self.funken = [f for f in self.funken if f[4] > 0]
        if self.meldung:
            if self.t > self.meldung[0]:
                self.meldung = None
                self.welle += 1
                if self.welle >= self.WELLEN:
                    self.ende = (True, self.t + 1.5)
                else:
                    self.neue_welle()
            return
        for z in self.zahlen:
            if z[4] is not None:
                continue
            z[1] += z[3] * dt * (3.0 if self.schnell() else 1.0)
            if H - 232 < z[1] < H - 180 and abs(z[0] - self.x) < 70:          # im Korb gelandet
                z[4] = self.t
                self.explosion(self.x, H - 200, GRUEN if z[5] else ROT)
                if z[5]:
                    self.bits += 5
                    self.app.klang.spiel("bit")
                else:
                    self.fehler += 1
                    self.herzen -= 1
                    self.app.klang.spiel("aua")
                    if self.herzen <= 0:
                        self.ende = (False, self.t + 1.5)
            elif z[1] > H - 60:
                z[4] = self.t
                if z[5]:
                    self.fehler += 1
                    self.verpasst.append(z[2])
                    self.app.klang.spiel("falsch")
                else:
                    self.bits += 1
        if all(z[4] is not None for z in self.zahlen) and self.ende is None:
            teiler = ", ".join(str(d) for d in range(1, self.n_ziel + 1) if self.n_ziel % d == 0)
            txt_ = f"Teiler von {self.n_ziel}: {teiler}" + (f"  – verpasst: {', '.join(map(str, self.verpasst))}" if self.verpasst else "  ✓")
            self.meldung = (self.t + 2.8, txt_)

    def zeichnen(self, s):
        himmel(s, self.w["farbe"], self.t * 20)
        pygame.draw.rect(s, (96, 170, 78), (0, H - 60, W, 60))
        pygame.draw.rect(s, (80, 150, 66), (0, H - 60, W, 8))
        for x, y, wert, v, tt, ok in self.zahlen:
            if tt is not None:
                continue
            fallschirm(s, x, y, str(wert), self.t, wert)
        im = anim("laufen").bild(self.t, 130, 10)
        s.blit(im, im.get_rect(midbottom=(self.x, H - 50)))
        korb = pygame.Rect(0, 0, 130, 46)
        korb.midbottom = (self.x, H - 172)               # über LEMMAs Kopf
        pygame.draw.polygon(s, (150, 100, 50), [(korb.left, korb.top), (korb.right, korb.top), (korb.right - 12, korb.bottom),
                                                (korb.left + 12, korb.bottom)])
        for j in range(3):                               # Flechtmuster
            yy = korb.top + 10 + j * 12
            for i in range(0, korb.width - 28 - j * 8, 18):
                pygame.draw.ellipse(s, (185, 130, 70) if (i // 18 + j) % 2 else (125, 80, 40),
                                    (korb.left + 10 + j * 4 + i, yy, 18, 10))
        pygame.draw.rect(s, (110, 70, 35), (korb.left - 4, korb.top - 6, korb.width + 8, 10), border_radius=5)
        for f in self.funken:
            pygame.draw.circle(s, f[5], (int(f[0]), int(f[1])), 4)
        p = pygame.Rect(190, 14, W - 380, 130)
        pygame.draw.rect(s, CREME, p, border_radius=18)
        pygame.draw.rect(s, self.w["farbe"], p, 5, border_radius=18)
        blit_txt(s, f"TEILER-FANGEN · Welle {min(self.welle + 1, self.WELLEN)}/{self.WELLEN}", 20, (p.left + 24, p.top + 12), GRAU, "fett")
        if self.meldung:
            textblock(s, self.meldung[1], 28, pygame.Rect(p.left + 30, p.top + 44, p.width - 60, 80),
                      GRUEN if "✓" in self.meldung[1] else ROT, True)
        else:
            blit_txt(s, f"Fang nur die Teiler von  {self.n_ziel}  –  allen anderen ausweichen!", 30,
                     (p.centerx, p.top + 56), NAVY, "titel", "midtop")
        self.schnell_zeichnen(s)
        for i in range(self.max_herzen):
            herz(s, (W - 160 + (i % 5) * 32, 40 + (i // 5) * 34), i < self.herzen)
        bits_pille(s, self.bits)
        if self.ende:
            blit_txt(s, "GESCHAFFT!" if self.ende[0] else "Keine Herzen mehr …", 80, (W // 2, H // 2),
                     GOLD if self.ende[0] else ROT, "titel", "center")
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


class Flappy(Rennen):
    """Seitenscroller: Tippen/Leertaste = flattern, sonst fällt LEMMA. Fliege durch die Lücke mit dem nächsten Folgenglied."""
    NAME = "FLAPPY-DROIDE"
    T_MINUS = T_PLUS = T_LOS = ()
    W_MINUS = W_PLUS = None
    ZEIGE_GAS = False
    HINWEIS = "Tippen / Leertaste = flattern · durch die richtige Lücke fliegen"

    def __init__(self, app, lid):
        self.y = 495.0
        self.vy = 0.0
        super().__init__(app, lid)

    def neue_frage(self):
        r = self.r
        art = r.choice(["plus", "mal", "zwei_plus", "fib", "quadrat"])
        if art == "plus":
            a0, d = r.randint(1, 9), r.randint(2, 7)
            f, regel = [a0], f"a₁ = {a0},  aₙ₊₁ = aₙ + {d}"
            for _ in range(4): f.append(f[-1] + d)
        elif art == "mal":
            a0, q = r.randint(1, 3), r.choice([2, 3])
            f, regel = [a0], f"a₁ = {a0},  aₙ₊₁ = {q} · aₙ"
            for _ in range(4): f.append(f[-1] * q)
        elif art == "zwei_plus":
            a0 = r.randint(0, 2)
            f, regel = [a0], f"a₁ = {a0},  aₙ₊₁ = 2 · aₙ + 1"
            for _ in range(4): f.append(2 * f[-1] + 1)
        elif art == "fib":
            a, b = r.randint(1, 3), r.randint(1, 4)
            f, regel = [a, b], f"a₁ = {a},  a₂ = {b},  aₙ₊₂ = aₙ₊₁ + aₙ"
            for _ in range(3): f.append(f[-1] + f[-2])
        else:
            f, regel = [k * k for k in range(1, 6)], "aₙ = n²"
        bekannt, z = f[:4], f[4]
        a = {"typ": "zahl", "loesung": z, "gen": "B6_rekursion",
             "frage": f"{regel}\nFolge: {', '.join(map(str, bekannt))}, …  Welches Glied kommt als Nächstes?",
             "erklaerung": f"Regel anwenden: das 5. Glied ist {z}."}
        falsch = {z + d for d in (-3, -2, -1, 1, 2, 3) if z + d >= 0} | {bekannt[-1] * 2, bekannt[-1] + bekannt[-2]}
        falsch.discard(z)
        opts = [z] + r.sample(sorted(falsch), 2)
        r.shuffle(opts)
        self.a, self.opts, self.ok = a, [str(o) for o in opts], opts.index(z)
        self.tor_x = float(W + 120) + 500
        self.tempo = (self.tor_x - self.AUTO_X) / (7.5 + 0.02 * len(a["frage"]))
        self.losgefahren = False
        self.turbo_weg = 0.0

    def gas_rect(self):
        return pygame.Rect(-10, -10, 0, 0)

    def spur_aus_tipp(self, p):
        return None

    def schild_rects(self):
        return []

    def update(self, dt):
        e = self.app.ein
        o, u = self.STRASSE
        if self.ende is None and (any(ev.key in (pygame.K_SPACE, pygame.K_UP, pygame.K_w, pygame.K_RETURN) for ev in e.tasten)
                                  or any(p[1] > 170 and not pygame.Rect(20, 20, 150, 56).collidepoint(p) for p in e.tipps)):
            self.vy = -430
            self.app.klang.spiel("sprung")
        self.vy = min(520, self.vy + 1150 * min(dt, 1 / 30))
        self.y += self.vy * min(dt, 1 / 30)
        if self.y > u - 30:
            self.y, self.vy = u - 30, -200                 # federt vom Boden ab
        if self.y < o + 20:
            self.y, self.vy = o + 20, 0
        n = len(self.opts)
        spur = (self.y - o) / ((u - o) / n) - 0.5
        self.ziel_spur = self.spur = max(0.0, min(n - 1.0, spur))
        super().update(dt)
        self.spur = max(0.0, min(n - 1.0, (self.y - o) / ((u - o) / n) - 0.5))

    def zeichnen(self, s):
        if not hintergrund(s, self.w["id"], self.weg):
            himmel(s, self.w["farbe"], self.weg * 0.1)
        o, u = self.STRASSE
        for x in range(-int(self.weg * 0.5) % 260 - 260, W, 260):              # Wolken
            pygame.draw.ellipse(s, (250, 250, 255), (x, o - 60 + (x // 260 % 3) * 40, 140, 44))
        pygame.draw.rect(s, (96, 170, 78), (0, u, W, H - u))
        n = len(self.opts)
        if self.tor_x < W + 200 and not (self.meldung and self.meldung[2] == GRUEN and self.tor_x > W):
            tx = int(self.tor_x)
            h = (u - o) / n
            for i in range(n + 1):                                             # Röhren zwischen den Lücken
                yb = o + h * i
                r_ = pygame.Rect(tx - 34, int(yb - 26), 68, 52)
                if i in (0, n):
                    r_ = pygame.Rect(tx - 34, 0 if i == 0 else int(yb - 26), 68, (int(yb + 26)) if i == 0 else H - int(yb - 26))
                r_ = r_.inflate(16, 0)
                pygame.draw.rect(s, (60, 160, 70), r_, border_radius=6)
                pygame.draw.rect(s, (120, 210, 120), (r_.left + 10, r_.top + 4, 12, r_.height - 8), border_radius=4)
                pygame.draw.rect(s, (30, 110, 40), r_, 4, border_radius=6)
                for kante in ((r_.top if i else None), (r_.bottom if i < n else None)):     # Röhrenkappen an den Lücken
                    if kante is not None:
                        k_ = pygame.Rect(r_.left - 8, kante - 10, r_.width + 16, 20)
                        pygame.draw.rect(s, (70, 180, 80), k_, border_radius=5)
                        pygame.draw.rect(s, (30, 110, 40), k_, 3, border_radius=5)
            for i, opt in enumerate(self.opts):
                y, _ = self.spur_y(i)
                richtig_zeigen = self.meldung and self.tor_nr and i == self.ok
                r_ = pygame.Rect(0, 0, 110, 50)
                r_.center = (tx + 90, y)
                pygame.draw.rect(s, (36, 140, 80) if richtig_zeigen else (28, 92, 170), r_, border_radius=12)
                pygame.draw.rect(s, WEISS, r_, 3, border_radius=12)
                pygame.draw.polygon(s, WEISS, [(r_.left - 4, y - 10), (r_.left - 18, y), (r_.left - 4, y + 10)])
                blit_txt(s, opt, 30, r_.center, WEISS, "titel", "center")
        im = anim("fliegen").bild(self.t, 110, 12)
        im = pygame.transform.rotate(im, max(-25, min(25, -self.vy / 18)))
        if self.schleudern > 0:
            im = pygame.transform.rotate(im, math.sin(self.schleudern * 20) * 30)
        s.blit(im, im.get_rect(center=(self.AUTO_X, self.y)))
        for x, sp_, art in self.dinge:
            yy, _ = self.spur_y(sp_)
            if art == "bit":
                pygame.draw.circle(s, (180, 120, 10), (int(x), int(yy)), 17)
                pygame.draw.circle(s, GOLD, (int(x), int(yy)), 14)
            else:
                b = anim("bug").bild(self.t, 70, 8)
                s.blit(b, b.get_rect(center=(int(x), int(yy))))
        for f in self.funken:
            pygame.draw.circle(s, f[5], (int(f[0]), int(f[1])), 4)
        if self.ende and self.ende[0]:
            for k in range(60):
                xx = (k * 173 + int(self.t * 80)) % W
                yy = (k * 89 + int(self.t * (160 + k % 5 * 30))) % H
                pygame.draw.rect(s, [GOLD, ROT, GRUEN, (47, 111, 220), WEISS][k % 5], (xx, yy, 8, 12))
        self.hud_zeichnen(s)


class Minispiel(Szene):
    """Gemeinsame Basis der Beam-Minispiele: fertig(bits) nach dem Ende, Tipp/Leertaste als Aktion."""
    TITEL = ""

    def __init__(self, app, fertig):
        super().__init__(app)
        self.fertig, self.bits, self.ende_t = fertig, 0, None
        self.r = neuer_zufall()

    def tipp(self):
        e = self.app.ein
        return bool(e.tipps) or any(ev.key in (pygame.K_SPACE, pygame.K_RETURN, pygame.K_UP) for ev in e.tasten)

    def beenden(self, nach=2.2):
        if self.ende_t is None:
            self.ende_t = self.t + nach

    def update(self, dt):
        super().update(dt)
        if self.ende_t is not None and (self.t > self.ende_t or (self.tipp() and self.t > self.ende_t - 1.2)):
            self.app.schliessen_overlay()
            self.fertig(self.bits)
            return True
        return False

    def rahmen(self, s, hinweis, ende_text=None):
        band = pygame.Surface((min(W - 40, 1000), 88 if hinweis and self.ende_t is None else 56), pygame.SRCALPHA)
        pygame.draw.rect(band, (15, 15, 35, 170), band.get_rect(), border_radius=16)
        s.blit(band, (W / 2 - band.get_width() / 2, 8))
        blit_txt(s, f"BEAM-BONUS: {self.TITEL}", 34, (W / 2, 16), GOLD, "titel", "midtop")
        if hinweis and self.ende_t is None:
            blit_txt(s, hinweis, 24, (W / 2, 62), WEISS, "fett", "midtop")
        blit_txt(s, f"+{self.bits} Bits", 34, (W - 30, H - 60), GOLD, "titel", "topright")
        if self.ende_t is not None and ende_text:
            blit_txt(s, ende_text, 60, (W / 2, H / 2), GOLD, "titel", "center")


class Darts(Minispiel):
    TITEL = "DARTS"
    ZAHLEN = [20, 1, 18, 4, 13, 6, 10, 15, 2, 17, 3, 19, 7, 16, 8, 11, 14, 9, 12, 5]

    def __init__(self, app, fertig):
        super().__init__(app, fertig)
        self.mx, self.my, self.R = W / 2, 400, 230
        self.pfeile = []                                 # (x, y, punkte, text)
        self.punkte = 0
        self.phase0 = self.r.uniform(0, 10)

    def wertung(self, x, y):
        d = math.hypot(x - self.mx, y - self.my) / self.R
        if d < 0.07:
            return 50, "BULL'S EYE!"
        if d < 0.16:
            return 25, "25"
        if d > 1.0:
            return 0, "daneben"
        w_ = (math.degrees(math.atan2(x - self.mx, -(y - self.my))) + 9) % 360
        z = self.ZAHLEN[int(w_ // 18)]
        if 0.95 < d <= 1.0:
            return 2 * z, f"Doppel {z}"
        if 0.55 < d < 0.62:
            return 3 * z, f"Dreifach {z}!"
        return z, str(z)

    def ziel(self):
        t = self.t + self.phase0
        unruhe = 150 + 40 * len(self.pfeile)
        return (self.mx + math.sin(t * 1.7) * unruhe * 0.9 + math.sin(t * 4.1) * 25,
                self.my + math.sin(t * 2.3 + 1) * unruhe * 0.8 + math.cos(t * 3.7) * 25)

    def update(self, dt):
        if super().update(dt):
            return
        if self.ende_t is None and self.tipp() and self.t > 0.4 and (not self.pfeile or self.t - self.pfeile[-1][4] > 0.5):
            x, y = self.ziel()
            p, t_ = self.wertung(x, y)
            self.pfeile.append((x, y, p, t_, self.t))
            self.punkte += p
            self.app.klang.spiel("dose" if p else "plopp")
            if len(self.pfeile) == 3:
                self.bits = self.punkte // 4 + (15 if self.punkte >= 100 else 0)
                self.beenden()

    def zeichnen(self, s):
        s.fill((24, 18, 40))
        pygame.draw.rect(s, (70, 45, 30), (0, H - 90, W, 90))
        mx, my, R = self.mx, self.my, self.R
        pygame.draw.circle(s, (20, 20, 20), (mx, my), R + 46)
        for i, z in enumerate(self.ZAHLEN):              # Segmente
            w0, w1 = math.radians(i * 18 - 9 - 90), math.radians(i * 18 + 9 - 90)
            for r0, r1, farben in ((0.16, 1.0, ((235, 225, 200), (25, 25, 25))), (0.55, 0.62, ((200, 40, 40), (40, 150, 70))),
                                   (0.95, 1.0, ((200, 40, 40), (40, 150, 70)))):
                pts = [(mx + math.cos(w) * R * rr, my + math.sin(w) * R * rr)
                       for rr, w in [(r0, w0), (r1, w0), (r1, (w0 + w1) / 2), (r1, w1), (r0, w1)]]
                pygame.draw.polygon(s, farben[i % 2], pts)
            wz = math.radians(i * 18 - 90)
            blit_txt(s, str(z), 22, (mx + math.cos(wz) * (R + 24), my + math.sin(wz) * (R + 24)), WEISS, "fett", "center")
        pygame.draw.circle(s, (40, 150, 70), (mx, my), int(R * 0.16))
        pygame.draw.circle(s, (200, 40, 40), (mx, my), int(R * 0.07))
        for x, y, p, t_, tt in self.pfeile:
            pygame.draw.line(s, (90, 90, 100), (x, y), (x + 34, y - 30), 5)
            pygame.draw.polygon(s, (230, 60, 60), [(x + 30, y - 26), (x + 50, y - 30), (x + 38, y - 46)])
            pygame.draw.circle(s, (230, 230, 240), (int(x), int(y)), 4)
            if self.t - tt < 1.2:
                blit_txt(s, t_, 34, (x, y - 70 - (self.t - tt) * 30), GOLD, "titel", "center")
        if self.ende_t is None:
            x, y = self.ziel()
            pygame.draw.circle(s, (80, 230, 255), (int(x), int(y)), 18, 3)
            pygame.draw.line(s, (80, 230, 255), (x - 30, y), (x + 30, y), 2)
            pygame.draw.line(s, (80, 230, 255), (x, y - 30), (x, y + 30), 2)
        for k in range(3):
            pygame.draw.polygon(s, (230, 60, 60) if k >= len(self.pfeile) else (80, 80, 90),
                                [(40 + k * 40, H - 30), (58 + k * 40, H - 70), (76 + k * 40, H - 30)])
        blit_txt(s, f"Punkte: {self.punkte}", 30, (30, 110), WEISS, "titel")
        self.rahmen(s, "Tippen (oder Leertaste), wenn das Kreuz gut steht – 3 Pfeile",
                    f"{self.punkte} Punkte!" if self.pfeile else None)


class HauDenLukas(Minispiel):
    TITEL = "HAU DEN LUKAS"

    def __init__(self, app, fertig):
        super().__init__(app, fertig)
        self.versuche = []                               # erreichte Höhen 0..1
        self.flug = None                                 # (höhe, start)
        self.p0 = self.t

    def kraft(self):
        u = ((self.t - self.p0) * (1.3 + 0.35 * len(self.versuche))) % 2
        return u if u < 1 else 2 - u

    def update(self, dt):
        if super().update(dt):
            return
        if self.flug:
            if self.t - self.flug[1] > 1.3:
                self.flug = None
                self.p0 = self.t
                if len(self.versuche) == 3:
                    self.bits = sum(int(h * 10) for h in self.versuche) + 10 * sum(h > 0.95 for h in self.versuche)
                    self.beenden()
            return
        if self.ende_t is None and self.tipp() and self.t > 0.4:
            h = self.kraft()
            self.versuche.append(h)
            self.flug = (h, self.t)
            self.app.klang.spiel("aua")

    def zeichnen(self, s):
        kirmes_hintergrund(s, self.t)
        turm = pygame.Rect(W / 2 - 40, 170, 80, 450)
        pygame.draw.rect(s, (120, 80, 45), turm.inflate(24, 10), border_radius=14)          # Holzrahmen
        pygame.draw.rect(s, (200, 60, 60), turm, border_radius=12)
        pygame.draw.rect(s, (230, 110, 100), (turm.left + 8, turm.top + 6, 12, turm.height - 12), border_radius=6)
        for k in range(10):
            y = turm.bottom - (k + 1) * turm.height / 10
            pygame.draw.line(s, WEISS, (turm.left + 8, y), (turm.right - 8, y), 3)
            blit_txt(s, str((k + 1) * 10), 18, (turm.right + 30, y), WEISS, "fett", "center")
        klingel = self.flug and self.flug[0] > 0.95 and self.t - self.flug[1] > 0.45
        pygame.draw.circle(s, (255, 230, 80) if klingel else GOLD, (turm.centerx, turm.top - 30), 40)
        if klingel:
            for k in range(10):
                w_ = k / 10 * 2 * math.pi
                pygame.draw.line(s, GOLD, (turm.centerx + math.cos(w_) * 50, turm.top - 30 + math.sin(w_) * 50),
                                 (turm.centerx + math.cos(w_) * 80, turm.top - 30 + math.sin(w_) * 80), 4)
        if self.flug:                                    # Puck steigt und fällt
            u = (self.t - self.flug[1]) / 1.3
            hoehe = self.flug[0] * math.sin(min(1.0, u) * math.pi)
        else:
            hoehe = 0.0
        py = turm.bottom - 20 - hoehe * (turm.height - 30)
        pygame.draw.rect(s, (40, 40, 50), (turm.centerx - 30, py - 14, 60, 28), border_radius=8)
        pygame.draw.rect(s, (110, 70, 35), (W / 2 - 120, turm.bottom, 240, 40), border_radius=8)
        # Kraftanzeige
        k_ = pygame.Rect(140, 170, 50, 430)
        pygame.draw.rect(s, (50, 50, 60), k_, border_radius=10)
        f = self.kraft() if not self.flug and self.ende_t is None else (self.versuche[-1] if self.versuche else 0)
        hh = int(k_.height * f)
        farbe = GRUEN if f < 0.6 else GOLD if f < 0.9 else ROT
        pygame.draw.rect(s, farbe, (k_.left, k_.bottom - hh, k_.width, hh), border_radius=10)
        pygame.draw.rect(s, WEISS, k_, 3, border_radius=10)
        pygame.draw.line(s, WEISS, (k_.left - 10, k_.top + k_.height * 0.05), (k_.right + 10, k_.top + k_.height * 0.05), 3)
        im = anim("jubeln" if klingel else "laufen").bild(self.t, 170, 10)
        s.blit(im, im.get_rect(midbottom=(W / 2 - 180, turm.bottom + 30)))
        for i, h in enumerate(self.versuche):
            blit_txt(s, f"{i + 1}. Schlag: {int(h * 100)}", 26, (W - 300, 200 + i * 40), WEISS, "fett")
        self.rahmen(s, "Tippen, wenn die Kraftanzeige ganz oben ist – 3 Schläge",
                    "DING DING DING!" if any(h > 0.95 for h in self.versuche) else "Gut gehauen!")


class Ballons(Minispiel):
    TITEL = "BALLON-PLATZEN"
    DAUER = 12.0

    def __init__(self, app, fertig):
        super().__init__(app, fertig)
        self.ballons = []                                # [x, y, v, art, symbol, geplatzt_t]
        self.takt = 0.0
        self.platzer = []

    def update(self, dt):
        if super().update(dt):
            return
        if self.ende_t is not None:
            return
        if self.t > self.DAUER:
            self.beenden(2.0)
            return
        self.takt -= dt
        if self.takt <= 0:
            self.takt = self.r.uniform(0.35, 0.7)
            art = self.r.choices(["normal", "gold", "bug"], [7, 1, 2])[0]
            self.ballons.append([self.r.uniform(100, W - 100), H + 60, self.r.uniform(150, 260) * (1.3 if art == "gold" else 1),
                                 art, self.r.choice("∀∃∈∪∩¬→≡∅π"), None])
        for b in self.ballons:
            if b[5] is None:
                b[1] -= b[2] * dt
                b[0] += math.sin(self.t * 2 + b[2]) * 30 * dt
        for p in self.app.ein.tipps:
            for b in self.ballons:
                if b[5] is None and math.hypot(p[0] - b[0], p[1] - b[1]) < 50:
                    b[5] = self.t
                    if b[3] == "bug":
                        self.bits = max(0, self.bits - 3)
                        self.app.klang.spiel("aua")
                    else:
                        self.bits += 5 if b[3] == "gold" else 1
                        self.app.klang.spiel("plopp")
                    break
        self.ballons = [b for b in self.ballons if b[1] > -80 and (b[5] is None or self.t - b[5] < 0.3)]

    def zeichnen(self, s):
        himmel(s, (47, 111, 220), self.t * 20)
        for x, y, v, art, sym, pt in self.ballons:
            if pt is not None:
                for k in range(8):
                    w_ = k / 8 * 2 * math.pi
                    rr = 30 + (self.t - pt) * 200
                    pygame.draw.line(s, WEISS, (x + math.cos(w_) * rr * 0.5, y + math.sin(w_) * rr * 0.5),
                                     (x + math.cos(w_) * rr, y + math.sin(w_) * rr), 3)
                continue
            farbe = {"normal": [(230, 70, 90), (70, 140, 230), (80, 190, 100), (240, 150, 40)][int(v) % 4],
                     "gold": GOLD, "bug": (150, 90, 210)}[art]
            pygame.draw.line(s, (90, 90, 90), (x, y + 50), (x + math.sin(self.t * 3) * 6, y + 110), 2)
            pygame.draw.ellipse(s, tuple(int(c * 0.7) for c in farbe), (x - 40, y - 50, 80, 100))
            pygame.draw.ellipse(s, farbe, (x - 40, y - 52, 74, 96))
            pygame.draw.ellipse(s, (255, 255, 255), (x - 22, y - 36, 16, 26))
            pygame.draw.polygon(s, farbe, [(x - 8, y + 54), (x + 8, y + 54), (x, y + 44)])
            if art == "bug":
                b = anim("bug").bild(self.t, 60, 8)
                s.blit(b, b.get_rect(center=(x, y)))
            else:
                blit_txt(s, sym, 38, (x, y), WEISS, "titel", "center")
        if self.ende_t is None:
            rest = max(0.0, self.DAUER - self.t)
            pygame.draw.rect(s, (40, 40, 60), (W / 2 - 200, 100, 400, 14), border_radius=7)
            pygame.draw.rect(s, GOLD, (W / 2 - 200, 100, int(400 * rest / self.DAUER), 14), border_radius=7)
        self.rahmen(s, "Ballons antippen! Gold = +5, Bug-Ballons in Ruhe lassen!", "Zeit um!")


class GruppenSudoku(Szene):
    """Draufsicht auf eine Verknüpfungstafel: fehlende Felder antippen (Wert weiterschalten) und prüfen.
    Gruppentafeln sind lateinische Quadrate: jedes Element genau einmal pro Zeile und Spalte."""
    RUNDEN = 4

    def __init__(self, app, lid):
        super().__init__(app)
        self.lid = lid
        self.w, self.lv = level_info(lid)
        self.musik = self.w["musik"]
        self.boss = False
        self.r = neuer_zufall()
        self.herzen = self.max_herzen = app.sp.d["herzen"]
        self.fehler = 0
        self.bits = 0
        self.runde = 0
        self.ende = None
        self.meldung = None
        self.funken = []
        self.knoepfe_fest = [Knopf((20, 20, 150, 56), "◀ Karte", lambda: app.wechsel(Karte(app)), GRAU, 22,
                                   taste=(pygame.K_ESCAPE,)),
                             Knopf((W - 290, H - 110, 250, 84), "Prüfen", self.pruefen, GRUEN, 34, taste=(pygame.K_RETURN,))]
        self.neue_tafel()

    def neue_tafel(self):
        r = self.r
        art = [("ℤ₃", 3, "+"), ("ℤ₄", 4, "+"), ("ℤ₅", 5, "+"), ("ℤ₅*", 4, "·"), ("ℤ₆", 6, "+")][min(4, self.runde + r.randint(0, 1))]
        name, n, op = art
        if name == "ℤ₅*":
            el = [1, 2, 3, 4]
            tab = [[(a * b) % 5 for b in el] for a in el]
        else:
            el = list(range(n))
            tab = [[(a + b) % n for b in el] for a in el]
        self.name, self.op, self.el, self.tab = name, op, el, tab
        zellen = [(i, j) for i in range(len(el)) for j in range(len(el))]
        leer = r.sample(zellen, min(len(zellen) - len(el), 4 + 2 * self.runde))
        self.eingabe = {z: None for z in leer}
        self.falsch = set()
        self.versuche = 0

    def geo(self):
        n = len(self.el)
        c = min(80, int((H - 260) / (n + 1)))
        x0 = W / 2 - c * (n + 1) / 2
        return x0, 190, c

    def update(self, dt):
        super().update(dt)
        e = self.app.ein
        for f in self.funken:
            f[0] += f[2] * dt; f[1] += f[3] * dt; f[3] += 400 * dt; f[4] -= dt
        self.funken = [f for f in self.funken if f[4] > 0]
        if self.ende is not None:
            if self.t > self.ende[1]:
                self.app.wechsel(Ergebnis(self.app, self, self.ende[0]))
            return
        if self.meldung:
            if self.t > self.meldung[0]:
                self.meldung = None
                self.neue_tafel()
            return
        knoepfe_pruefen(self.knoepfe_fest, e, self.app.klang)
        x0, y0, c = self.geo()
        for p in e.tipps:
            j, i = int((p[0] - x0) / c) - 1, int((p[1] - y0) / c) - 1
            if (i, j) in self.eingabe:
                alt = self.eingabe[(i, j)]
                k = -1 if alt is None else self.el.index(alt)
                self.eingabe[(i, j)] = self.el[(k + 1) % len(self.el)]
                self.falsch.discard((i, j))
                self.app.klang.spiel("klick")

    def pruefen(self):
        if self.meldung or self.ende:
            return
        falsch = {z for z, v in self.eingabe.items() if v != self.tab[z[0]][z[1]]}
        self.versuche += 1
        if not falsch:
            self.bits += 10 + 3 * len(self.eingabe) - 4 * (self.versuche - 1)
            self.app.klang.spiel("tor")
            for _ in range(60):
                w_ = self.r.uniform(0, 2 * math.pi)
                self.funken.append([W / 2, H / 2, math.cos(w_) * 320, math.sin(w_) * 320 - 200, 1.0,
                                    self.r.choice([GOLD, GRUEN, WEISS])])
            self.runde += 1
            if self.runde >= self.RUNDEN:
                self.ende = (True, self.t + 1.8)
            else:
                self.meldung = (self.t + 1.6, f"Richtig! Die Tafel von ({self.name}, {self.op}) ist vollständig.")
            return
        self.falsch = falsch
        self.app.klang.spiel("falsch")
        if self.versuche % 2 == 0:                       # jeder zweite Fehlversuch kostet ein Herz
            self.fehler += 1
            self.herzen -= 1
            self.app.klang.spiel("aua")
            if self.herzen <= 0:
                self.ende = (False, self.t + 2.0)

    def zeichnen(self, s):
        himmel(s, self.w["farbe"], self.t * 20)
        x0, y0, c = self.geo()
        n = len(self.el)
        brett = pygame.Rect(x0 - 24, y0 - 24, c * (n + 1) + 48, c * (n + 1) + 48)
        pygame.draw.rect(s, (40, 60, 50), brett, border_radius=18)              # Tafel
        pygame.draw.rect(s, (120, 80, 45), brett, 10, border_radius=18)
        kreide = (235, 240, 230)
        blit_txt(s, self.op, int(c * 0.6), (x0 + c / 2, y0 + c / 2), GOLD, "titel", "center")
        for k, a in enumerate(self.el):
            blit_txt(s, str(a), int(c * 0.5), (x0 + c * (k + 1.5), y0 + c / 2), GOLD, "titel", "center")
            blit_txt(s, str(a), int(c * 0.5), (x0 + c / 2, y0 + c * (k + 1.5)), GOLD, "titel", "center")
        pygame.draw.line(s, kreide, (x0 + c, y0 + 6), (x0 + c, y0 + c * (n + 1) - 6), 3)
        pygame.draw.line(s, kreide, (x0 + 6, y0 + c), (x0 + c * (n + 1) - 6, y0 + c), 3)
        for i in range(n):
            for j in range(n):
                r_ = pygame.Rect(x0 + c * (j + 1) + 4, y0 + c * (i + 1) + 4, c - 8, c - 8)
                if (i, j) in self.eingabe:
                    v = self.eingabe[(i, j)]
                    farbe = (180, 60, 60) if (i, j) in self.falsch else (70, 100, 160) if v is not None else (60, 80, 70)
                    pygame.draw.rect(s, farbe, r_, border_radius=10)
                    pygame.draw.rect(s, kreide, r_, 2, border_radius=10)
                    blit_txt(s, "?" if v is None else str(v), int(c * 0.5), r_.center, WEISS, "titel", "center")
                else:
                    blit_txt(s, str(self.tab[i][j]), int(c * 0.5), r_.center, kreide, "titel", "center")
        for f in self.funken:
            pygame.draw.circle(s, f[5], (int(f[0]), int(f[1])), 4)
        p = pygame.Rect(190, 14, W - 380, 140)
        pygame.draw.rect(s, CREME, p, border_radius=18)
        pygame.draw.rect(s, self.w["farbe"], p, 5, border_radius=18)
        blit_txt(s, f"GRUPPEN-SUDOKU · Tafel {min(self.runde + 1, self.RUNDEN)}/{self.RUNDEN}", 20, (p.left + 24, p.top + 12), GRAU, "fett")
        if self.meldung:
            textblock(s, self.meldung[1], 30, pygame.Rect(p.left + 30, p.top + 46, p.width - 60, 90), GRUEN, True)
        else:
            textblock(s, f"Vervollständige die Verknüpfungstafel von ({self.name}, {self.op}). "
                         "Felder antippen, bis der richtige Wert dasteht.", 26,
                      pygame.Rect(p.left + 30, p.top + 44, p.width - 60, 90), NAVY, True)
        tipp = "Tipp: In einer Gruppentafel steht jedes Element in jeder Zeile und Spalte genau einmal."
        textblock(s, tipp, 22, pygame.Rect(30, H - 150, x0 - 60, 140), NAVY)
        for i in range(self.max_herzen):
            herz(s, (W - 160 + (i % 5) * 32, 40 + (i // 5) * 34), i < self.herzen)
        bits_pille(s, self.bits)
        im = anim("tafel").bild(self.t, 200, 6)
        s.blit(im, im.get_rect(bottomright=(W - 30, H - 120)))
        if self.ende:
            blit_txt(s, "ALLE TAFELN KOMPLETT!" if self.ende[0] else "Keine Herzen mehr …", 70, (W // 2, H // 2),
                     GOLD if self.ende[0] else ROT, "titel", "center")
        for k in self.knoepfe_fest:
            k.zeichnen(s, self.app.ein)


class WhacABug(Minispiel):
    """Bugs schauen aus Löchern – schnell antippen (oder Taste 1–9 wie ein Nummernblock). Katzen nicht hauen!"""
    TITEL = "WHAC-A-BUG"
    DAUER = 15.0

    def __init__(self, app, fertig):
        super().__init__(app, fertig)
        self.loecher = [(W / 2 + (k % 3 - 1) * 260, 300 + (k // 3) * 140) for k in range(9)]
        self.auf = {}                                    # loch -> [art, seit, bis, getroffen_t]
        self.takt = 0.5
        self.hammer = None

    def update(self, dt):
        if super().update(dt):
            return
        if self.ende_t is not None:
            return
        if self.t > self.DAUER:
            self.beenden(2.0)
            return
        self.takt -= dt
        tempo = 1.0 - 0.45 * self.t / self.DAUER         # wird schneller
        if self.takt <= 0:
            self.takt = self.r.uniform(0.35, 0.8) * tempo
            frei = [k for k in range(9) if k not in self.auf]
            if frei:
                k = self.r.choice(frei)
                art = self.r.choices(["bug", "gold", "katze"], [8, 1, 2])[0]
                self.auf[k] = [art, self.t, self.t + self.r.uniform(0.8, 1.4) * tempo, None]
        ziele = []
        for p in self.app.ein.tipps:
            for k, (x, y) in enumerate(self.loecher):
                if abs(p[0] - x) < 100 and y - 120 < p[1] < y + 40:
                    ziele.append(k)
        tasten_reihe = [pygame.K_7, pygame.K_8, pygame.K_9, pygame.K_4, pygame.K_5, pygame.K_6, pygame.K_1, pygame.K_2, pygame.K_3]
        for ev in self.app.ein.tasten:
            if ev.key in tasten_reihe:
                ziele.append(tasten_reihe.index(ev.key))
        for k in ziele:
            self.hammer = (k, self.t)
            a = self.auf.get(k)
            if a and a[3] is None:
                a[3] = self.t
                a[2] = self.t + 0.35
                if a[0] == "katze":
                    self.bits = max(0, self.bits - 3)
                    self.app.klang.spiel("aua")
                else:
                    self.bits += 4 if a[0] == "gold" else 1
                    self.app.klang.spiel("dose")
        for k in [k for k, a in self.auf.items() if self.t > a[2]]:
            del self.auf[k]

    def zeichnen(self, s):
        s.fill((70, 130, 60))
        for k in range(40):                              # Grasbüschel
            x, y = (k * 151) % W, 140 + (k * 97) % (H - 160)
            pygame.draw.line(s, (60, 115, 50), (x, y), (x - 6, y - 14), 3)
            pygame.draw.line(s, (60, 115, 50), (x, y), (x + 6, y - 14), 3)
        for k, (x, y) in enumerate(self.loecher):
            pygame.draw.ellipse(s, (60, 40, 25), (x - 90, y - 26, 180, 56))
            a = self.auf.get(k)
            if a:
                u = min(1.0, (self.t - a[1]) / 0.15, max(0.0, (a[2] - self.t) / 0.15))
                if a[0] == "katze":
                    im = anim("katze").bild(self.t, 110, 1)
                else:
                    im = anim("bug").bild(self.t, 110, 8)
                if a[3] is not None:
                    im = pygame.transform.smoothscale(im, (im.get_width(), max(1, im.get_height() // 2)))
                hh = int(im.get_height() * u)
                if hh > 0:
                    teil = im.subsurface((0, 0, im.get_width(), hh))
                    s.blit(teil, teil.get_rect(midbottom=(x, y + 4)))
                if a[0] == "gold" and a[3] is None:
                    pygame.draw.circle(s, GOLD, (int(x), int(y - hh - 6)), 10)
            pygame.draw.ellipse(s, (90, 60, 35), (x - 96, y, 192, 34))                # vorderer Lochrand
            blit_txt(s, "789456123"[k], 18, (x + 80, y + 26), (200, 230, 190), "fett", "center")
        if self.hammer and self.t - self.hammer[1] < 0.18:
            x, y = self.loecher[self.hammer[0]]
            pygame.draw.rect(s, (120, 80, 45), (x + 20, y - 150, 16, 110), border_radius=6)
            pygame.draw.rect(s, (200, 60, 60), (x - 30, y - 90, 110, 50), border_radius=12)
        if self.ende_t is None:
            rest = max(0.0, self.DAUER - self.t)
            pygame.draw.rect(s, (40, 40, 60), (W / 2 - 200, 100, 400, 14), border_radius=7)
            pygame.draw.rect(s, GOLD, (W / 2 - 200, 100, int(400 * rest / self.DAUER), 14), border_radius=7)
        self.rahmen(s, "Bugs antippen (oder Ziffern 1–9)! Gold = +4 · Katzen nicht hauen!", "Zeit um!")


class FormelMemory(Minispiel):
    """Inhaltliches Memory: äquivalente Formel-Paare finden (4 Paare, 8 Karten)."""
    TITEL = "FORMEL-MEMORY"
    PAARE = [  # (Klasse, Karte 1, Karte 2) – gleiche Klasse = logisch äquivalent; pro Spiel jede Klasse nur einmal
        ("imp", "A → B", "¬A ∨ B"), ("imp", "A → B", "¬B → ¬A"), ("imp", "¬A ∨ B", "¬B → ¬A"),
        ("nand", "¬(A ∧ B)", "¬A ∨ ¬B"), ("nor", "¬(A ∨ B)", "¬A ∧ ¬B"),
        ("aeq", "A ↔ B", "(A → B) ∧ (B → A)"), ("A", "¬¬A", "A"), ("A", "A ∨ (A ∧ B)", "A"), ("A", "A ∧ (A ∨ B)", "¬¬A"),
        ("dist", "A ∧ (B ∨ C)", "(A ∧ B) ∨ (A ∧ C)"), ("distM", "A ∩ (B ∪ C)", "(A ∩ B) ∪ (A ∩ C)"),
        ("all", "¬∀x P(x)", "∃x ¬P(x)"), ("ex", "¬∃x P(x)", "∀x ¬P(x)")]

    def __init__(self, app, fertig):
        super().__init__(app, fertig)
        gewaehlt, klassen = [], set()
        for k, a, b in self.r.sample(self.PAARE, len(self.PAARE)):
            if k not in klassen and len(gewaehlt) < 4:
                klassen.add(k)
                gewaehlt.append((k, a, b))
        self.karten = [[txt_, k, False] for k, a, b in gewaehlt for txt_ in (a, b)]   # text, klasse, gefunden
        self.r.shuffle(self.karten)
        self.offen = []
        self.zu_t = None
        self.zuege = 0

    def rect(self, k):
        bw, bh = min(260, (W - 160) // 4), 150
        x0 = W / 2 - 2 * bw - 30
        return pygame.Rect(x0 + (k % 4) * (bw + 20), 170 + (k // 4) * (bh + 30), bw, bh)

    def update(self, dt):
        if super().update(dt):
            return
        if self.ende_t is not None:
            return
        if self.zu_t and self.t > self.zu_t:
            self.offen, self.zu_t = [], None
        if self.zu_t:
            return
        for p in self.app.ein.tipps:
            for k, kt in enumerate(self.karten):
                if self.rect(k).collidepoint(p) and not kt[2] and k not in self.offen:
                    self.offen.append(k)
                    self.app.klang.spiel("klick")
                    if len(self.offen) == 2:
                        self.zuege += 1
                        a, b = (self.karten[i] for i in self.offen)
                        if a[1] == b[1]:
                            a[2] = b[2] = True
                            self.offen = []
                            self.bits += 5
                            self.app.klang.spiel("richtig")
                            if all(kk[2] for kk in self.karten):
                                self.bits += max(0, 16 - 2 * self.zuege)
                                self.beenden()
                        else:
                            self.zu_t = self.t + 1.1
                    break

    def zeichnen(self, s):
        for y in range(0, H, 6):
            u = y / H
            pygame.draw.rect(s, (int(20 + 20 * u), int(40 + 30 * u), int(80 + 30 * u)), (0, y, W, 6))
        for k, (txt_, paar, gef) in enumerate(self.karten):
            r_ = self.rect(k)
            sichtbar = gef or k in self.offen
            pygame.draw.rect(s, (12, 14, 30), r_.move(4, 6), border_radius=16)
            pygame.draw.rect(s, (60, 150, 90) if gef else CREME if sichtbar else (47, 111, 220), r_, border_radius=16)
            pygame.draw.rect(s, WEISS, r_, 3, border_radius=16)
            if sichtbar:
                px = passender_text(txt_, 34, r_.width - 20, "fett")
                blit_txt(s, txt_, px, r_.center, WEISS if gef else NAVY, "fett", "center")
            else:                                        # Kartenrücken: Muster mit Junktoren
                inn = r_.inflate(-16, -16)
                pygame.draw.rect(s, (35, 85, 180), inn, border_radius=10)
                for i, z in enumerate("∧∨¬→↔≡"):
                    blit_txt(s, z, 20, (inn.left + 18 + (i % 3) * (inn.width - 36) / 2, inn.top + 16 + (i // 3) * (inn.height - 32)),
                             (90, 140, 230), "fett", "center")
                pygame.draw.circle(s, GOLD, r_.center, 26)
                pygame.draw.circle(s, WEISS, r_.center, 26, 3)
                blit_txt(s, "≡", 34, r_.center, NAVY, "fett", "center")
        blit_txt(s, f"Züge: {self.zuege}", 26, (30, 110), WEISS, "fett")
        self.rahmen(s, "Finde die äquivalenten Paare – zwei Karten aufdecken!", "Alle Paare gefunden!")


class BlitzWahrheit(Minispiel):
    """Inhaltliches Reaktionsspiel: Aussagen schnell mit w/f bewerten (← = w, → = f, oder Knöpfe)."""
    TITEL = "BLITZ-WAHRHEIT"
    DAUER = 20.0

    def __init__(self, app, fertig):
        super().__init__(app, fertig)
        self.serie = 0
        self.anzeige = None                              # (text, ok, t)
        self.neu()

    def neu(self):
        r = self.r
        art = r.randrange(4)
        if art == 0:
            a, b = r.choice("wf"), r.choice("wf")
            op = r.choice(["∧", "∨", "→", "↔"])
            A, B = a == "w", b == "w"
            wert = {"∧": A and B, "∨": A or B, "→": (not A) or B, "↔": A == B}[op]
            self.frage = f"{a} {op} {b}"
        elif art == 1:
            M = sorted(r.sample(range(1, 10), 3))
            x = r.randint(1, 9)
            self.frage, wert = f"{x} ∈ {{{', '.join(map(str, M))}}}", x in M
        elif art == 2:
            a, b = r.randint(2, 9), r.choice([12, 15, 16, 18, 20, 21, 24, 27, 28, 30])
            self.frage, wert = f"{a} | {b}", b % a == 0
        else:
            A = set(r.sample(range(1, 6), 2))
            B = A | set(r.sample(range(1, 6), r.randint(0, 2))) if r.random() < 0.6 else set(r.sample(range(1, 6), 3))
            self.frage = f"{{{', '.join(map(str, sorted(A)))}}} ⊆ {{{', '.join(map(str, sorted(B)))}}}"
            wert = A <= B
        self.wert = wert
        self.frage_t = self.t

    def knoepfe(self):
        return pygame.Rect(W / 2 - 330, H - 190, 300, 110), pygame.Rect(W / 2 + 30, H - 190, 300, 110)

    def update(self, dt):
        if super().update(dt):
            return
        if self.ende_t is not None:
            return
        if self.t > self.DAUER:
            self.beenden(2.0)
            return
        kw, kf = self.knoepfe()
        antwort = None
        for ev in self.app.ein.tasten:
            if ev.key in (pygame.K_LEFT, pygame.K_w, pygame.K_t, pygame.K_j):
                antwort = True
            elif ev.key in (pygame.K_RIGHT, pygame.K_f, pygame.K_n):
                antwort = False
        for p in self.app.ein.tipps:
            if kw.collidepoint(p):
                antwort = True
            elif kf.collidepoint(p):
                antwort = False
        if antwort is not None:
            ok = antwort == self.wert
            self.anzeige = (self.frage + ("  ✓" if ok else f"  ist {'w' if self.wert else 'f'}!"), ok, self.t)
            if ok:
                self.serie += 1
                self.bits += 1 + min(4, self.serie // 3)
                self.app.klang.spiel("bit")
            else:
                self.serie = 0
                self.app.klang.spiel("falsch")
            self.neu()

    def zeichnen(self, s):
        s.fill((20, 24, 48))
        for k in range(12):                              # Blitze im Hintergrund
            x = (k * 223 + int(self.t * 60)) % W
            pygame.draw.line(s, (40, 50, 90), (x, 120), (x - 40, H), 2)
        u = min(1.0, (self.t - self.frage_t) / 0.25)
        px = int(30 + 40 * u)
        karte = pygame.Rect(0, 0, 700, 170)
        karte.center = (W / 2, 330)
        pygame.draw.rect(s, CREME, karte, border_radius=22)
        pygame.draw.rect(s, GOLD, karte, 5, border_radius=22)
        px = min(px, passender_text(self.frage, px, karte.width - 50, "fett"))
        blit_txt(s, self.frage, px, karte.center, NAVY, "fett", "center")
        kw, kf = self.knoepfe()
        for r_, t_, f, ta in ((kw, "wahr", GRUEN, "Taste ←"), (kf, "falsch", ROT, "Taste →")):
            pygame.draw.rect(s, f, r_, border_radius=18)
            pygame.draw.rect(s, WEISS, r_, 3, border_radius=18)
            blit_txt(s, t_, 44, (r_.centerx, r_.centery - 10), WEISS, "titel", "center")
            blit_txt(s, ta, 18, (r_.centerx, r_.bottom - 18), WEISS, "fett", "center")
        if self.anzeige and self.t - self.anzeige[2] < 1.0:
            blit_txt(s, self.anzeige[0], 30, (W / 2, 450), GRUEN if self.anzeige[1] else ROT, "fett", "center")
        if self.serie >= 3:
            blit_txt(s, f"Serie ×{self.serie}!", 34, (30, 110), GOLD, "titel")
        if self.ende_t is None:
            rest = max(0.0, self.DAUER - self.t)
            pygame.draw.rect(s, (40, 40, 60), (W / 2 - 200, 100, 400, 14), border_radius=7)
            pygame.draw.rect(s, GOLD, (W / 2 - 200, 100, int(400 * rest / self.DAUER), 14), border_radius=7)
        self.rahmen(s, "Wahr oder falsch? So schnell du kannst!", "Zeit um!")


class BegriffeBlitz(Minispiel):
    """Sprechweisen üben: Beschreibung lesen, schnell den richtigen Fachbegriff antippen (oder 1/2/3)."""
    TITEL = "BEGRIFFE-BLITZ"
    DAUER = 25.0

    def __init__(self, app, fertig):
        super().__init__(app, fertig)
        self.serie = 0
        self.anzeige = None
        self.neu()

    def neu(self):
        r = self.r
        welt, name, besch = r.choice(begriffe.BEGRIFFE)
        andere = [b[1] for b in begriffe.BEGRIFFE if b[0] == welt and b[1] != name and begriffe.ablenker_ok(name, b[1])]
        self.opts = [name] + r.sample(andere, 2)
        r.shuffle(self.opts)
        self.ok, self.besch, self.name = self.opts.index(name), besch, name
        self.frage_t = self.t

    def knoepfe(self):
        bw = (W - 160) // 3
        return [pygame.Rect(50 + i * (bw + 30), H - 210, bw, 120) for i in range(3)]

    def update(self, dt):
        if super().update(dt):
            return
        if self.ende_t is not None:
            return
        if self.t > self.DAUER:
            self.beenden(2.0)
            return
        wahl = None
        for ev in self.app.ein.tasten:
            if pygame.K_1 <= ev.key <= pygame.K_3:
                wahl = ev.key - pygame.K_1
        for p in self.app.ein.tipps:
            for i, r_ in enumerate(self.knoepfe()):
                if r_.collidepoint(p):
                    wahl = i
        if wahl is not None:
            richtig = wahl == self.ok
            self.anzeige = (("✓ " if richtig else "✗ richtig: ") + self.name, richtig, self.t)
            if richtig:
                self.serie += 1
                self.bits += 1 + min(4, self.serie // 3)
                self.app.klang.spiel("bit")
            else:
                self.serie = 0
                self.app.klang.spiel("falsch")
            self.neu()

    def zeichnen(self, s):
        s.fill((30, 40, 70))
        karte = pygame.Rect(W / 2 - 520, 150, 1040, 200)
        pygame.draw.rect(s, CREME, karte, border_radius=22)
        pygame.draw.rect(s, GOLD, karte, 5, border_radius=22)
        blit_txt(s, "Wie heißt das?", 22, (karte.centerx, karte.top + 16), GRAU, "fett", "midtop")
        textblock(s, self.besch, 34, karte.inflate(-60, -80).move(0, 20), NAVY, True)
        for i, (r_, o) in enumerate(zip(self.knoepfe(), self.opts)):
            pygame.draw.rect(s, (47, 111, 220), r_, border_radius=18)
            pygame.draw.rect(s, WEISS, r_, 3, border_radius=18)
            px = passender_text(o, 34, r_.width - 30, "fett")
            blit_txt(s, o, px, r_.center, WEISS, "fett", "center")
            blit_txt(s, str(i + 1), 18, (r_.left + 18, r_.top + 16), (200, 220, 255), "fett", "center")
        if self.anzeige and self.t - self.anzeige[2] < 1.2:
            blit_txt(s, self.anzeige[0], 30, (W / 2, 400), GRUEN if self.anzeige[1] else ROT, "fett", "center")
        if self.serie >= 3:
            blit_txt(s, f"Serie ×{self.serie}!", 34, (30, 110), GOLD, "titel")
        if self.ende_t is None:
            rest = max(0.0, self.DAUER - self.t)
            pygame.draw.rect(s, (40, 40, 60), (W / 2 - 200, 100, 400, 14), border_radius=7)
            pygame.draw.rect(s, GOLD, (W / 2 - 200, 100, int(400 * rest / self.DAUER), 14), border_radius=7)
        self.rahmen(s, "Welcher Fachbegriff passt? So schnell du kannst!", "Zeit um!")


class SockenSchubfach(Minispiel):
    """Schubfachprinzip zum Ausprobieren: 3·k+1 Socken in k Kisten – versuche, dass keine Kiste 4 bekommt."""
    TITEL = "SOCKEN-SCHUBFACH"

    def __init__(self, app, fertig):
        super().__init__(app, fertig)
        self.k = self.r.choice([3, 4, 5])
        self.n = 3 * self.k + 1
        self.kisten = [[] for _ in range(self.k)]
        self.farben = [self.r.choice([(230, 70, 90), (70, 140, 230), (80, 190, 100), (240, 150, 40), (170, 90, 210)])
                       for _ in range(self.n)]
        self.gelegt = 0

    def kiste(self, i):
        bw = min(220, (W - 100) // self.k - 20)
        x0 = W / 2 - self.k * (bw + 20) / 2 + 10
        return pygame.Rect(x0 + i * (bw + 20), H - 330, bw, 250)

    def update(self, dt):
        if super().update(dt):
            return
        if self.ende_t is not None:
            return
        wahl = None
        for p in self.app.ein.tipps:
            for i in range(self.k):
                if self.kiste(i).inflate(0, 200).collidepoint(p):
                    wahl = i
        for ev in self.app.ein.tasten:
            if pygame.K_1 <= ev.key < pygame.K_1 + self.k:
                wahl = ev.key - pygame.K_1
        if wahl is not None:
            self.kisten[wahl].append(self.farben[self.gelegt])
            self.gelegt += 1
            self.app.klang.spiel("plopp")
            if self.gelegt == self.n:
                voll = max(len(k) for k in self.kisten)
                self.bits = 15 if voll == 4 else 5        # gleichmäßig verteilt = bestmöglich
                self.app.klang.spiel("tor" if voll == 4 else "falsch")
                self.beenden(5.0)

    def socke(self, s, x, y, f, gr=1.0):
        pygame.draw.rect(s, f, (x - 12 * gr, y - 30 * gr, 24 * gr, 40 * gr), border_radius=6)
        pygame.draw.ellipse(s, f, (x - 12 * gr, y, 40 * gr, 22 * gr))
        pygame.draw.rect(s, WEISS, (x - 12 * gr, y - 30 * gr, 24 * gr, 8 * gr))

    def zeichnen(self, s):
        s.fill((205, 190, 225))                          # Zimmer: Tapete, Fußboden, Wäscheleine
        for x in range(0, W, 80):
            pygame.draw.line(s, (195, 178, 215), (x, 0), (x, H - 120), 20)
        pygame.draw.rect(s, (160, 115, 75), (0, H - 120, W, 120))
        for x in range(0, W, 140):
            pygame.draw.line(s, (140, 98, 62), (x, H - 120), (x, H), 3)
        pygame.draw.line(s, (90, 90, 90), (0, 160), (W, 175), 3)
        for i, k in enumerate(self.kisten):
            r_ = self.kiste(i)
            voll = len(k) >= 4
            karton = (210, 90, 80) if voll else (205, 160, 105)
            pygame.draw.rect(s, (60, 40, 30), r_.move(5, 6), border_radius=6)
            pygame.draw.rect(s, karton, r_, border_radius=6)
            pygame.draw.polygon(s, tuple(c - 30 for c in karton), [(r_.left, r_.top), (r_.left - 18, r_.top - 34), (r_.left + r_.width * 0.45, r_.top - 22), (r_.left + r_.width * 0.5, r_.top)])
            pygame.draw.polygon(s, tuple(c - 20 for c in karton), [(r_.right, r_.top), (r_.right + 18, r_.top - 34), (r_.right - r_.width * 0.45, r_.top - 22), (r_.right - r_.width * 0.5, r_.top)])
            pygame.draw.rect(s, (220, 200, 150), (r_.centerx - 14, r_.top, 28, r_.height))     # Klebeband
            pygame.draw.rect(s, (120, 85, 50), r_, 3, border_radius=6)
            for j, f in enumerate(k):
                self.socke(s, r_.left + 40 + (j % 3) * (r_.width - 80) / 2, r_.bottom - 50 - (j // 3) * 70, f, 0.9)
            blit_txt(s, f"{len(k)}", 40, (r_.centerx, r_.top - 60), ROT if voll else NAVY, "titel", "center")
            blit_txt(s, f"Taste {i + 1}", 16, (r_.centerx, r_.bottom + 16), NAVY, "fett", "center")
        rest = self.n - self.gelegt
        if rest:
            self.socke(s, W / 2, 200 + math.sin(self.t * 3) * 8, self.farben[self.gelegt], 1.4)
            blit_txt(s, f"noch {rest} Socken · {self.k} Kisten", 26, (W / 2, 125), NAVY, "fett", "center")
        if self.ende_t is not None:
            p = pygame.Rect(W / 2 - 500, 100, 1000, 150)
            pygame.draw.rect(s, CREME, p, border_radius=18)
            pygame.draw.rect(s, GOLD, p, 5, border_radius=18)
            textblock(s, f"Schubfachprinzip: {self.n} = 3·{self.k}+1 Socken in {self.k} Kisten – "
                         "mindestens eine Kiste bekommt 4 Socken, egal wie du sortierst!",
                      26, p.inflate(-40, -30), NAVY, True)
        self.rahmen(s, "Kiste antippen = Socke hinein. Schaffst du es, dass keine Kiste 4 Socken hat?", None)


class GraphZeichnen(Szene):
    """Graphen zeichnen per Klick: zwei Knoten nacheinander antippen = Kante an/aus. Dann „Prüfen“.
    Geprüft wird bis auf Isomorphie (Knotennamen egal) bzw. über Eigenschaften (Baum, Euler, Gradfolge)."""
    RUNDEN = 5

    def __init__(self, app, lid):
        super().__init__(app)
        self.lid = lid
        self.w, self.lv = level_info(lid)
        self.musik = self.w["musik"]
        self.boss = False
        self.r = neuer_zufall()
        self.herzen = self.max_herzen = app.sp.d["herzen"]
        self.fehler = self.bits = self.runde = 0
        self.ende = self.meldung = None
        self.funken = []
        self.knoepfe_fest = [Knopf((20, 20, 150, 56), "◀ Karte", lambda: app.wechsel(Karte(app)), GRAU, 22,
                                   taste=(pygame.K_ESCAPE,)),
                             Knopf((W - 290, H - 110, 250, 84), "Prüfen", self.pruefen, GRUEN, 34, taste=(pygame.K_RETURN,)),
                             Knopf((W - 290, H - 200, 250, 70), "Alles löschen", self.loeschen, GRAU, 24)]
        self.aufgaben = self.r.sample(self.AUFGABEN, self.RUNDEN)
        self.neue_aufgabe()

    @staticmethod
    def _kn(n):
        return {frozenset((i, j)) for i in range(n) for j in range(i + 1, n)}

    AUFGABEN = [
        ("Zeichne den vollständigen Graphen K₄.", "K₄: 4 Knoten, jeder mit jedem verbunden.", 4, ("iso", "K4")),
        ("Zeichne den Kreis C₅.", "Cₙ: n Knoten im Ring, jeder Knoten hat Grad 2.", 5, ("iso", "C5")),
        ("Zeichne den Weg P₄ (4 Knoten).", "Pₙ: n Knoten hintereinander, Endknoten Grad 1.", 4, ("iso", "P4")),
        ("Zeichne den vollständig bipartiten Graphen K₂,₃.", "K₂,₃: 2 + 3 Knoten, jeder links mit jedem rechts verbunden.", 5, ("iso", "K23")),
        ("Zeichne einen Baum mit 5 Knoten.", "Baum: zusammenhängend und ohne Kreis (also n − 1 Kanten).", 5, ("baum",)),
        ("Zeichne einen Graphen mit Gradfolge (3, 2, 2, 1, 0) – ein Knoten bleibt isoliert.", "Grad = Anzahl der Kanten am Knoten.", 5,
         ("grad", [3, 2, 2, 1, 0])),
        ("Zeichne einen Graphen mit Gradfolge (2, 2, 2, 2, 2, 2).", "Jeder Knoten hat genau 2 Kanten.", 6, ("grad", [2] * 6)),
        ("Zeichne einen zusammenhängenden Graphen mit 5 Knoten und 6 Kanten, der eine Eulertour hat.",
         "Eulertour ↔ zusammenhängend und alle Grade gerade.", 5, ("euler",)),
        ("Zeichne einen Stern mit 5 Knoten (K₁,₄).", "K₁,₄: ein Mittelknoten, mit allen 4 anderen verbunden.", 5, ("iso", "K14")),
        ("Zeichne einen zusammenhängenden Graphen mit 4 Knoten und genau 4 Kanten.", "Zusammenhängend: von jedem Knoten zu jedem ein Weg.", 4,
         ("zus_kanten", 4)),
    ]

    def ziel(self, name):
        if name == "K4":
            return self._kn(4)
        if name == "C5":
            return {frozenset((i, (i + 1) % 5)) for i in range(5)}
        if name == "P4":
            return {frozenset((i, i + 1)) for i in range(3)}
        if name == "K23":
            return {frozenset((i, j)) for i in (0, 1) for j in (2, 3, 4)}
        if name == "K14":
            return {frozenset((0, j)) for j in range(1, 5)}

    def neue_aufgabe(self):
        self.text, self.hilfe, self.n, self.test = self.aufgaben[self.runde]
        self.kanten = set()
        self.auswahl = None
        self.versuche = 0

    def loeschen(self):
        self.kanten = set()
        self.auswahl = None

    def pos(self, i):
        cx, cy, rr = W / 2 - 80, 470, 190
        w_ = -math.pi / 2 + 2 * math.pi * i / self.n
        return cx + math.cos(w_) * rr, cy + math.sin(w_) * rr

    def grade(self):
        return [sum(1 for k in self.kanten if i in k) for i in range(self.n)]

    def zusammen(self):
        gesehen, stapel = {0}, [0]
        while stapel:
            v = stapel.pop()
            for k in self.kanten:
                if v in k:
                    (u,) = k - {v}
                    if u not in gesehen:
                        gesehen.add(u)
                        stapel.append(u)
        return len(gesehen) == self.n

    def iso(self, ziel):
        if len(ziel) != len(self.kanten):
            return False
        for perm in itertools.permutations(range(self.n)):
            if {frozenset(perm[v] for v in k) for k in ziel} == self.kanten:
                return True
        return False

    def ok(self):
        t = self.test
        if t[0] == "iso":
            return self.iso(self.ziel(t[1]))
        if t[0] == "baum":
            return self.zusammen() and len(self.kanten) == self.n - 1
        if t[0] == "grad":
            return sorted(self.grade(), reverse=True) == sorted(t[1], reverse=True)
        if t[0] == "euler":
            return self.zusammen() and all(g % 2 == 0 for g in self.grade()) and len(self.kanten) == 6
        if t[0] == "zus_kanten":
            return self.zusammen() and len(self.kanten) == t[1]

    def pruefen(self):
        if self.meldung or self.ende:
            return
        self.versuche += 1
        if self.ok():
            self.bits += 15 - 4 * min(2, self.versuche - 1)
            self.app.klang.spiel("tor")
            self.app.sp.antwort("G1_grad", True)
            for _ in range(60):
                w_ = self.r.uniform(0, 2 * math.pi)
                self.funken.append([W / 2, H / 2, math.cos(w_) * 320, math.sin(w_) * 320 - 200, 1.0,
                                    self.r.choice([GOLD, GRUEN, WEISS])])
            self.runde += 1
            if self.runde >= self.RUNDEN:
                self.ende = (True, self.t + 1.8)
            else:
                self.meldung = (self.t + 1.4, "Richtig gezeichnet!", GRUEN)
            return
        self.app.klang.spiel("falsch")
        self.meldung = (self.t + 1.4, "Passt noch nicht – schau auf die Grade!", ROT)
        if self.versuche % 2 == 0:
            self.fehler += 1
            self.herzen -= 1
            if self.herzen <= 0:
                self.ende = (False, self.t + 2.0)

    def update(self, dt):
        super().update(dt)
        e = self.app.ein
        for f in self.funken:
            f[0] += f[2] * dt; f[1] += f[3] * dt; f[3] += 400 * dt; f[4] -= dt
        self.funken = [f for f in self.funken if f[4] > 0]
        if self.ende is not None:
            if self.t > self.ende[1]:
                self.app.wechsel(Ergebnis(self.app, self, self.ende[0]))
            return
        if self.meldung:
            if self.t > self.meldung[0]:
                gruen = self.meldung[2] == GRUEN
                self.meldung = None
                if gruen:
                    self.neue_aufgabe()
            return
        knoepfe_pruefen(self.knoepfe_fest, e, self.app.klang)
        for p in e.tipps:
            for i in range(self.n):
                x, y = self.pos(i)
                if math.hypot(p[0] - x, p[1] - y) < 45:
                    if self.auswahl is None:
                        self.auswahl = i
                    elif self.auswahl == i:
                        self.auswahl = None
                    else:
                        k = frozenset((self.auswahl, i))
                        self.kanten ^= {k}
                        self.auswahl = None
                    self.app.klang.spiel("klick")
                    break

    def zeichnen(self, s):
        himmel(s, self.w["farbe"], self.t * 20)
        g = self.grade()
        for k in self.kanten:
            a, b = (self.pos(i) for i in k)
            pygame.draw.line(s, NAVY, a, b, 6)
        if self.auswahl is not None:
            x, y = self.pos(self.auswahl)
            m = self.app.ein.maus if hasattr(self.app.ein, "maus") else None
            pygame.draw.circle(s, GOLD, (int(x), int(y)), 44, 5)
        for i in range(self.n):
            x, y = self.pos(i)
            pygame.draw.circle(s, (47, 111, 220) if i != self.auswahl else GOLD, (int(x), int(y)), 32)
            pygame.draw.circle(s, WEISS, (int(x), int(y)), 32, 4)
            blit_txt(s, chr(97 + i), 30, (x, y), WEISS, "titel", "center")
            blit_txt(s, f"Grad {g[i]}", 18, (x, y + 48), NAVY, "fett", "center")
        for f in self.funken:
            pygame.draw.circle(s, f[5], (int(f[0]), int(f[1])), 4)
        p = pygame.Rect(190, 14, W - 380, 200)
        pygame.draw.rect(s, CREME, p, border_radius=18)
        pygame.draw.rect(s, self.w["farbe"], p, 5, border_radius=18)
        blit_txt(s, f"GRAPHEN ZEICHNEN · Aufgabe {min(self.runde + 1, self.RUNDEN)}/{self.RUNDEN}", 20,
                 (p.left + 24, p.top + 12), GRAU, "fett")
        if self.meldung:
            blit_txt(s, self.meldung[1], 40, p.center, self.meldung[2], "titel", "center")
        else:
            y = p.top + 42 + textblock(s, self.text, 30, pygame.Rect(p.left + 30, p.top + 42, p.width - 60, 100), NAVY, True)
            textblock(s, self.hilfe, 22, pygame.Rect(p.left + 30, y + 6, p.width - 60, 60), (47, 111, 220), True)
        blit_txt(s, "Zwei Knoten antippen = Kante an/aus", 20, (30, H - 40), NAVY, "fett")
        for i in range(self.max_herzen):
            herz(s, (W - 160 + (i % 5) * 32, 40 + (i // 5) * 34), i < self.herzen)
        bits_pille(s, self.bits)
        if self.ende:
            blit_txt(s, "ALLE GRAPHEN GEZEICHNET!" if self.ende[0] else "Keine Herzen mehr …", 64, (W // 2, H // 2),
                     GOLD if self.ende[0] else ROT, "titel", "center")
        for k in self.knoepfe_fest:
            k.zeichnen(s, self.app.ein)


class Ergebnis(Szene):
    def __init__(self, app, level, geschafft):
        super().__init__(app)
        sp = app.sp
        self.level, self.geschafft = level, geschafft
        self.musik = level.musik
        self.neu = []
        lid = level.lid
        if geschafft:
            self.sterne = 3 if level.fehler == 0 else 2 if level.fehler <= 2 else 1
            bonus = 20 * self.sterne + (60 if level.boss else 0)
            self.bits = level.bits * (2 if getattr(level, "booster", False) else 1) + bonus
            if getattr(level, "booster", False):
                self.neu.append("Bit-Booster: gesammelte Bits doppelt!")
            alt = sp.d["sterne"].get(lid, 0)
            sp.d["sterne"][lid] = max(alt, self.sterne)
            if lid != "TUT" and not level.boss:
                alt_karte = sp.d["karten"].get(lid)
                neu_karte = "holo" if self.sterne == 3 else "normal"
                if alt_karte is None or (alt_karte == "normal" and neu_karte == "holo"):
                    sp.d["karten"][lid] = neu_karte
                    self.neu.append("Neue Sammelkarte!" if neu_karte == "normal" else "Holo-Sammelkarte freigeschaltet!")
            if self.sterne == 3 and sp.abzeichen(f"Fehlerfrei: {level.lv[1]}"):
                self.neu.append("Abzeichen: Fehlerfrei!")
            if level.boss and level.w["id"] not in sp.d["urkunden"]:
                sp.d["urkunden"][level.w["id"]] = time.strftime("%d.%m.%Y")
                self.neu.append(f"Urkunde: {level.w['name']} gemeistert!")
            if level.boss and sp.abzeichen(f"Boss besiegt: {level.w['name']}"):
                self.neu.append(f"Abzeichen: {level.w['name']}-Boss besiegt!")
                sp.d["joker"] += 1
                self.neu.append("Belohnung: +1 Joker")
            if spiel_geschafft(sp) and "gesamtsieg" not in sp.d["urkunden"]:
                sp.d["urkunden"]["gesamtsieg"] = time.strftime("%d.%m.%Y")
                sp.abzeichen("Spiel geschafft!")
                self.neu.append("DU HAST ES GESCHAFFT! Große Abschluss-Urkunde freigeschaltet!")
                self.finale = True
        else:
            self.sterne = 0
            self.bits = level.bits // 2
        sp.d["bits"] += self.bits
        sp.d["zuletzt"] = lid
        sp.sichern()
        weiter = self.naechstes(lid) if geschafft else lid
        if lid == "TUT":
            sp.d["tutorial"] = True
            sp.sichern()
            weiter = "L0" if geschafft else "TUT"
        self.knoepfe = [Knopf((W // 2 - 380, H - 140, 360, 80), "Zur Karte", lambda: app.wechsel(Karte(app)), GRAU, 30,
                              taste=(pygame.K_ESCAPE,))]
        if getattr(self, "finale", False):
            self.knoepfe.append(Knopf((W // 2 + 20, H - 140, 360, 80), "Zur Siegerehrung!", lambda: app.wechsel(Finale(app)),
                                      GOLD, 30, taste=(pygame.K_RETURN, pygame.K_SPACE)))
        elif weiter:
            self.knoepfe.append(Knopf((W // 2 + 20, H - 140, 360, 80), "Nächstes Level" if geschafft else "Nochmal",
                                      lambda: app.wechsel(Merkzettel(app, weiter)), GRUEN, 30,
                                      taste=(pygame.K_RETURN, pygame.K_SPACE)))

    def naechstes(self, lid):
        for w in welten.WELTEN:
            ids = [l[0] for l in w["level"]] + ["BOSS_" + w["id"]]
            if lid in ids:
                i = ids.index(lid)
                return ids[i + 1] if i + 1 < len(ids) else None
        return None

    def update(self, dt):
        super().update(dt)
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)

    def zeichnen(self, s):
        himmel(s, self.level.w["farbe"], self.t * 30)
        if self.geschafft:
            blit_txt(s, "Level geschafft!", 64, (W // 2, 50), schrift_farbe(), "titel", "midtop")
            sterne_zeichnen(s, (W // 2, 190), min(self.sterne, int(self.t * 3)), 40)
            s.blit(anim(jubel_anim()).bild(self.t, 230, 10), (80, H - 330))
            wer = mentor_jetzt(self.app, self.level.w["id"])
            mentor_zeichnen(s, wer, "Stark! Weiter so!", (W - 30, H - 160), self.t, jubeln=True)
        else:
            blit_txt(s, "Keine Herzen mehr …", 60, (W // 2, 50), schrift_farbe(), "titel", "midtop")
            blit_txt(s, "Lies den Merkzettel und versuch es nochmal!", 30, (W // 2, 150), schrift_farbe(), "text", "midtop")
            s.blit(anim("traurig").bild(0, 230), (80, H - 330))
            wer = mentor_jetzt(self.app, self.level.w["id"])
            mentor_zeichnen(s, wer, MENTOR_TROST[wer], (W - 30, H - 160), self.t)
        blit_txt(s, f"+{self.bits} Bits   (gesamt {self.app.sp.d['bits']})", 36, (W // 2, 260), schrift_farbe(), "fett", "midtop")
        y = 320
        for n in self.neu:
            blit_txt(s, n, 32, (W // 2, y), (138, 79, 209), "fett", "midtop")
            y += 46
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


class Quiz(Szene):
    """Ohne Jump & Run: Training (10 Aufgaben, schwächste Typen) Klausur-Sprint (Endlevel, ≥ 80 %), Bonus-Modi."""

    def __init__(self, app, art):
        super().__init__(app)
        self.art = art
        self.musik = "quiz"
        self.r = neuer_zufall()
        self.n = {"training": 10, "pruefung": 18, "bossrush": 15}.get(art, 10 ** 6)
        self.fehler = 0
        self.rekord = False
        self.uhr = 60.0 if art == "speed" else None
        self.uhr_start = None
        self.nr = 0
        self.richtig = 0
        self.ende = False
        sp = app.sp
        if art in ("training", "speed", "endlos"):
            self.gids = aufgaben.im_spiel()
        else:
            self.gids = [g for g in aufgaben.im_spiel() if aufgaben.GEN[g][1] >= 2]
            self.plan = []
            for w in welten.WELTEN:                     # aus jeder Welt 4 Aufgaben
                gs = [g for g in welten.boss_gids(w) if g in self.gids]
                self.plan += self.r.sample(gs, min(4, len(gs)))
            self.r.shuffle(self.plan)
        if art == "pruefung":                           # Klausur-Sprint: Aufbau wie die echte Klausur
            self.plan, self.teil = [], []
            for k, w in enumerate(welten.WELTEN):
                gs = [g for g in welten.boss_gids(w) if g in aufgaben.GEN]
                for j, g in enumerate(self.r.sample(gs, min(3, len(gs)))):
                    self.plan.append(g)
                    self.teil.append((k, w["name"], "abc"[j]))
            self.n = len(self.plan)
            self.punkte = {}                             # Klausuraufgabe → [richtig, gesamt]
        self.knoepfe = [Knopf((20, 20, 150, 60), "◀ Menü", lambda: app.wechsel(Titel(app)), GRAU, 24,
                              taste=(pygame.K_ESCAPE,))]
        self.gestartet = False
        self.intro = art == "pruefung"
        if self.intro:
            self.los = Knopf((W // 2 - 200, H - 150, 400, 84), "Sprint starten", self.starten, GRUEN, 32,
                             taste=(pygame.K_RETURN, pygame.K_SPACE))
            self.knoepfe.append(self.los)

    def starten(self):
        self.intro = False
        self.knoepfe.remove(self.los)
        self.gestartet = False

    def naechste(self):
        if self.nr >= self.n:
            return self.abschluss()
        self.nr += 1
        sp = self.app.sp
        if self.art in ("training", "speed"):
            gid = gid_wahl(sp, self.gids, self.r, zufall=0.1)
        elif self.art == "endlos":                      # Stufe steigt alle 4 Aufgaben
            st = min(3, 1 + (self.nr - 1) // 4)
            gid = self.r.choice([g for g in self.gids if aufgaben.GEN[g][1] <= st])
        else:
            gid = self.plan[(self.nr - 1) % len(self.plan)]
        a = aufgaben.erzeuge(gid, self.r)
        name = {"training": "Training", "pruefung": "Klausur-Sprint", "bossrush": "Boss-Rush",
                "speed": "Speedrun", "endlos": "Endlos"}[self.art]
        titel = f"{name} {self.nr}" + (f"/{self.n}" if self.n < 10 ** 6 else "")
        if self.art == "pruefung":
            k, thema, buchst = self.teil[self.nr - 1]
            titel = f"Klausur-Sprint {self.nr}/{self.n} · Aufgabe {k + 1} ({buchst}) {thema}"
        if self.uhr is not None:
            titel += f" · noch {max(0, int(self.uhr))} s"
        if self.art == "endlos":
            titel += f" · Fehler {self.fehler}/3"
        self.app.ueberlagern(Aufgabe(self.app, a, self.beantwortet, NAVY, titel,
                                     streng=self.art in ("pruefung", "bossrush"), abbruch=self.abbrechen))

    def abbrechen(self):
        self.app.overlay.clear()
        self.abgebrochen = True
        self.n = max(1, self.nr - 1) if self.n < 10 ** 6 else self.n
        self.abschluss()

    def beantwortet(self, ok, tempo=0):
        self.richtig += ok
        if self.art == "pruefung":
            pk = self.punkte.setdefault(self.teil[self.nr - 1][0], [0, 0])
            pk[0] += ok
            pk[1] += 1
        self.fehler += not ok
        self.tempo = getattr(self, "tempo", 0) + tempo
        if self.uhr is not None:
            self.uhr = 60.0 - (self.app.uhrzeit - self.uhr_start)
        if (self.art == "endlos" and self.fehler >= 3) or (self.uhr is not None and self.uhr <= 0):
            return self.abschluss()
        self.naechste()

    def abschluss(self):
        sp = self.app.sp
        self.ende = True
        self.quote = self.richtig / self.n
        self.bits = self.richtig * (5 if self.art in ("training", "speed", "endlos") else 10) + getattr(self, "tempo", 0)
        sp.d["bits"] += self.bits
        if self.art in ("speed", "endlos", "bossrush"):
            alt = sp.d["rekorde"].get(self.art)
            self.rekord = alt is None or self.richtig > alt
            if self.rekord:
                sp.d["rekorde"][self.art] = self.richtig
        if self.art == "pruefung":
            self.bestanden = self.quote >= 0.8 and not getattr(self, "abgebrochen", False)
            if self.bestanden:
                sp.d["pruefung"] = time.strftime("%d.%m.%Y")
                sp.d["urkunden"].setdefault("klausurbereit", sp.d["pruefung"])
                sp.abzeichen("Klausurbereit!")
        sp.sichern()
        self.knoepfe.append(Knopf((W // 2 - 180, H - 140, 360, 80), "Nochmal", lambda: self.app.wechsel(Quiz(self.app, self.art)),
                                  GRUEN, 30, taste=(pygame.K_RETURN,)))

    def update(self, dt):
        super().update(dt)
        if self.intro:
            knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)
            return
        if not self.gestartet:                 # erst nach app.wechsel(), das die Overlays leert
            self.gestartet = True
            self.uhr_start = self.app.uhrzeit
            self.naechste()
            return
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)

    def zeichnen(self, s):
        himmel(s, NAVY, self.t * 30)
        if self.intro:
            r = pygame.Rect(W // 2 - 520, 60, 1040, H - 230)
            pygame.draw.rect(s, CREME, r, border_radius=20)
            blit_txt(s, "Klausur-Sprint", 54, (W // 2, r.top + 24), NAVY, "titel", "midtop")
            textblock(s, "Einmal quer durch den Stoff einer Klausur – in wenigen Minuten: Logik, Mengen, Relationen, "
                         "Beweise, Graphen und Algebra, jeweils mit Teilaufgaben (a), (b), (c).", 28,
                      pygame.Rect(r.left + 50, r.top + 105, r.width - 100, 120))
            warn = pygame.Rect(r.left + 40, r.top + 235, r.width - 80, 200)
            pygame.draw.rect(s, (255, 236, 200), warn, border_radius=14)
            pygame.draw.rect(s, GOLD, warn, 4, border_radius=14)
            textblock(s, "Achtung: So sieht die echte Klausur NICHT aus! Die Klausur schreibst du auf Papier – "
                         "ohne Antwortauswahl. Dort stellst du selbst Formeln auf, gibst Mengen an, schreibst "
                         "Begründungen und Beweise auf und zeigst Rechenwege. Der Sprint prüft nur, ob du die "
                         "Themen schnell wiedererkennst.", 26, pygame.Rect(warn.left + 24, warn.top + 18, warn.width - 48, 180))
            for k in self.knoepfe:
                k.zeichnen(s, self.app.ein)
            return
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)
        if not self.ende:
            return
        if self.art != "pruefung" or not self.bestanden:   # dunkle Tafel: weiße Schrift lesbar
            tafel = pygame.Surface((W - 80, 400), pygame.SRCALPHA)
            pygame.draw.rect(tafel, (20, 28, 60, 215), tafel.get_rect(), border_radius=22)
            s.blit(tafel, (40, 110))
        else:
            tafel = pygame.Surface((W - 80, 150), pygame.SRCALPHA)
            pygame.draw.rect(tafel, (20, 28, 60, 215), tafel.get_rect(), border_radius=22)
            s.blit(tafel, (40, 410))
        if self.art == "pruefung":
            y = 424 if self.bestanden else 300
            for k, w in enumerate(welten.WELTEN):          # Auswertung pro Klausuraufgabe
                ri, ge = self.punkte.get(k, [0, 0])
                if not ge:
                    continue
                x = W // 2 - 3 * 190 + k * 190
                blit_txt(s, f"A{k + 1} {w['name']}", 22, (x + 95, y), WEISS, "fett", "midtop")
                blit_txt(s, f"{ri}/{ge}", 34, (x + 95, y + 30), GRUEN if ri == ge else GOLD if ri else ROT, "titel", "midtop")
            blit_txt(s, "Die echte Klausur löst du auf Papier – übe dafür die Übungsblätter und alten Klausuren!",
                     22, (W // 2, y + 90), (255, 225, 160), "fett", "midtop")
            if self.bestanden:
                r = pygame.Rect(W // 2 - 440, 20, 880, 370)
                pygame.draw.rect(s, CREME, r, border_radius=20)
                pygame.draw.rect(s, GOLD, r, 10, border_radius=20)
                blit_txt(s, "ZERTIFIKAT", 50, (W // 2, r.top + 24), GOLD, "titel", "midtop")
                blit_txt(s, "Klausur-Sprint geschafft: Diskrete Strukturen", 34, (W // 2, r.top + 95), NAVY, "titel", "midtop")
                blit_txt(s, f"{self.richtig} von {self.n} Aufgaben richtig ({round(self.quote * 100)} %)", 28,
                         (W // 2 + 60, r.top + 165), NAVY, "fett", "midtop")
                blit_txt(s, f"Bestanden am {self.app.sp.d['pruefung']}", 26, (W // 2 + 60, r.top + 215), NAVY, "text", "midtop")
                blit_txt(s, f"Klausur-Bereitschaft gesamt: {round(self.app.sp.bereitschaft() * 100)} %", 24,
                         (W // 2 + 60, r.top + 262), GRAU, "text", "midtop")
                fig = anim("jubeln").bild(self.t, 170, 10)
                s.blit(fig, fig.get_rect(bottomleft=(r.left + 20, r.bottom - 12)))
            else:
                blit_txt(s, f"{self.richtig} von {self.n} richtig ({round(self.quote * 100)} %)", 48, (W // 2, 140),
                         WEISS, "titel", "midtop")
                blit_txt(s, "Zum Bestehen brauchst du 80 %. Trainiere deine Schwächen und versuch es nochmal!", 28,
                         (W // 2, 230), WEISS, "text", "midtop")
        elif self.art in ("speed", "endlos", "bossrush"):
            name = {"speed": "Speedrun", "endlos": "Endlos-Modus", "bossrush": "Boss-Rush"}[self.art]
            blit_txt(s, f"{name}: {self.richtig} richtig", 52, (W // 2, 140), WEISS, "titel", "midtop")
            blit_txt(s, ("Neuer Rekord! " if self.rekord else f"Rekord: {self.app.sp.d['rekorde'][self.art]} · ") +
                     f"+{self.bits} Bits", 32, (W // 2, 230), GOLD if self.rekord else WEISS, "fett", "midtop")
        else:
            blit_txt(s, f"Training: {self.richtig} von {self.n} richtig", 52, (W // 2, 140), WEISS, "titel", "midtop")
            blit_txt(s, f"+{self.bits} Bits · Klausur-Bereitschaft {round(self.app.sp.bereitschaft() * 100)} %", 32,
                     (W // 2, 230), WEISS, "fett", "midtop")


def begleiter_liste(sp):
    """Aktive Begleiter (Liste); alte Spielstände hatten nur sp.d["sidekick"]."""
    if "begleiter" not in sp.d:
        sp.d["begleiter"] = [sp.d["sidekick"]] if sp.d.get("sidekick") else []
    return list(sp.d["begleiter"])[:sp.d.get("plaetze", 1)]


def bits_pille(s, bits):
    """Bits-Anzeige rechts oben auf dunkler Pille – auf hellem wie dunklem Hintergrund lesbar."""
    bild = font(22, "fett").render(f"Bits: {bits}", True, WEISS)
    r = bild.get_rect(topright=(W - 30, 100)).inflate(20, 8)
    pygame.draw.rect(s, (20, 28, 60), r, border_radius=12)
    s.blit(bild, bild.get_rect(center=r.center))


_POKAL = None


def pokal_bilder():
    global _POKAL
    if _POKAL is None:
        try:
            st = pygame.image.load(A("fig", "pokal_3d.png")).convert_alpha()
            b = st.get_height() * 260 // 340
            _POKAL = [st.subsurface((i * b, 0, b, st.get_height())).copy() for i in range(st.get_width() // b)]
        except Exception:
            _POKAL = []
    return _POKAL


def pokal_zeichnen(s, mitte, t, groesse=1.0):
    """Goldener Pokal, echt in 3D gerendert (pokal_3d.py: 36 Bilder einer Drehung), mit Glanz-Funkeln."""
    cx, cy = mitte
    k = groesse
    bilder = pokal_bilder()
    if bilder:
        im = bilder[int(t * 9) % len(bilder)]                # 9 Bilder/s → eine Umdrehung in 4 s
        im = pygame.transform.smoothscale(im, (max(2, int(im.get_width() * 1.15 * k)), max(2, int(im.get_height() * 1.15 * k))))
    else:                                                # Ersatz: altes Bild, Drehung nur angedeutet
        dreh = abs(math.cos(t * 1.2)) * 0.8 + 0.2
        im = anim("pokal").bild(0, max(10, int(340 * k)), 1)
        im = pygame.transform.smoothscale(im, (max(2, int(im.get_width() * dreh)), im.get_height()))
    r_ = im.get_rect(midbottom=(cx, cy + 180 * k))
    s.blit(im, r_)
    for i in range(3):                                   # Funkeln auf dem Kelch
        ph = (t * 1.3 + i * 0.37) % 1.0
        if ph < 0.25:
            a_ = math.sin(ph / 0.25 * math.pi)
            fx = cx + (-0.25 + 0.25 * i) * r_.width
            fy = r_.top + (0.15 + 0.08 * i) * r_.height
            for w_ in (0, math.pi / 2):
                pygame.draw.line(s, (255, 255, 230), (fx - math.cos(w_) * 18 * k * a_, fy - math.sin(w_) * 18 * k * a_),
                                 (fx + math.cos(w_) * 18 * k * a_, fy + math.sin(w_) * 18 * k * a_), max(1, int(3 * k)))


class Finale(Szene):
    """Siegerehrung nach dem Spielziel: LEMMAs Rede, Pokal, Kino-Abspann mit Pannen, ∎ – und eine Szene nach dem Abspann."""
    REDE = ["Herzlichen Glückwunsch – Spiel geschafft!", "Du hast alle Level und alle Bosse geschafft.", "Aber ganz ehrlich:",
            "Bereit für die Klausur ist man nie.", "Also: nicht aufhören mit dem Vorbereiten!"]
    LISTE = ["Übungsblätter nochmal anschauen", "alte Klausuren rechnen", "neue Klausuren ausdenken – und rechnen",
             "Skript lesen. Nochmal.", "Definitionen auswendig, Beweise verstehen", "Lerngruppe gründen",
             "Fragen in der Übung stellen", "Wahrheitstafeln zum Frühstück", "Induktion vor dem Einschlafen",
             "Mengen im Traum vereinigen", "Graphen auf Servietten zeichnen", "der Katze De Morgan erklären",
             "Kaffee kochen (∀p ∈ Pausen: p → Kaffee)", "… und schlafen nicht vergessen!"]
    OUTTAKES = [   # (Pose, Aufgabe, Reaktion, Person, Einwurf, zweite Person, zweiter Einwurf)
                ("stolpern", "Fülle die Wahrheitstafel mit 20 Variablen aus.", "Das sind 1 048 576 Zeilen?!",
                 "sam", "Ich hab schon 12 Zeilen! … Von 1 048 576.", "kim", "Ich sing sie dir vor. Dauert nur ein paar Wochen."),
                ("kopfrauchen", "Zeichne den vollständigen Graphen K₁₀₀.", "4950 Kanten … ich brauch ein größeres Blatt!",
                 "lea", "Ohne abzusetzen? Gib mir drei Wochen.", "kofi", "Jeder Knoten hat Grad 99. Viel Spaß beim Zählen!"),
                ("tafel", "Nenne eine Teilmenge von ∅ mit 3 Elementen.", "… Kann ich nach Hause?",
                 "ben", "Die Aufgabe ist doof. Wer hat die geschrieben?!", "mei", "Die leere Menge hat genau eine Teilmenge: sich selbst."),
                ("jubeln", "Beweise: Jede natürliche Zahl ist gerade.", "Für 2 stimmt es. Also immer!",
                 "elif", "Da ist eine Lücke. So groß wie der ganze Beweis.", "mia", "Gegenbeispiel: 1."),
                ("tafel", "Zeichne einen Baum, der einen Kreis enthält.", "Fertig! … Ist das noch ein Baum?",
                 "robin", "Das ist kein Baum. Das ist ein Kranz!", "alex", "Ich zeichne morgen einen ohne Kreis. Ganz bestimmt.")]
    # Drehset (assets/hg/set_<name>.jpg) und was vom Filmteam ins Bild ragt; Kamera und Tonangel sieht man nicht immer
    SETS = [("buero", ""), ("atelier", "kamera"), ("hoersaal", "mikro"), ("buehne", ""), ("wald", "kamera")]
    T_POKAL, T_OUTTAKES = 19.0, 31.0
    T_ABSPANN = 31.0 + 5 * 9.0                      # vorläufig; plan_bauen() rechnet mit den echten Längen
    ABSPANN = [("titel", "THE DROID EXAMINER"), ("klein", "Gamified Exam Training in Diskrete Strukturen"), ("", ""),
               ("rolle", "Idee, Regie, Aufgaben & Mathematik"), ("name", "David Sabel"), ("klein", "davidsabel.de"), ("", ""),
               ("kopf", "BESETZUNG"),
               ("paar", "LEMMA|als sich selbst"), ("paar", "Turi|die Turingmaschine"),
               ("paar", "Busy Beaver|immer beschäftigt"), ("paar", "Ben, Mia, Kim, Sam, Kofi|eine Lerngruppe"), ("paar", "Lea, Alex, Elif, Robin, Mei|noch eine Lerngruppe"),
               ("paar", "Byte, Scout, Pixel|Begleiter"), ("paar", "die Terminal-Katze|schläft auf Terminals"),
               ("paar", "Verwirrung 1 bis n|die Glitch-Bugs"), ("paar", "die Socken|Schubfach-Statisten"),
               ("paar", "∅|die leere Menge (sie war immer dabei)"), ("", ""),
               ("kopf", "MIT HILFE VON KÜNSTLICHER INTELLIGENZ"),
               ("paar", "Code, Texte, Aufgaben|Claude (Anthropic)"), ("paar", "LEMMA, Lerngruppe & Figuren|ChatGPT über ki.hs-rm.de"),
               ("paar", "Hintergründe|FLUX.1 [dev] (Bild-KI)"), ("paar", "Pokal|in Python gerendert (eigener Raytracer)"), ("paar", "Songs und Musik|ACE-Step (Musik-KI)"), ("paar", "Stimmen & Lachen|Chatterbox & Piper (Sprach-KI)"), ("paar", "Stimmdaten|Thorsten-Voice (CC0), M-AILABS, VCTK (CC BY 4.0), LibriVox"), ("paar", "Aufgaben geprüft mit|Lean 4 & Mathlib (Beweisassistent)"), ("paar", "Löwengebrüll im Vorspann|Sound Effect by P F from Pixabay"), ("paar", "Abgesetzte Prompts|geschätzt weit über 1000"),
               ("klein", "Über die Anzahl der verbrauchten Token wurde Stillschweigen vereinbart."), ("", ""),
               ("kopf", "DREHORTE"), ("klein", "Gedreht an Originalschauplätzen: ℕ, ℤ, ℚ, ℝ und ∅"),
               ("klein", "Außenaufnahmen: Königsberg (alle Brücken genau einmal überquert)"), ("", ""),
               ("kopf", "CATERING"), ("klein", "Kaffee – denn ∀ Pausen: Pause → Kaffee"), ("", ""),
               ("kopf", "PANNEN BEIM DREH"), ("panne", "stolpern|LEMMA fällt zum 37. Mal in dieselbe Lücke"),
               ("panne", "katze|Die Katze schläft während ihres Auftritts ein"),
               ("klein", "Alle Aufgaben aus den Outtakes sind unlösbar. Bitte nicht nachmachen."), ("", ""),
               ("klein", "Kein Bug wurde bei den Dreharbeiten verletzt."), ("winzig", "… die meisten."), ("", ""),
               ("klein", "Die Handlung ist frei erfunden."),
               ("klein", "Ähnlichkeiten mit echten Klausuraufgaben sind beabsichtigt."), ("", ""),
               ("kopf", "UND IN DER HAUPTROLLE"), ("spieler", ""), ("", ""), ("", ""), ("ende", "∎")]
    ZEILE = 64
    TEMPO_SCROLL = 62

    def __init__(self, app, danach=None):
        super().__init__(app)
        self.musik = "sieg_pokal"                        # läuft von der Rede bis zum Pokal durch
        self.danach = danach or (lambda: app.wechsel(Titel(app)))
        self.name = app.sp.d.get("name") or "DU!"
        self.r = random.Random(3)
        self.konfetti = []
        self.hoehe = len(self.ABSPANN) * self.ZEILE
        self.plan_bauen()
        self.t_ende_abspann = self.T_ABSPANN + (self.hoehe + H * 0.5) / self.TEMPO_SCROLL
        self.t_nach = self.t_ende_abspann + 6.0          # Stille, dann die Szene nach dem Abspann
        self.dauer = self.t_nach + 18.0
        self.fertig = False

    def ende(self):
        if not self.fertig:
            self.fertig = True
            self.danach()

    def plan_bauen(self):
        """Zeitplan der Outtakes nach der Länge der Sprachaufnahmen (sprache_bauen.py): Aufgabe, Reaktion, Einwurf, Lachen."""
        try:
            with open(A("sfx", "outtakes_en.json" if sprache.AN[0] else "outtakes.json")) as f:
                laengen = json.load(f)
        except Exception:
            laengen = []
        self.plan, start = [], 0.0
        for i, (_fig, aufgabe, reaktion, _wer, einwurf, _wer2, einwurf2) in enumerate(self.OUTTAKES):
            da, dr, de, df = laengen[i] if i < len(laengen) and len(laengen[i]) == 4 else \
                [len(x) / 13 for x in (aufgabe, reaktion, einwurf, einwurf2)]
            p = {"start": start, "a": self.KLAPPE_WEG + 0.15}
            p["r"] = p["a"] + da + 0.5
            p["e"] = p["r"] + dr + 0.6
            p["f"] = p["e"] + de + 0.4
            p["l"] = p["f"] + df + 0.5
            p["ende"] = p["l"] + 1.8
            self.plan.append(p)
            start += p["ende"] + 0.8                     # danach kurz Schwarzfilm
        self.T_ABSPANN = self.T_OUTTAKES + start
        self.gesprochen = set()

    def sprechen(self):
        """Stimmen der Outtakes (und der Szene nach dem Abspann) zur passenden Zeit abspielen (je Teil einmal)."""
        n = self.t - getattr(self, "t_nach", 1e9)
        for name, ab in (("nach_turi", 2.9), ("nach_biber", 11.4)):
            if ab <= n < ab + 0.5 and name not in self.gesprochen:
                self.gesprochen.add(name)
                self.app.klang.stimme(name)
        u = self.t - self.T_OUTTAKES
        if not 0 <= u < self.T_ABSPANN - self.T_OUTTAKES:
            return
        for i, p in enumerate(self.plan):
            if p["start"] + self.KLAPPE_ZU - 0.02 <= u < p["start"] + self.KLAPPE_ZU + 0.3 and (i, "k") not in self.gesprochen:
                self.gesprochen.add((i, "k"))
                self.app.klang.stimme("klappe")
            for teil in ("a", "r", "e", "f"):
                if p["start"] + p[teil] <= u < p["start"] + p[teil] + 0.5 and (i, teil) not in self.gesprochen:
                    self.gesprochen.add((i, teil))
                    self.app.klang.stimme(f"ot_{i}_{teil}")
            if p["start"] + p["l"] <= u < p["start"] + p["l"] + 0.5 and (i, "l") not in self.gesprochen:
                self.gesprochen.add((i, "l"))
                self.app.klang.stimme("ot_lachen")

    def update(self, dt):
        super().update(dt)
        self.sprechen()
        e = self.app.ein
        if any(ev.key == pygame.K_ESCAPE for ev in e.tasten):
            self.ende()
            return
        if (e.tipps or e.tasten) and self.t > 0.5:      # Klick springt zum nächsten Abschnitt
            for grenze in (self.T_POKAL, self.T_OUTTAKES, self.T_ABSPANN, self.t_ende_abspann, self.t_nach):
                if self.t < grenze - 0.5:
                    self.t = grenze
                    break
        t = self.t                                       # eigene Musik je Abschnitt; Outtakes nur mit Stimmen
        self.musik = "sieg_pokal" if t < self.T_OUTTAKES else \
            None if t < self.T_ABSPANN or t > self.t_ende_abspann else "abspann"
        if self.musik != getattr(self, "musik_alt", "sieg_pokal"):   # Wechsel mitten in der Szene an den Klang geben
            self.musik_alt = self.musik
            self.app.klang.musik(self.musik)
        if self.T_POKAL + 2 < self.t < self.T_OUTTAKES and self.r.random() < 0.7:
            self.konfetti.append([self.r.uniform(0, W), -10, self.r.uniform(-40, 40), self.r.uniform(120, 260),
                                  self.r.choice([GOLD, ROT, (80, 180, 255), GRUEN, (200, 100, 220)]), self.r.uniform(0, 6)])
        for k in self.konfetti:
            k[0] += k[2] * dt
            k[1] += k[3] * dt
            k[5] += dt * 5
        self.konfetti = [k for k in self.konfetti if k[1] < H + 20]
        if self.t > self.dauer:
            self.ende()

    def zeichnen(self, s):
        t = self.t
        if t < self.T_POKAL:
            self.rede(s, t)
        elif t < self.T_OUTTAKES:
            self.pokal(s, t - self.T_POKAL)
        elif t < self.T_ABSPANN:
            self.outtake(s, t - self.T_OUTTAKES)
        elif t < self.t_ende_abspann:
            self.abspann(s, t - self.T_ABSPANN)
        elif t < self.t_nach:
            s.fill((0, 0, 0))
        else:
            self.nachspann(s, t - self.t_nach)

    def rede(self, s, t):
        himmel(s, (190, 140, 20), t * 20)
        fig = anim("winken" if t < 6 else "denken").bild(t, 260, 8)
        s.blit(fig, fig.get_rect(midbottom=(190, H - 40)))
        tafel = pygame.Rect(400, 40, W - 460, 275)           # helle Tafel hinter der Rede: gut lesbar
        pygame.draw.rect(s, CREME, tafel, border_radius=16)
        pygame.draw.rect(s, (190, 140, 20), tafel, 4, border_radius=16)
        y = 60
        for i, z in enumerate(self.REDE):
            if t > i * 1.4:
                blit_txt(s, z, passender_text(z, 32 if i == 0 else 28, tafel.width - 40, "titel"), (tafel.centerx, y),
                         NAVY if i != 3 else ROT, "titel", "midtop")
                y += 50
        if t > 7.5:                                      # die Liste wird immer länger und rutscht aus dem Bild
            n = min(len(self.LISTE), int((t - 7.5) / 0.65) + 1)
            box = pygame.Rect(400, 330, W - 460, H - 350)
            pygame.draw.rect(s, CREME, box, border_radius=16)
            pygame.draw.rect(s, (190, 140, 20), box, 4, border_radius=16)
            s.set_clip(box.inflate(-8, -8))
            versatz = max(0, n * 38 - (box.height - 30))
            px = min(passender_text("✓ " + z, 26, box.width - 48, "fett") for z in self.LISTE)   # 4:3: schmaler Kasten
            for i in range(n):
                blit_txt(s, "✓ " + self.LISTE[i], px, (box.left + 24, box.top + 16 + i * 38 - versatz), NAVY, "fett")
            s.set_clip(None)

    def pokal(self, s, u):
        for y in range(0, H, 8):
            v = y / H
            pygame.draw.rect(s, (int(40 + 40 * v), int(20 + 30 * v), int(70 + 30 * v)), (0, y, W, 8))
        for i in range(12):                              # Scheinwerferstrahlen
            w_ = u * 0.4 + i * math.pi / 6
            pygame.draw.polygon(s, (70, 55, 100), [(W / 2, H / 2), (W / 2 + math.cos(w_) * 1200, H / 2 + math.sin(w_) * 1200),
                                                    (W / 2 + math.cos(w_ + 0.15) * 1200, H / 2 + math.sin(w_ + 0.15) * 1200)])
        blit_txt(s, "Nichtsdestotrotz …", 40, (W / 2, 30), WEISS, "titel", "midtop")
        if u > 1.5:
            blit_txt(s, "… hier schon mal dein Pokal.", 40, (W / 2, 85), GOLD, "titel", "midtop")
        if u > 2.0:
            g = min(1.0, (u - 2.0) / 0.6)
            pokal_zeichnen(s, (W / 2, H / 2 + 60), u, 1.05 * (0.3 + 0.7 * g))
            schild = pygame.Rect(0, 0, 300, 44)
            schild.center = (W / 2, H / 2 + 60 + 150 * 1.05)
            if g >= 1:
                pygame.draw.rect(s, (230, 200, 120), schild, border_radius=8)
                px = passender_text(self.name, 26, schild.width - 20, "fett")
                blit_txt(s, self.name, px, schild.center, (60, 40, 20), "fett", "center")
        for x in (110, W - 110):                         # LEMMA hinten, die ganze Lerngruppe davor
            fig = anim(jubel_anim()).bild(u, 190, 10)
            s.blit(fig, fig.get_rect(midbottom=(x, H - 215)))
        for i, wer in enumerate(STUDIS):
            self.gratulant(s, wer, i, u)
        for k in self.konfetti:
            pygame.draw.rect(s, k[4], (k[0], k[1], 10, 6 + 4 * abs(math.sin(k[5]))))

    T_VERBEUGEN = 3.4                                    # alle gleichzeitig, sobald der Pokal steht

    def gratulant(self, s, wer, i, u):
        """Lerngruppe beim Pokal: läuft von beiden Seiten ein, verbeugt sich gemeinsam vor dir und jubelt dann mit."""
        links, platz, h = i < 5, i % 5, 190
        ziel = 60 + platz * (W / 2 - 250) / 4            # von außen bis kurz vor den Pokal
        x0, x1 = (-120 - platz * 70, ziel) if links else (W + 120 + platz * 70, W - ziel)
        q = min(1, max(0, (u - 0.4) / 1.8))
        if q < 1:
            im = anim(f"{wer}_laufen").bild(u + i * 0.13, h, 12, not links)
        elif u < self.T_VERBEUGEN:
            im = dreh_bild(wer, h, min(1, (u - 2.2) / 0.35), not links)
        elif beuge := verbeugung(wer, h, (u - self.T_VERBEUGEN) / 1.8):
            im = beuge
        else:
            im = jubel_bild(wer, h, u + i * 0.17)
        s.blit(im, im.get_rect(midbottom=(x0 + (x1 - x0) * (1 - (1 - q) ** 2), H - 14)))

    def outtake(self, s, u):
        """Rausgeschnittene Szenen: unlösbare Aufgaben, Klappe, Gelächter am Set."""
        i = 0
        while i < len(self.plan) - 1 and u >= self.plan[i + 1]["start"]:
            i += 1
        p = self.plan[i]
        v = u - p["start"]
        fig, aufgabe, reaktion, wer, einwurf, wer2, einwurf2 = self.OUTTAKES[i]
        if v > p["ende"]:                          # Schnitt: kurz Schwarzfilm mit Kratzern zwischen den Szenen
            s.fill((8, 7, 6))
            rnd = random.Random(int(v * 24))
            for _ in range(5):
                x = rnd.randint(80, W - 80)
                pygame.draw.line(s, (60, 55, 50), (x, rnd.randint(0, H // 2)), (x + rnd.randint(-6, 6), rnd.randint(H // 2, H)), 1)
            for _ in range(30):
                pygame.draw.circle(s, (70, 65, 60), (rnd.randint(0, W), rnd.randint(0, H)), rnd.choice([1, 1, 2]))
            return
        s.fill((15, 12, 10))
        for x in range(0, W, 60):                        # Filmstreifen oben und unten
            for y in (8, H - 30):
                pygame.draw.rect(s, (60, 55, 50), (x + 10, y, 34, 22), border_radius=4)
        bild = pygame.Rect(70, 50, W - 140, H - 100)
        s.blit(self.set_bild(i, bild.size), bild)
        s.set_clip(bild)
        self.filmteam(s, i, v, bild, p)
        s.set_clip(None)
        schild = pygame.Rect(bild.left + 12, bild.top + 10, 150, 32)
        pygame.draw.rect(s, (15, 12, 10), schild, border_radius=8)
        blit_txt(s, f"OUTTAKE {i + 1}", 22, schild.center, CREME, "fett", "center")
        karte = pygame.Rect(bild.left + 360, bild.top + 70, bild.width - 420, 150)
        pygame.draw.rect(s, CREME, karte, border_radius=14)
        pygame.draw.rect(s, NAVY, karte, 3, border_radius=14)
        blit_txt(s, "TERMINAL", 18, (karte.left + 18, karte.top + 12), GRAU, "fett")
        platz = karte.inflate(-36, -50).move(0, 12)
        px = 30
        while px > 20 and len(zeilen_fuer(aufgabe, px, platz.width)) * int(px * 1.35) > platz.height + 4:
            px -= 1                                      # 4:3: schmaler Kasten, lange Aufgaben kleiner setzen
        if v > self.KLAPPE_WEG:
            textblock(s, aufgabe, px, platz, NAVY)
        zitter = math.sin(v * 40) * 3 if v > p["r"] else 0
        im = anim(fig).bild(v, 270, 10)
        s.blit(im, im.get_rect(midbottom=(bild.left + 190 + zitter, bild.bottom - 20)))
        if v > p["r"]:
            bl = pygame.Rect(bild.left + 360, bild.top + 260, bild.width - 520, 90)
            pygame.draw.rect(s, WEISS, bl, border_radius=16)
            pygame.draw.rect(s, NAVY, bl, 2, border_radius=16)
            pygame.draw.polygon(s, WEISS, [(bl.left + 2, bl.bottom - 30), (bl.left - 30, bl.bottom - 5), (bl.left + 2, bl.bottom - 12)])
            textblock(s, reaktion, 28, bl.inflate(-30, -20), NAVY)
        s.set_clip(bild)                                    # Gäste kommen vom Rand des Sets herein
        for w_, beginn, weite in ((wer, p["e"], 260), (wer2, p["f"], 400)):
            if beginn - 0.6 < v < p["l"]:                      # jemand aus der Lerngruppe kommt von rechts herein …
                ein = min(1, (v - beginn + 0.6) / 0.9)
                x = bild.right + 120 - ein * weite
                a2 = anim(f"{w_}_laufen")                      # … nach links gespiegelt, und bleibt dann stehen
                im2 = a2.bild(v, 230, 10, flip=True) if ein < 1 else steh_bild(w_, 230)
                s.blit(im2, im2.get_rect(midbottom=(x, bild.bottom - 10)))
        s.set_clip(None)
        for w_, text_, von, bis in ((wer, einwurf, p["e"], p["f"]), (wer2, einwurf2, p["f"], p["l"])):
            if von < v < bis:
                b2 = pygame.Rect(bild.left + 340, bild.top + 380, bild.width - 340 - 330, 130)
                pygame.draw.rect(s, (255, 245, 200), b2, border_radius=16)
                pygame.draw.rect(s, NAVY, b2, 2, border_radius=16)
                name = pygame.Rect(b2.left + 10, b2.top - 25, font(16, "fett").size(CAMEO_NAMEN[w_])[0] + 18, 22)
                pygame.draw.rect(s, NAVY, name, border_radius=7)
                blit_txt(s, CAMEO_NAMEN[w_], 16, name.center, WEISS, "fett", "center")
                innen, px = b2.inflate(-26, -20), 26
                while px > 17 and len(zeilen_fuer(text_, px, innen.width)) * int(px * 1.35) > innen.height + 4:
                    px -= 1                                  # schmaler Kasten (4:3): lange Einwürfe kleiner setzen
                textblock(s, text_, px, innen, NAVY)
        if v > p["l"]:                                      # alle lachen
            a = min(1, (v - p["l"]) * 3)
            alle = [f"{n}_lachen" for n in ("ben", "mia", "elif", "kofi", "kim", "sam", "mei", "lea", "robin", "alex")] + ["turi_winken"]
            for k, n in enumerate(alle):
                im3 = anim(n).bild(v + k * 0.37, 150, 7)                                 # jeder in eigenem Takt
                x3 = bild.left + 390 + k * min(68, (bild.width - 500) / (len(alle) - 1)) + (40 if n == "turi_winken" else 0)     # Turi ist breiter
                s.blit(im3, im3.get_rect(midbottom=(x3, bild.bottom - 10)))
            pygame.draw.rect(s, CREME, (bild.right - 262, bild.top + 376, 236, 60), border_radius=14)
            blit_txt(s, "HAHAHA!", 44, (bild.right - 40, bild.top + 380), (int(200 * a), int(60 * a), int(60 * a)), "titel", "topright")
        if v > p["l"] + 1.0:
            schild = pygame.Rect(bild.right - 190, bild.top + 12, 170, 44)
            pygame.draw.rect(s, (170, 30, 30), schild, border_radius=10)
            blit_txt(s, "SCHNITT!", 30, schild.center, WEISS, "fett", "center")
        if v < self.KLAPPE_WEG:
            self.klappe(s, i, v)

    set_bilder = {}

    @classmethod
    def set_bild(cls, i, groesse):
        """Drehset in Größe des Filmbilds: füllend skaliert, mittig beschnitten."""
        if (i, groesse) not in cls.set_bilder:
            roh = pygame.image.load(A("hg", f"set_{cls.SETS[i][0]}.jpg")).convert()
            f = max(groesse[0] / roh.get_width(), groesse[1] / roh.get_height())
            roh = pygame.transform.smoothscale(roh, (math.ceil(roh.get_width() * f), math.ceil(roh.get_height() * f)))
            cls.set_bilder[i, groesse] = roh.subsurface(roh.get_rect().clip(pygame.Rect(((roh.get_width() - groesse[0]) // 2, (roh.get_height() - groesse[1]) // 2), groesse)))
        return cls.set_bilder[i, groesse]

    def filmteam(self, s, i, v, bild, p):
        """Kamera oder Tonangel schwebt links oben herein und wackelt beim Lachen mit."""
        was = self.SETS[i][1]
        if not was:
            return
        if was not in self.set_bilder:
            self.set_bilder[was] = pygame.image.load(A("fig", f"set_{was}.png")).convert_alpha()
        im = self.set_bilder[was]
        ein = min(1, max(0, (v - self.KLAPPE_WEG) / 1.2))
        ein = 1 - (1 - ein) ** 3
        lacht = v > p["l"]
        x = bild.left - im.get_width() * (1 - ein) + math.sin(v * 0.9) * 8 - 8
        y = bild.top + 56 + math.sin(v * (9 if lacht else 1.3)) * (7 if lacht else 5)
        s.blit(im, (x, y))

    # Filmklappe: kommt von unten ins Bild, schlägt zu (Ton „klappe“), geht wieder nach unten weg
    KLAPPE_ZU, KLAPPE_WEG = 0.95, 1.65
    klappen_bilder = {}

    KLAPPE_DREH = (38, 72)                                       # Schraube, um die sich der Arm dreht (in den Bildern)

    @classmethod
    def klappe_bauen(cls, i):
        """Bilder der Set-Klappe (klappe_bauen.py), Tafel beschriftet: (Tafel, Arm, Scharnier, Fenster der LED-Anzeige)."""
        if i in cls.klappen_bilder:
            return cls.klappen_bilder[i]
        g, arm, platte = (pygame.image.load(A("fig", f"klappe_{n}.png")).convert_alpha() for n in ("tafel", "arm", "platte"))
        f, innen = 3, pygame.Rect(40, 196, 486, 330)             # Beschriftung dreifach groß, dann geglättet verkleinert
        o = pygame.Surface((innen.width * f, innen.height * f), pygame.SRCALPHA)
        o.fill((225, 228, 230, 0))
        druck, strich = (236, 238, 238), (150, 156, 160)

        def feld(name, wert, x, y, breite, hoehe, px):
            blit_txt(o, name, 10 * f, (x + 8 * f, y + 6 * f), (160, 167, 172), "fett")
            while font(px * f, "fett").size(wert)[0] > breite - 20 * f:
                px -= 1
            blit_txt(o, wert, px * f, (x + breite // 2, y + hoehe // 2 + 7 * f), druck, "fett", "center")

        br, h0, h1, h2 = innen.width * f, 62 * f, 88 * f, 58 * f
        y1, y2, y3 = h0, h0 + h1, h0 + h1 + h2
        feld("PRODUKTION", "THE DROID EXAMINER", 0, 0, br, h0, 29)
        for k, (name, wert) in enumerate((("ROLLE", f"A{i + 1:03d}"), ("SZENE", str(i + 1)), ("TAKE", str(i + 2)))):
            feld(name, wert, k * br // 3, y1, br // 3, h1, 46)
        for k, (name, wert) in enumerate((("REGIE", "D. Sabel"), ("KAMERA", "Turi"), ("BILDER/S", "24"))):
            feld(name, wert, k * br // 3, y2, br // 3, h2, 19)
        for k in (1, 2):
            pygame.draw.line(o, strich, (k * br // 3, y1), (k * br // 3, y3), f)
        for y in (y1, y2, y3):
            pygame.draw.line(o, strich, (0, y), (br, y), f)
        pygame.draw.rect(o, strich, o.get_rect(), f, border_radius=4 * f)
        led = pygame.Rect(22 * f, y3 + 14 * f, br - 44 * f, o.get_height() - y3 - 28 * f)
        pygame.draw.rect(o, (9, 5, 6), led, border_radius=5 * f)
        pygame.draw.rect(o, (70, 74, 78), led, f, border_radius=5 * f)
        g.blit(pygame.transform.smoothscale(o, innen.size), innen)
        cls.klappen_bilder[i] = g, arm, platte, pygame.Rect(innen.x + led.x // f, innen.y + led.y // f, led.width // f, led.height // f)
        return cls.klappen_bilder[i]

    SEGMENTE = {"0": "abcdef", "1": "bc", "2": "abged", "3": "abgcd", "4": "fgbc", "5": "afgcd", "6": "afgedc", "7": "abc",
                "8": "abcdefg", "9": "abcdfg"}

    def timecode(self, s, r, text_, hell):
        """Siebensegment-Anzeige HH:MM:SS:BB im Rechteck r."""
        f, hz = 3, min(r.height - 24, (r.width - 30) / 7.42)                                    # dreifach groß, dann geglättet verkleinert
        bz, punkt, luecke = hz * 0.5, hz * 0.34, hz * 0.3
        o = pygame.Surface((r.width * f, r.height * f), pygame.SRCALPHA)
        an, aus = ((255, 120, 100) if hell else (255, 52, 44)), (46, 16, 16)
        d, o_ = hz * 0.12, (r.height - hz) / 2
        x = (r.width - sum(punkt if z == ":" else bz + luecke for z in text_)) / 2 + luecke / 2
        for z in text_:
            if z == ":":
                for y in (0.32, 0.68):
                    pygame.draw.circle(o, an, (int((x + punkt / 2 - luecke / 2) * f), int((o_ + hz * y) * f)), int(d * 0.6 * f))
                x += punkt
                continue
            m, u = o_ + hz / 2, o_ + hz
            for seg, (x1, y1, x2, y2) in {"a": (0, o_, bz, o_), "g": (0, m, bz, m), "d": (0, u, bz, u), "f": (0, o_, 0, m), "b": (bz, o_, bz, m),
                                          "e": (0, m, 0, u), "c": (bz, m, bz, u)}.items():
                quer, e = y1 == y2, d * 0.62
                p1, p2 = ((x + x1 + e, y1), (x + x2 - e, y1)) if quer else ((x + x1, y1 + e), (x + x1, y2 - e))
                k = d / 2
                ecken = [p1, (p1[0] + k, p1[1] - k), (p2[0] - k, p2[1] - k), p2, (p2[0] - k, p2[1] + k), (p1[0] + k, p1[1] + k)] if quer else \
                    [p1, (p1[0] + k, p1[1] + k), (p2[0] + k, p2[1] - k), p2, (p2[0] - k, p2[1] - k), (p1[0] - k, p1[1] + k)]
                pygame.draw.polygon(o, an if seg in self.SEGMENTE[z] else aus, [(px * f, py * f) for px, py in ecken])
            x += bz + luecke
        s.blit(pygame.transform.smoothscale(o, r.size), r)

    def klappe(self, s, i, v):
        tafel, arm, platte, led = self.klappe_bauen(i)
        zu, weg = self.KLAPPE_ZU, self.KLAPPE_WEG
        ein = 1 - (1 - min(1, v / 0.35)) ** 3
        aus = max(0, (v - weg + 0.3) / 0.3) ** 2
        x, y = W / 2 - tafel.get_width() / 2, H - 34 - tafel.get_height() + (1 - ein + aus) * H
        offen = 1 - min(1, max(0, (v - zu + 0.12) / 0.12)) ** 2
        nach = v - zu
        if 0 <= nach < 0.25:                                     # Schlag: kurzes Nachfedern
            y += math.sin(nach * 60) * 5 * (1 - nach / 0.25)
            offen = abs(math.sin(nach * 25)) * 0.06 * (1 - nach / 0.25)
        dunkel = pygame.Surface((W, H), pygame.SRCALPHA)         # Szene dahinter abgedunkelt
        dunkel.fill((0, 0, 0, int(120 * ein * (1 - min(1, aus)))))
        s.blit(dunkel, (0, 0))
        s.blit(tafel, (x, y))
        bilder = int(min(v, zu) * 24) + 7 + i * 5                # läuft mit und bleibt beim Schlag stehen
        self.timecode(s, led.move(int(x), int(y)), f"10:{4 + i * 3:02d}:{(12 + i * 7) % 60 + bilder // 24:02d}:{bilder % 24:02d}", 0 <= nach < 0.12)
        winkel = 20 * offen
        o, w = pygame.transform.rotozoom(arm, winkel, 1), math.radians(winkel)
        dx, dy = arm.get_width() / 2 - self.KLAPPE_DREH[0], arm.get_height() / 2 - self.KLAPPE_DREH[1]
        mx, my = x + self.KLAPPE_DREH[0], y + self.KLAPPE_DREH[1] + 24 * (1 - offen)      # geschlossen liegt der Arm auf der Leiste auf
        s.blit(o, o.get_rect(center=(mx + dx * math.cos(w) + dy * math.sin(w), my - dx * math.sin(w) + dy * math.cos(w))))
        s.blit(platte, (x, y))

    def abspann(s_, s, u):
        s.fill((5, 5, 15))
        y0 = H + 20 - u * s_.TEMPO_SCROLL
        for i, (art, txt_) in enumerate(s_.ABSPANN):
            y = y0 + i * s_.ZEILE
            if not -80 < y < H + 40:
                continue
            if art == "titel":
                blit_txt(s, txt_, 56, (W / 2, y), GOLD, "titel", "center")
            elif art == "kopf":
                blit_txt(s, txt_, 30, (W / 2, y), GOLD, "fett", "center")
            elif art == "rolle":
                blit_txt(s, txt_, 24, (W / 2, y), (170, 170, 200), "text", "center")
            elif art == "name":
                blit_txt(s, txt_, 36, (W / 2, y - 18), WEISS, "titel", "center")
            elif art == "paar":
                a, b = txt_.split("|")                  # links Platz für LEMMA lassen
                blit_txt(s, a, passender_text(a, 26, W / 2 - 170, "fett"), (W / 2 - 20, y), WEISS, "fett", "midright")
                blit_txt(s, b, passender_text(b, 24, W / 2 - 40), (W / 2 + 20, y), (170, 170, 200), "text", "midleft")
            elif art == "panne":
                a, b = txt_.split("|")
                fig = anim(a).bild(u, 56, 8)
                s.blit(fig, fig.get_rect(midright=(W / 2 - 230, y)))
                blit_txt(s, b, 24, (W / 2 - 210, y), WEISS, "text", "midleft")
            elif art == "klein":
                blit_txt(s, txt_, passender_text(txt_, 24, W - 300), (W / 2, y), (200, 200, 220), "text", "center")
            elif art == "winzig":
                blit_txt(s, txt_, 15, (W / 2 + 120, y - 30), (140, 140, 160), "text", "center")
            elif art == "spieler":
                blit_txt(s, s_.name, 48, (W / 2, y), GOLD, "titel", "center")
            elif art == "ende":
                yy = max(H / 2, y)
                blit_txt(s, "∎", 140, (W / 2, yy), WEISS, "fett", "center")
                blit_txt(s, "q.e.d.", 28, (W / 2, yy + 90), (170, 170, 200), "text", "center")
        # der Busy Beaver hetzt immer wieder durchs Bild
        p = (u % 14.0) / 3.0
        if p < 1:
            fig = anim("biber_laufen").bild(u, 110, 12)
            s.blit(fig, fig.get_rect(midbottom=(-100 + p * (W + 200), H - 10)))
        lauf = anim("laufen").bild(u, 120, 10)               # LEMMA läuft am Rand mit
        s.blit(lauf, lauf.get_rect(midbottom=(70, H - 10)))

    def nachspann(self, s, u):
        s.fill((0, 0, 0))
        if u < 0.4:
            return
        licht = pygame.Surface((W, H), pygame.SRCALPHA)
        pygame.draw.ellipse(licht, (255, 240, 200, 40), (W / 2 - 330, H - 260, 660, 220))
        s.blit(licht, (0, 0))
        tx = min(W / 2 - 80, -120 + u * 260)                # Turi kommt herein …
        da = (W / 2 - 80 + 120) / 260                        # Zeitpunkt der Ankunft
        mix = min(1, max(0, (u - da) / 0.35))                # Laufen → Winken weich überblenden (kein Bildsprung)
        for name, a in (("turi_laufen", 1 - mix), ("turi_winken", mix)):
            if a > 0:
                fig = anim(name).bild(u if name == "turi_winken" else min(u, da), 230, 8 if mix == 0 or name == "turi_winken" else 0).copy()
                fig.set_alpha(int(255 * a))
                s.blit(fig, fig.get_rect(midbottom=(tx, H - 60)))
        if 2.8 < u < 11.6:
            textblock(s, "Moment mal … Induktionsbasis: ein Spiel geschafft. Induktionsschritt: dann schaffst du auch die Klausur. ∎", 30,
                      pygame.Rect(W / 2 - 20, 150, 560, 200), WEISS)
        if 11.2 < u < 14.7:                             # … der Biber rennt ohne anzuhalten durch
            bx = -150 + (u - 11.2) * 600
            fig = anim("biber_laufen").bild(u, 130, 14)
            s.blit(fig, fig.get_rect(midbottom=(bx, H - 50)))
            blit_txt(s, "Keine Zeit! Ich muss noch alte Klausuren rechnen!", 26, (min(max(bx, 330), W - 330), H - 330), GOLD, "fett", "center")
        if u > 15.0:
            a = min(255, int((u - 15.0) * 200))
            blit_txt(s, "ENDE", 70, (W / 2, H / 2 - 120), (a, a, a), "titel", "center")


class Studio(Szene):
    """Filmstudio-Vorspann (~5 s): LEMMA brüllt im goldenen Ring. Klick/Taste überspringt."""
    musik = None
    DAUER = 8.0
    BRUELL = 3.5                                         # Beginn des Gebrülls (vorher: Schwarz, langsames Einblenden)

    def __init__(self, app, danach):
        super().__init__(app)
        self.danach = danach
        self.gebruellt = False
        self.bereit = not WEB                            # Browser: Ton gibt es erst nach einer Berührung (iPad/iPhone)

    _loewe = None
    _maske = None

    def loewe(self, t, b):
        """Passendes Einzelbild des Löwen-LEMMA: ruhig, Luft holen, Brüllen (3–7), zufrieden."""
        if Studio._loewe is None:
            try:
                streifen = pygame.image.load(A("fig", "droide_loewe.jpg"))
                h = streifen.get_height()
                Studio._loewe = [streifen.subsurface((i * h, 0, h, h)).copy() for i in range(8)]
            except Exception:
                Studio._loewe = []
        if not Studio._loewe:
            return None
        # passend zur Aufnahme (1,46 s: lauter werdend bis ~0,7 s, dann abfallend)
        if b < -0.7:
            nr = 0                                       # ruhig
        elif b < -0.15:
            nr = 1                                       # Luft holen
        elif b < 0.05:
            nr = 2                                       # Maul geht auf – kurz vor dem Ton
        elif b < 1.05:
            nr = (3, 4, 3, 5)[int(b / 0.26) % 4]         # volles Brüllen, Kopf dreht sich
        elif b < 1.7:
            nr = 6                                       # Ausklang
        else:
            nr = 7                                       # zufrieden
        return Studio._loewe[nr]

    def update(self, dt):
        if not self.bereit:                              # schwarz warten, bis getippt wurde – dann ist der Ton frei
            e = self.app.ein
            if e.tipps or e.tasten or getattr(e, "klicks", None):
                self.bereit = True
                e.tipps, e.tasten = [], []
            return
        super().update(dt)
        if not self.gebruellt and self.t > self.BRUELL:
            self.gebruellt = True
            self.app.klang.spiel("bruellen")
        e = self.app.ein
        if (self.t > 0.3 and (e.tipps or e.tasten)) or self.t > self.DAUER:
            self.danach()

    def zeichnen(self, s):
        t = self.t
        s.fill((6, 5, 4))
        if not self.bereit:
            g = int(120 + 80 * math.sin(time.time() * 3))     # sanft pulsierender Hinweis
            blit_txt(s, "▶  Tippen zum Starten (mit Ton)", 30, (W / 2, H / 2), (g, g, g), "titel", "center")
            return
        ein = max(0.0, min(1.0, (t - 0.8) / 2.2))                    # erst schwarz, dann langsam aufblenden: Spannung
        a = min(ein * ein * (3 - 2 * ein), max(0, (self.DAUER - t) / 0.6))
        b = t - self.BRUELL
        bruell = 0 <= b < 1.4
        wackel = (math.sin(t * 55) * 4 * max(0, 1 - b / 1.9)) if bruell else 0
        cx, cy = W / 2 + wackel, H / 2 - 10
        flaeche = pygame.Surface((W, H), pygame.SRCALPHA)
        # Strahlen hinter dem Ring
        for k in range(24):
            w = k * math.pi / 12 + t * 0.15
            spitze = [(cx, cy), (cx + math.cos(w - 0.05) * 700, cy + math.sin(w - 0.05) * 700),
                      (cx + math.cos(w + 0.05) * 700, cy + math.sin(w + 0.05) * 700)]
            pygame.draw.polygon(flaeche, (120, 90, 30, 40), spitze)
        # Innenfläche
        pygame.draw.circle(flaeche, (40, 18, 14, 255), (cx, cy), 176)
        for rr in range(176, 0, -8):
            pygame.draw.circle(flaeche, (60 + (176 - rr) // 3, 26, 18, 255), (cx, cy), rr)
        # LEMMA als Löwe (kreisrund im Ring); ohne Löwenbild: Jubelbild
        bild = self.loewe(t, b)
        if bild is not None:
            gross = 1 + (0.05 * math.sin(min(1, b / 0.25) * math.pi / 2) if 0 <= b < 1.05 else 0)
            gr = int(290 * gross)                        # kleiner als der Ring: Abstand zum Gold wie bei einem Studio-Logo
            im = pygame.Surface((gr, gr), pygame.SRCALPHA)
            im.blit(pygame.transform.smoothscale(bild, (gr, gr)), (0, 0))
            if Studio._maske is None or Studio._maske.get_width() != gr:
                m = pygame.Surface((gr, gr), pygame.SRCALPHA)    # weicher Rand: Bild läuft ins Dunkel aus
                for rr in range(gr // 2, 0, -1):
                    a_ = 255 if rr < gr * 0.36 else int(255 * max(0, (gr * 0.5 - rr) / (gr * 0.14)))
                    pygame.draw.circle(m, (255, 255, 255, a_), (gr // 2, gr // 2), rr)
                Studio._maske = m
            im.blit(Studio._maske, (0, 0), special_flags=pygame.BLEND_RGBA_MULT)
            flaeche.blit(im, im.get_rect(center=(cx, cy)))
        else:
            im = anim("jubeln" if bruell else "winken").bild(t, 250, 8)
            flaeche.blit(im, im.get_rect(center=(cx, cy + 20)))
        if bruell:
            for k in range(4):
                rr = 120 + ((b * 260 + k * 45) % 120)
                pygame.draw.circle(flaeche, (255, 220, 140, int(140 * (1 - (rr - 120) / 120))), (cx, cy), int(rr), 3)
        # Goldener Ring mit Perlen
        for rr, f in ((200, (120, 84, 20)), (194, (232, 186, 70)), (186, (255, 226, 130)), (180, (170, 120, 30))):
            pygame.draw.circle(flaeche, (*f, 255), (cx, cy), rr, 6)
        for k in range(36):
            w = k * math.pi / 18
            pygame.draw.circle(flaeche, (255, 236, 160, 255), (cx + math.cos(w) * 190, cy + math.sin(w) * 190), 4)
        # Spruchband oben (Latein-Wortspiel) und Studio-Name unten
        band = pygame.Rect(0, 0, 330, 44)
        band.center = (cx, cy - 152)
        pygame.draw.rect(flaeche, (200, 150, 50, 255), band, border_radius=6)
        pygame.draw.rect(flaeche, (110, 70, 15, 255), band, 3, border_radius=6)
        blit_txt(flaeche, "ARS GRATIA MATHEMATICAE", 20, band.center, (70, 40, 5), "fett", "center")
        blit_txt(flaeche, "DISCRETE DROID STUDIOS", 44, (cx, cy + 238), (240, 200, 100), "titel", "center")
        flaeche.set_alpha(int(255 * a))
        s.blit(flaeche, (0, 0))


class Intro(Szene):
    """Trailer-Intro (~72 s): Rückblick, Gewitter, Titel mit Feuerwerk, Besetzung, Bühnenfinale. Klick/Taste überspringt."""
    D = 9.6                      # Länge des Rückblicks (Blatt-, Tafel-, Radar-Bots)
    # Rückblick als gekippter Text-Crawl, der nach oben in die Tiefe läuft
    CRAWL = ["Ein Semester.", "Wochenlang hast du eifrig studiert.", "Du hast Blatt-Bots gesammelt,",
             "Tafel-Bots geholt", "die Radar-Bots ertragen", "und mit Haus-Bots brilliert.", "", "Du hast Wahrheitstafeln ausgefüllt,",
             "Mengen vereinigt, Relationen geprüft,", "Aussagen bewiesen, Behauptungen widerlegt,",
             "Beweismethoden angewendet, Graphen gezeichnet,", "Gruppenaxiome geprüft, neutrale Elemente gesucht",
             "und Inverse ausgerechnet.", "Doch die größte Prüfung",
             "steht dir noch bevor …"]
    T_CRAWL = (0.3, 13.6)
    # Zusatzzeiten, passend zur verlängerten Musik (trailer_schnitt.py gibt sie aus)
    VORLAUF = 2.29               # die Musik spielt schon, bevor der Lauftext beginnt (t startet bei -VORLAUF)
    G = 2.80                     # mehr Zeit für „zweitwichtigstes Game-Release“ und den Nachsatz
    E = 11.34                    # die Figuren laufen gemütlicher ein; zum Schlussbild beginnt der Rock (nach Schlussakkord und Pause)
    TAFELN = [
              (3.8 + D, 6.8 + D, "Große Dinge stehen bevor …"),
              (7.0 + D, 10.2 + D, "Formeln.  Mengen.  Relationen.  Graphen."),
              (10.4 + D, 13.6 + D, "Beweise.  Induktion.  Gruppen.  Körper."),
              (14.0 + D, 17.4 + D, "Überall lauern Bugs …"), (17.8 + D, 21.2 + D, "Ein kleiner Droide.  Eine große Mission."),
              (21.4 + D, 24.0 + D, "Jetzt ist es Zeit, dich vorzubereiten …"),
              (24.2 + D, 26.9 + D, "… auf den großen finalen Abschluss der Discrete Droid Academy:"),
              (27.0 + D, 29.4 + D, "DIE KLAUSUR."), (29.6 + D, 31.5 + D, "Prof. Sabel präsentiert stolz …"),
              (31.9 + D, 34.0 + D, "… ein Präsent für seine Studierenden:"),
              (34.3 + D, 38.7 + D + G, "Mindestens das zweitwichtigste Game-Release des Jahres.")]
    GETIPPT = {"Prof. Sabel präsentiert stolz …": 1.2, "… ein Präsent für seine Studierenden:": 1.5}   # Schreibmaschine: Dauer
    SYMBOLE = "∀∃¬∧∨→↔∈∉⊆∪∩∅ℕℤℚℝΣ≡01"
    T_RUECK = (0.0, 0.0)         # (ersetzt durch den Text-Crawl)
    T_SYM = (6.7 + D, 14.0 + D)  # Mathe-Symbole fliegen vorbei
    T_BUGS = (13.8 + D, 17.6 + D)   # Glitch-Monster marschieren durchs Bild
    T_DROIDE = (17.6 + D, 21.4 + D)  # kleiner Droide läuft los
    T_GEWITTER = (32.6 + D, 38.8 + D + G)   # Donner und Blitze bauen Spannung auf
    T_ANFLUG = 36.2 + D + G          # Droide fliegt heran
    T_TITEL = 38.8 + D + G           # Titel-Knall
    # Abspann nach der Enthüllung: (Dauer, Figuren, Name, Zeile)
    BESETZUNG = [(3.2, [("laufen", "winken")], "LEMMA – der Droide", "ein Hilfssatz auf zwei Beinen"),
                 (1.672, [("ben_laufen", "ben_jubeln")], "BEN", "hat immer eine Idee – manchmal sogar eine gute"),
                 (1.672, [("mia_laufen", "mia_gruss")], "MIA", "findet jedes Gegenbeispiel"),
                 (1.672, [("kim_laufen", "kim_gruss")], "KIM", "rockt jede Wahrheitstafel"),
                 (1.672, [("sam_laufen", "streber")], "SAM", "hat das Skript schon zweimal gelesen"),
                 (1.672, [("alex_laufen", "alex_gruss")], "ALEX", "kommt immer auf den letzten Drücker"),
                 (1.672, [("lea_laufen", "lea_gruss")], "LEA", "zeichnet jeden Graphen ohne abzusetzen"),
                 (1.672, [("elif_laufen", "elif_gruss")], "ELIF", "findet in jedem Beweis die Lücke"),
                 (1.672, [("robin_laufen", "robin_gruss")], "ROBIN", "findet in jedem Graphen einen Weg"),
                 (1.672, [("kofi_laufen", "kofi_gruss")], "KOFI", "zählt jeden Grad doppelt – mit Absicht"),
                 (1.672, [("mei_laufen", "mei_gruss")], "MEI", "kennt alle Teilmengen, auch die leere"),
                 (2.9, [("hund", "hund"), ("drohne", "drohne"), ("vogel_flug", "vogel"), ("katze", "katze")],
                  "BYTE, SCOUT, PIXEL", "und die Terminal-Katze"),
                 (2.92, [("bug", "bug")] * 3, "und als Gegenspieler:", "die Glitch-Bugs")]
    T_KLAUSUR = 27.0 + D         # „DIE KLAUSUR.“ erscheint
    T_BESETZUNG = T_TITEL + 1.9  # gleich nach der Enthüllung
    T_BUEHNE = T_BESETZUNG + 14.4 + E   # alle zusammen auf der Bühne
    DAUER = T_BUEHNE + 15.11   # bis zum Schlussschlag des Rocks (trailer_schnitt.py gibt die Zeiten aus)

    def __init__(self, app, danach=None):
        super().__init__(app)
        self.musik = "trailer"                           # Trailermusik: leise, ab dem Gewitter voll, Schlag beim Titel
        self._crawl_bild = {}
        self.t = -self.VORLAUF
        self.gewartet = 0.0
        self.danach = danach or (lambda: app.wechsel(Titel(app)))
        r = random.Random(7)
        self.sterne = [(r.uniform(-1, 1), r.uniform(-1, 1), r.uniform(0.05, 1)) for _ in range(220)]
        self.sym = [(r.uniform(-1, 1), r.uniform(-0.8, 0.8), r.uniform(0, 1), r.choice(self.SYMBOLE)) for _ in range(40)]
        self.fertig = False
        app.sp.d["intro_gesehen"] = True

    def ende(self):
        if not self.fertig:
            self.fertig = True
            self.app.sp.sichern()
            self.danach()

    TEMPO = 0.7                  # das ganze Intro (und die Musik, siehe trailer.ogg) läuft mit 70 % Tempo

    def musik_laeuft(self):
        """Browser: Hat die (nachgeladene) Trailermusik wirklich begonnen?"""
        try:
            import platform
            return float(platform.window.droid_audio.currentTime) > 0.02
        except Exception:
            return False

    def update(self, dt):
        e = self.app.ein
        self.gewartet += dt
        if WEB and self.t == -self.VORLAUF and self.gewartet < 6.0 and not self.musik_laeuft():
            if self.gewartet > 0.3 and (e.tipps or e.tasten):
                self.ende()
            return                                       # Sterne stehen noch: erst wenn die Musik spielt, läuft die Uhr
        super().update(dt * self.TEMPO)
        if self.t >= self.T_KLAUSUR and not getattr(self, "klausur_drohung", False):   # „DIE KLAUSUR.“: Schreckensschlag
            self.klausur_drohung = True
            self.app.klang.stimme("klausur")
        e = self.app.ein
        if (self.gewartet > 0.3 and (e.tipps or e.tasten)) or self.t > self.DAUER:
            self.ende()

    BLITZE = [0.4, 1.3, 2.1, 3.0, 3.8, 4.6, 5.4, 6.1, 6.8, 7.4, 7.9, 8.4]   # Einschläge relativ zum Gewitter-Beginn

    def gewitter(self, s, u, a):
        """Dunkle Wolken, zuckende Blitze, Bildschirm-Flackern."""
        for k in range(9):                                      # Wolkenband oben
            x = (k * 190 + u * 40 * (1 + k % 3)) % (W + 300) - 150
            wolke = pygame.Surface((360, 160), pygame.SRCALPHA)
            pygame.draw.ellipse(wolke, (40, 44, 62, int(230 * a)), (0, 30, 360, 120))
            pygame.draw.ellipse(wolke, (52, 56, 78, int(230 * a)), (70, 0, 220, 130))
            s.blit(wolke, (x, -40 + (k % 3) * 25))
        for k, b in enumerate(self.BLITZE):
            d = u - b
            if 0 <= d < 0.22:
                r = random.Random(k * 31 + 5)
                x, y = r.uniform(120, W - 120), 60
                punkte = [(x, y)]
                while y < H - 80:
                    x += r.uniform(-60, 60)
                    y += r.uniform(40, 90)
                    punkte.append((x, y))
                hell = 1 - d / 0.22
                pygame.draw.lines(s, (150, 180, 255), False, punkte, 9)
                pygame.draw.lines(s, (255, 255, 255), False, punkte, 3)
                ast = punkte[len(punkte) // 2]
                pygame.draw.lines(s, (220, 230, 255), False, [ast, (ast[0] + r.uniform(60, 140), ast[1] + 80),
                                                               (ast[0] + r.uniform(120, 220), ast[1] + 170)], 2)
                blitz = pygame.Surface((W, H), pygame.SRCALPHA)
                blitz.fill((200, 215, 255, int(110 * hell * a)))
                s.blit(blitz, (0, 0))

    def feuerwerk(self, s, u):
        """Raketen platzen in bunten Funken um den Titel (mit Leuchtspuren)."""
        for k in range(130):
            if k < 12:                                   # große Salve genau bei der Enthüllung
                start = -0.35 + k * 0.03
            else:
                start = ((k - 12) // 3) * 0.33 + ((k - 12) % 3) * 0.11
            d = u - start
            if not 0 <= d < 2.2:
                continue
            r = random.Random(k * 17 + 3)
            cx = r.choice([r.uniform(80, W * 0.35), r.uniform(W * 0.65, W - 80), r.uniform(150, W - 150)])
            cy = r.uniform(60, H * 0.42) if k % 3 else r.uniform(H * 0.62, H * 0.8)
            c = pygame.Color(0)
            c.hsva = (r.choice([0, 40, 55, 120, 190, 280, 320]), 75, 100, 100)
            if k < 12:                                          # Salve: rundherum um den Titel verteilt
                w0 = k / 12 * 2 * math.pi
                cx, cy = W / 2 + math.cos(w0) * W * 0.36, H / 2 - 40 + math.sin(w0) * H * 0.33
            if d < 0.4:                                         # Rakete steigt mit Schweif auf
                q = d / 0.4
                y = H - (H - cy) * q
                pygame.draw.line(s, (255, 200, 120), (cx, y), (cx, y + 40), 3)
                pygame.draw.circle(s, (255, 245, 210), (int(cx), int(y)), 5)
                continue
            d -= 0.4
            hell = max(0.0, 1 - d / 1.8)
            if d < 0.12:                                        # Explosions-Kern
                pygame.draw.circle(s, (255, 255, 240), (int(cx), int(cy)), int(40 * (1 - d / 0.12)) + 4)
            n = 44
            for i in range(n):
                w = i / n * 2 * math.pi + k
                v = 170 + (i % 4) * 45
                def pos(dd):
                    return (cx + math.cos(w) * v * dd, cy + math.sin(w) * v * dd + 140 * dd * dd)
                p1, p0 = pos(d), pos(max(0, d - 0.12))
                farbe = (int(c.r * hell), int(c.g * hell), int(c.b * hell))
                pygame.draw.line(s, farbe, p0, p1, 3)
                pygame.draw.circle(s, (min(255, farbe[0] + 60), min(255, farbe[1] + 60), min(255, farbe[2] + 60)),
                                   (int(p1[0]), int(p1[1])), 4)

    def besetzung(self, s, u):
        """In der Hauptrolle …: jede Figur mit eigener Karte (läuft herein, winkt; Name, Zeile)."""
        start = 0.0
        for dauer, figs, name, zeile in self.BESETZUNG:
            if start <= u < start + dauer:
                d = u - start
                a = min(1, d / 0.3, (dauer - d) / 0.3)
                if name.startswith("LEMMA"):
                    blit_txt(s, "In der Hauptrolle:", 30, (W / 2, 200), (int(170 * a), int(190 * a), int(230 * a)), "fett", "center")
                n = len(figs)
                for i, (lauf, pose) in enumerate(figs):       # reinlaufen, dann winken/jubeln
                    h = 260 if n == 1 else 170
                    ziel = W * 0.3 + (i - (n - 1) / 2) * 190
                    rein = 0.5 if lauf.split("_")[0] in STUDIS else 0.7      # etwas flotter, damit Zeit für die Verbeugung bleibt
                    q = min(1, d / rein)
                    x = ziel + (1 - q) * (1 - q) * 520
                    hop = 0
                    wer = lauf.split("_")[0]
                    dreh = (d - rein) / 0.2
                    if q < 1:
                        im = anim(lauf).bild(self.t + i * 0.2, h, 12, lauf != "bug")
                    elif wer in STUDIS and dreh < 1:      # zum Publikum drehen
                        im = dreh_bild(wer, h, dreh, True)
                    elif wer in STUDIS and (beuge := verbeugung(wer, h, (d - rein - 0.2) / 0.85)):
                        im = beuge
                    elif pose:
                        im = anim(pose).bild(self.t, h, 10)
                    else:                                     # noch kein Winkbild: einmal freudig hüpfen
                        im = steh_bild(lauf.split("_")[0], h) if lauf.split("_")[0] in STUDIS else anim(lauf).bild(0, h, 1)
                        hop = abs(math.sin((d - 0.7) * 7)) * 40 * max(0, 1 - (d - 0.7) * 1.2)
                    im = im.copy()
                    im.set_alpha(int(255 * a))
                    s.blit(im, im.get_rect(midbottom=(x, H - 80 - hop)))
                tx = W * 0.66 if n == 1 else W * 0.7
                px = 28
                while px > 18 and font(px, "fett").size(zeile)[0] > W * 0.6:
                    px -= 1
                bw = max(font(px, "fett").size(zeile)[0], font(54, "titel").size(name)[0]) + 60
                band = pygame.Surface((bw, 130), pygame.SRCALPHA)     # dunkles Band: Text bleibt vor dem Feuerwerk lesbar
                pygame.draw.rect(band, (6, 8, 20, int(200 * a)), band.get_rect(), border_radius=18)
                tx = min(tx, W - bw / 2 - 20)
                s.blit(band, band.get_rect(center=(tx, H / 2 + 68)))
                blit_txt(s, name, 54 if len(name) < 12 else 42, (tx, H / 2 + 40), (int(255 * a), int(215 * a), int(110 * a)), "titel", "center")
                blit_txt(s, zeile, px, (tx, H / 2 + 100), (int(225 * a), int(230 * a), int(245 * a)), "fett", "center")
            start += dauer

    # Finale: (Laufbild, Pose, Höhe) von links nach rechts; Lemma in der Mitte
    BUEHNE = [("hund", "hund", 110), ("drohne", "drohne", 110), ("elif_laufen", "elif_gruss", 190), ("mei_laufen", "mei_gruss", 190), ("lea_laufen", "lea_gruss", 190),
              ("alex_laufen", "alex_gruss", 190), ("mia_laufen", "mia_gruss", 190), ("laufen", "winken", 240),
              ("ben_laufen", "ben_gruss", 190), ("kim_laufen", "kim_gruss", 190), ("robin_laufen", "robin_gruss", 190), ("kofi_laufen", "kofi_gruss", 190),
              ("sam_laufen", "sam_gruss", 190), ("vogel_flug", "vogel", 100), ("katze", "katze", 100)]

    def buehne(self, s, u):
        """Alle zusammen: laufen gestaffelt ein, jede Lerngruppe dreht sich gemeinsam zum Publikum, verbeugt sich und winkt; die Bugs lugen von den Seiten."""
        n = len(self.BUEHNE)
        for i, (lauf, pose, h) in enumerate(self.BUEHNE):
            ziel = 70 + i * (W - 140) / (n - 1)
            d = u - abs(i - n // 2) * 0.12                  # von der Mitte nach außen
            if d < 0:
                continue
            q = min(1, d / 0.8)
            von = W + 150 if i >= n // 2 else -150
            x = von + (ziel - von) * (1 - (1 - q) ** 3)
            hop = 0
            wer = lauf.split("_")[0]
            dreh = (u - (1.7 if i < n // 2 else 2.3)) / 0.35       # erst die linke Gruppe, dann die rechte
            if q == 1 and wer in STUDIS and dreh < 1:
                im = dreh_bild(wer, h, dreh, i >= n // 2)
            elif q == 1 and wer in STUDIS and (beuge := verbeugung(wer, h, (dreh - 1) * 0.35 / 1.1)):      # gemeinsam verbeugen
                im = beuge
            elif q < 1:
                im = anim(lauf).bild(self.t + i * 0.1, h, 12, i >= n // 2 and lauf not in ("hund", "drohne", "vogel_flug", "katze"))
            elif pose:
                im = anim(pose).bild(self.t + i * 0.3, h, 10)
            else:
                im = steh_bild(lauf.split("_")[0], h)
                hop = abs(math.sin((self.t + i) * 5)) * 22
            s.blit(im, im.get_rect(midbottom=(x, H - 60 - hop)))
        for seite in (-1, 1):                               # die Bugs lugen von den Rändern herein
            q = min(1, max(0, (u - 1.2) / 0.6))
            im = anim("bug").bild(self.t, 110, 10, seite < 0)
            x = (-50 + 95 * q) if seite < 0 else (W + 50 - 95 * q)
            s.blit(im, im.get_rect(midbottom=(x, H - 200)))
        self.turi(s, u - 2.2)
        if u > 1.0:
            a = min(1, (u - 1.0) / 0.6)
            for k, zeile in enumerate(("Es ist nun Zeit,", "mit dem Training zu starten!")):
                blit_txt(s, zeile, 44, (W * 0.38, H / 2 - 40 + k * 52),
                         (int(255 * a), int(235 * a), int(160 * a)), "titel", "center")

    def turi(self, s, d):
        """Crossover: Turi und der Busy Beaver aus dem TI-Skin schauen kurz vorbei, winken und laufen weiter."""
        if not 0 < d < 4.6:
            return
        h, y = 150, H / 2 + 120
        gaeste = [("turi", W * 0.88, 0.0), ("biber", W * 0.73, 0.25)]       # (Figur, Ziel-x, Verzögerung)
        for fig, ziel, verz in gaeste:
            dd = d - verz
            if dd <= 0:
                continue
            if dd < 1.0:                                # reinlaufen von rechts
                x, im = W + 100 - (W + 100 - ziel) * dd, anim(fig + "_laufen").bild(self.t, h, 12, fig == "turi")
                if fig == "biber":
                    im = pygame.transform.flip(im, True, False)
            elif d < 3.4:                               # winken bzw. jubeln
                x, im = ziel, anim(fig + ("_winken" if fig == "turi" else "_jubeln")).bild(self.t, h, 10)
            else:                                       # und weiter nach rechts hinaus
                x, im = ziel + (d - 3.4) * 420, anim(fig + "_laufen").bild(self.t, h, 12)
                if fig == "turi":
                    pass
            s.blit(im, im.get_rect(midbottom=(x, y)))
        if 1.0 < d < 3.4:
            a = min(1, (d - 1.0) / 0.4, (3.4 - d) / 0.4)
            unter = "aus der Theoretischen Informatik"
            breit = max(font(20, "fett").size(unter)[0], font(28, "titel").size("Gaststars: TURI & BUSY BEAVER")[0])
            bx = min(W * 0.805, W - breit / 2 - 24)                                # nie über den Rand
            blit_txt(s, "Gaststars: TURI & BUSY BEAVER", 28, (bx, y - h - 112), (int(140 * a), int(230 * a), int(255 * a)),
                     "titel", "center")
            blit_txt(s, unter, 20, (bx, y - h - 112 + 28), (int(200 * a), int(220 * a), int(240 * a)), "fett", "center")

    def crawl(self, s, u, a):
        """Text liegt nach hinten gekippt auf einer Ebene und gleitet nach oben in die Tiefe."""
        horizont, unten, k, abstand = 40, H + 20, 900.0, 190
        tempo = 188.0 * (len(self.CRAWL) - 1) / 12             # mehr Zeilen: schneller, damit es zur Musik passt
        weg = u * tempo
        for i, zeile in enumerate(self.CRAWL):
            if not zeile:
                continue
            d = weg - i * abstand                          # Abstand der Zeile vom unteren Rand (auf der Ebene)
            if d < -40:
                continue
            f = k / (k + max(0.0, d))
            y = horizont + (unten - horizont) * f
            hell = a * max(0.0, min(1.0, (f - 0.42) * 4)) * min(1.0, (d + 40) / 60)   # ferne Zeilen verblassen
            if hell <= 0.02:
                continue
            # einmal groß setzen, dann stufenlos skalieren: keine Sprünge durch ganzzahlige Schriftgrößen
            if zeile not in self._crawl_bild:
                self._crawl_bild[zeile] = txt(zeile, 60, (255, 214, 110), "titel")
            gross_ = self._crawl_bild[zeile]
            sk = min(f, (W - 80) / gross_.get_width())
            if sk * 60 < 8:
                continue
            im = pygame.transform.smoothscale(gross_, (max(1, round(gross_.get_width() * sk)), max(1, round(gross_.get_height() * sk))))
            im.set_alpha(int(255 * hell))
            s.blit(im, (W / 2 - im.get_width() / 2, y - im.get_height() / 2))

    @staticmethod
    def rampe(t, a, b):
        return max(0.0, min(1.0, (t - a) / (b - a)))

    def zeichnen(self, s):
        t, rp = self.t, self.rampe
        s.fill((4, 6, 16))
        s0, s1 = self.T_SYM
        tempo = 0.25 + 2.2 * rp(t, s0, s0 + 3) * (1 - rp(t, s1 - 1, s1 + 1))           # Warp bei den Formeln
        tempo += 3.0 * rp(t, self.T_ANFLUG - 0.6, self.T_ANFLUG + 0.9) * (1 - rp(t, self.T_TITEL - 0.4, self.T_TITEL + 0.6))
        for x, y, z0 in self.sterne:                            # Sternenflug: Sterne kommen auf die Kamera zu
            z = 1 - ((z0 + t * 0.08 * (1 + tempo)) % 1)
            px, py = W / 2 + x / z * W * 0.25, H / 2 + y / z * H * 0.25
            if 0 <= px < W and 0 <= py < H:
                hell = int(255 * (1 - z))
                lang = 1 + tempo * 18 * (1 - z)
                d = max(1, math.hypot(px - W / 2, py - H / 2))
                dx, dy = (px - W / 2) / d, (py - H / 2) / d
                pygame.draw.line(s, (hell, hell, min(255, hell + 30)), (px, py), (px - dx * lang, py - dy * lang), 2 if z < 0.3 else 1)
        if s0 < t < s1:
            a = min(1, (t - s0) * 1.5, (s1 - t) * 1.5)
            for x, y, z0, c in self.sym:
                z = 1 - ((z0 + (t - s0) * 0.25) % 1)
                px, py = W / 2 + x / z * W * 0.2, H / 2 + y / z * H * 0.2
                blit_txt(s, c, int(18 + 60 * (1 - z)), (px, py), (int(120 * a), int(200 * a), int(255 * a)), "fett", "center")
        b0, b1 = self.T_BUGS
        if b0 < t < b1:                                         # eine Reihe Glitch-Monster marschiert heran
            for k in range(6):
                x = W + 120 - (t - b0) * 330 + k * 150
                im = anim("bug").bild(t + k * 0.13, 90 + (k % 2) * 20, 10)
                s.blit(im, im.get_rect(midbottom=(x, H - 90 - (k % 2) * 30)))
        c0, c1 = self.T_CRAWL
        if c0 < t < c1:
            self.crawl(s, t - c0, min(1, (c1 - t) / 0.8))
        r0, r1 = self.T_RUECK
        if r0 < t < r1:                                         # Rückblick-Bilder zu den Tafeln
            fig = "lupe" if t < 6.1 else "rechnen" if t < 8.1 else "tafel" if t < 10.1 else "kopfrauchen"
            a = min(1, (t - r0) * 2, (r1 - t) * 2)
            im = anim(fig).bild(t, 220, 8).copy()
            im.set_alpha(int(255 * a))
            s.blit(im, im.get_rect(midbottom=(W / 2, H - 60)))
        d0, d1 = self.T_DROIDE
        if d0 < t < d1:                                         # der kleine Droide läuft los
            x = -100 + (t - d0) * 380
            im = anim("laufen").bild(t, 150, 12)
            s.blit(im, im.get_rect(midbottom=(x, H - 90)))
        for a0, a1, txt in self.TAFELN:                         # Texttafeln mit Ein-/Ausblenden
            if a0 <= t <= a1:
                a = min(1, (t - a0) / 0.6, (a1 - t) / 0.6)
                g = int(235 * a)
                y = H / 2 if not (b0 < t < b1 or d0 < t < d1 or r0 < t < r1 or t > self.T_ANFLUG) else H / 2 - 150
                if txt.startswith("Mindestens"):                # über dem heranfliegenden Droiden
                    y = H / 2 - 175
                if txt == "DIE KLAUSUR.":                       # der dramatische Moment
                    wack = math.sin(t * 40) * 4 * max(0, 1 - (t - a0) * 2)
                    blit_txt(s, txt, 96 + int((t - a0) * 6), (W / 2 + wack, y - 30), (int(255 * a), int(70 * a), int(60 * a)),
                             "titel", "center")
                    if t > a0 + 0.7:
                        b = a * min(1, (t - a0 - 0.7) / 0.4)
                        blit_txt(s, "– THE FINAL EXAM –", 44, (W / 2, y + 55), (int(255 * b), int(210 * b), int(90 * b)),
                                 "titel", "center")
                else:
                    px = 50 + int((t - a0) * 2)
                    while px > 24 and font(px, "titel").size(txt)[0] > W - 80:   # lange Tafeln passend verkleinern
                        px -= 2
                    if txt.startswith("Mindestens das zweitwichtigste") and t > a0 + 2.6:   # Nachsatz zum Gag
                        b = min(1, (t - a0 - 2.6) / 0.4, (a1 - t) / 0.6)
                        blit_txt(s, "Ein Spiel, für das sich Schwänzen lohnt.", 32, (W / 2, y + 60),
                                 (int(255 * b), int(200 * b), int(120 * b)), "titel", "center")
                    if txt in self.GETIPPT:                     # Buchstabe für Buchstabe, feste Größe und Position
                        g = 235
                        a = min(1, (a1 - t) / 0.4)
                        g = int(g * a)
                        n = int(len(T(txt)) * min(1, (t - a0) / self.GETIPPT[txt]))
                        if txt not in self._crawl_bild:         # ganze Zeile einmal setzen, dann nur den Anfang zeigen
                            self._crawl_bild[txt] = TEXTBILD(txt, 52, (235, 216, 165), "titel")
                        ganz = self._crawl_bild[txt]
                        fnt = font(52, "titel")
                        bw = fnt.size(T(txt)[:n])[0] if n else 0
                        x0, y0 = W / 2 - ganz.get_width() / 2, y - ganz.get_height() / 2
                        teil = ganz.subsurface((0, 0, min(bw, ganz.get_width()), ganz.get_height())).copy()
                        teil.set_alpha(int(255 * a))
                        s.blit(teil, (x0, y0))
                        if n < len(T(txt)) and int(t * 8) % 2:     # blinkender Cursor in fester Höhe
                            pygame.draw.rect(s, (g, int(g * 0.92), int(g * 0.7)), (x0 + bw + 3, y - 22, 14, 44))
                    else:                                       # stufenlos wachsen (einmal groß gesetzt, dann skaliert)
                        if txt not in self._crawl_bild:
                            self._crawl_bild[txt] = TEXTBILD(txt, 64, (255, 235, 190), "titel")
                        gross_ = self._crawl_bild[txt]
                        sk = min((50 + (t - a0) * 2) / 64, (W - 80) / gross_.get_width())
                        im = pygame.transform.smoothscale(gross_, (round(gross_.get_width() * sk), round(gross_.get_height() * sk)))
                        im.set_alpha(g)
                        s.blit(im, (W / 2 - im.get_width() / 2, y - im.get_height() / 2))
        g0, g1 = self.T_GEWITTER
        if g0 < t < g1 + 0.3:
            self.gewitter(s, t - g0, min(1, (t - g0) * 1.5, (g1 + 0.3 - t) * 3))
        ta, tt = self.T_ANFLUG, self.T_TITEL
        if ta < t <= tt:                                         # der Droide fliegt aus der Tiefe heran
            u = rp(t, ta, ta + 2.2)
            im = anim("fliegen").bild(t, int(40 + 260 * u * u), 10)
            s.blit(im, im.get_rect(center=(W / 2 + math.sin(t * 2) * 30 * (1 - u), H / 2 + 40 - 60 * u)))
        if t > tt:
            self.feuerwerk(s, t - tt)
        if t > tt:                                              # Titel-Knall mit Blitz
            hoch = rp(t, self.T_BESETZUNG - 0.5, self.T_BESETZUNG + 0.2)   # Titel rückt für den Abspann nach oben
            blit_txt(s, "Ein Präsent von Prof. Sabel für seine Studierenden", int(30 - 8 * hoch), (W / 2, 92 - hoch * 70), (235, 216, 165),
                     "titel", "center")
            logo = Logo.holen()
            if hoch < 1:                                        # Teile fallen ein, der heranfliegende Droide wird zum O
                logo.zeichnen(s, (W / 2, 330 - hoch * 250), 820 * (1 - 0.75 * hoch), t - tt, t - tt, (W / 2, H / 2 - 20))
            else:                                               # einzeilig über dem Abspann
                im = logo.skaliert("zeile", logo.zeile, 0.75)
                s.blit(im, im.get_rect(center=(W / 2, 74)))
            if self.T_BESETZUNG < t < self.T_BUEHNE:
                self.besetzung(s, t - self.T_BESETZUNG)
            if t >= self.T_BUEHNE:
                self.buehne(s, t - self.T_BUEHNE)
            if hoch < 1 and t > tt + 0.6:
                a = rp(t, tt + 0.6, tt + 1.4)
                blit_txt(s, "Diskrete Strukturen – das Spiel", 34, (W / 2, 575 - hoch * 250), (int(200 * a * (1 - hoch)), int(220 * a * (1 - hoch)), int(255 * a * (1 - hoch))),
                         "fett", "center")
            if t < tt + 0.5:                                    # weißer Blitz
                blitz = pygame.Surface((W, H), pygame.SRCALPHA)
                blitz.fill((255, 255, 255, int(255 * (1 - (t - tt) / 0.5))))
                s.blit(blitz, (0, 0))
        if t > 0.5:
            blit_txt(s, "Klick oder Taste: überspringen" if t < tt + 0.8 else "Klick oder Taste: los geht's", 20,
                     (W - 20, H - 44), (110, 120, 150), "text", "bottomright")


class Kachel(Knopf):
    """Shop-Kachel: oben Platz für die Vorschau, dann Name (eine Zeile), Beschreibung, ganz unten Preis bzw. Zustand."""
    def __init__(self, rect, name, was, unten, aktion, farbe, aktiv, bild):
        super().__init__(rect, name, aktion, farbe, 21, aktiv)
        self.was, self.unten, self.bild = was, unten, bild

    def einteilen(self):
        """[(Text, Schriftgröße, Schriftart, y)] relativ zur Kachel; Beschreibung so groß, wie sie hineinpasst."""
        r, breite = self.rect, self.rect.width - 20
        teile, oben, boden = [], self.bild + 8, r.height - 32
        px = 21
        while px > 12 and font(px, "fett").size(self.text)[0] > breite:
            px -= 1
        pxu = 18
        while pxu > 12 and font(pxu, "fett").size(self.unten)[0] > breite:
            pxu -= 1
        frei = boden - oben - 28
        zeilen, pxw = [], 17
        if self.was:
            zeilen = umbrechen(self.was, pxw, breite)
            while pxw > 11 and len(zeilen) * pxw * 1.25 > frei:
                pxw -= 1
                zeilen = umbrechen(self.was, pxw, breite)
        hoehe = 28 + len(zeilen) * pxw * 1.25
        y = oben + max(0, (boden - oben - hoehe) / 2)
        teile.append((self.text, px, "fett", y))
        for k, z in enumerate(zeilen):
            teile.append((z, pxw, "text", y + 28 + k * pxw * 1.25))
        teile.append((self.unten, pxu, "fett", r.height - 30))
        return teile

    def layout(self):
        return self.schrift, []                                  # Knopf zeichnet nur die Fläche

    def zeichnen(self, s, ein):
        super().zeichnen(s, ein)
        dy = 3 if ein.gedrueckt(self.rect) and self.aktiv else 0
        streifen = pygame.Rect(self.rect.left + 3, self.rect.bottom - 36 + dy, self.rect.width - 6, 33)     # Preisleiste
        f = self.farbe if self.aktiv else (170, 170, 180)
        pygame.draw.rect(s, tuple(int(c * 0.78) for c in f[:3]), streifen, border_bottom_left_radius=13, border_bottom_right_radius=13)
        for text_, px, art, y in self.einteilen():
            blit_txt(s, text_, px, (self.rect.centerx, self.rect.top + y + dy), WEISS, art, "midtop")


class Shop(Szene):
    REITER = ["Kostüme", "Begleiter", "Optik", "Extras"]

    def __init__(self, app, reiter=0):
        super().__init__(app)
        self.reiter = reiter
        self.aufbauen()

    def aufbauen(self):
        app, sp = self.app, self.app.sp
        self.knoepfe = [Knopf((20, 20, 150, 60), "◀ Menü", lambda: app.wechsel(Titel(app)), GRAU, 24, taste=(pygame.K_ESCAPE,))]
        for i, t_ in enumerate(self.REITER):
            self.knoepfe.append(Knopf((W // 2 - 375 + i * 190, 95, 180, 54), t_, lambda i=i: self.wechsel_reiter(i),
                                      GOLD if i == self.reiter else GRAU, 24))
        spalten = 4                                    # Kachelgröße richtet sich nach dem Platz (auch 4:3)
        bw = min(250, (W - 60 - (spalten - 1) * 20) // spalten)
        x0 = (W - spalten * bw - (spalten - 1) * 20) // 2
        angebote = []                                  # (Name, Beschreibung, Preis/Zustand, Aktion, Vorschau-Figur, möglich)
        kosten = lambda p: f"{p} Bits" if p else "gratis"
        bits = sp.d["bits"]
        if self.reiter == 0:
            for k, name, preis in welten.KOSTUEME:
                if k in sp.d["gekauft"]:
                    angebote.append((name, "", "angezogen ✓" if sp.d["kostuem"] == k else "anziehen",
                                     lambda k=k: self.setzen("kostuem", k), k, True))
                else:
                    angebote.append((name, "", kosten(preis), lambda k=k, p=preis: self.kaufen("gekauft", "kostuem", k, p),
                                     k, bits >= preis))
        elif self.reiter == 1:
            dabei = begleiter_liste(sp)
            for k, name, was, preis in welten.SIDEKICKS:
                if k in sp.d["sidekicks"]:
                    angebote.append((name, was, "dabei ✓" if k in dabei else "mitnehmen",
                                     lambda k=k: self.begleiter_umschalten(k), k, True))
                else:
                    angebote.append((name, was, kosten(preis), lambda k=k, p=preis: self.kaufen("sidekicks", "sidekick", k, p),
                                     k, bits >= preis))
            n = sp.d.get("plaetze", 1)
            if n - 1 < len(welten.PLATZ_PREISE):
                p_ = welten.PLATZ_PREISE[n - 1]
                angebote.append((f"{n + 1}. Begleiter-Platz", "mehrere Begleiter gleichzeitig mitnehmen", kosten(p_),
                                 lambda p_=p_: self.extra("plaetze", p_), None, bits >= p_))
        elif self.reiter == 2:
            for liste, feld in ((welten.THEMEN, "thema"), (welten.SPUREN, "spur")):
                for k, name, preis in liste:
                    if k in sp.d["optik"]:
                        angebote.append((name, "", "aktiv ✓" if sp.d[feld] == k else "aktivieren",
                                         lambda k=k, f=feld: self.setzen(f, k), (feld, k), True))
                    else:
                        angebote.append((name, "", kosten(preis), lambda k=k, p=preis, f=feld: self.kaufen("optik", f, k, p),
                                         (feld, k), bits >= preis))
        else:
            sp.d.setdefault("anruf", 0)
            for feld, name, was, preis in (("joker", "Joker 50:50", "streicht bis zu 2 falsche Antworten", 80),
                                           ("chance", "Zweite Chance", "1 Fehler ohne Herzverlust", 150),
                                           ("booster", "Bit-Booster", "nächstes Level: Bits ×2", 200),
                                           ("anruf", "Anruf-Joker", "Turi hilft dir weiter", 120)):
                angebote.append((name, f"{was}\n(du hast {sp.d.get(feld, 0)})", kosten(preis),
                                 lambda f=feld, p=preis: self.extra(f, p), None, bits >= preis))
            if sp.d["herzen"] < 6:
                p = 300 * (sp.d["herzen"] - 2)
                angebote.append(("+1 Herz", "ein Herz mehr in jedem Level", kosten(p), lambda p=p: self.extra("herzen", p), None, bits >= p))
        self.vorschau = []
        reihen = max(1, math.ceil(len(angebote) / spalten))
        bh = min(225 if self.reiter == 1 else 160, (H - 170 - 20 - (reihen - 1) * 16) // reihen)      # alle Reihen sichtbar
        for i, (name, was, unten, akt, fig, ok) in enumerate(angebote):
            x, y = x0 + (i % spalten) * (bw + 20), 170 + (i // spalten) * (bh + 16)
            bild = 72 if isinstance(fig, tuple) else 80 if was and fig else 70 if fig else 0
            k = Kachel((x, y, bw, bh), name, was, unten, akt, GOLD if ok else GRAU, ok, bild)
            self.knoepfe.append(k)
            if isinstance(fig, tuple):
                self.vorschau.append((k, fig))
            elif fig:
                self.vorschau.append((k, "laufen" if fig == "standard" else welten.SIDEKICK_FIGUR.get(fig, fig)))

    def wechsel_reiter(self, i):
        self.reiter = i
        self.aufbauen()

    def begleiter_umschalten(self, k):
        sp = self.app.sp
        dabei = begleiter_liste(sp)
        if k in dabei:
            dabei.remove(k)
        else:
            dabei.append(k)
            dabei = dabei[-sp.d.get("plaetze", 1):]           # zu viele: der älteste geht
        sp.d["begleiter"] = dabei
        sp.d["sidekick"] = dabei[0] if dabei else None
        sp.sichern()
        self.aufbauen()

    def setzen(self, feld, wert):
        self.app.sp.d[feld] = wert
        self.app.sp.sichern()
        self.aufbauen()

    def kaufen(self, liste, feld, k, preis):
        sp = self.app.sp
        sp.d["bits"] -= preis
        sp.d[liste].append(k)
        if feld == "sidekick":
            self.app.klang.spiel("tor")
            return self.begleiter_umschalten(k)
        sp.d[feld] = k
        sp.sichern()
        self.app.klang.spiel("tor")
        self.aufbauen()

    def extra(self, was, preis):
        sp = self.app.sp
        sp.d["bits"] -= preis
        sp.d[was] = sp.d.get(was, 1 if was == "plaetze" else 0) + 1
        sp.sichern()
        self.app.klang.spiel("richtig")
        self.aufbauen()

    def update(self, dt):
        super().update(dt)
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)

    def zeichnen(self, s):
        himmel(s, GOLD, self.t * 30)
        blit_txt(s, "Shop", 54, (W // 2, 18), schrift_farbe(), "titel", "midtop")
        blit_txt(s, f"Bits: {self.app.sp.d['bits']}", 30, (W - 80, 30), schrift_farbe(), "fett", "topright")
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)
        for k, fig in self.vorschau:
            if isinstance(fig, tuple):
                self.optik_vorschau(s, k.rect, *fig)
                continue
            im = anim(fig).bild(self.t, k.bild - 8, 8)
            s.blit(im, (k.rect.centerx - im.get_width() // 2, k.rect.top + 8))

    _himmel_cache = {}

    def optik_vorschau(self, s, rect, feld, k):
        """Mini-Vorschau im Shop: Himmel des Themas bzw. LEMMA mit der Lauf-Spur."""
        box = pygame.Rect(rect.left + 12, rect.top + 8, rect.width - 24, 64)
        if feld == "thema":
            bild = self._himmel_cache.get(k)
            if bild is None:
                alt = THEMA["id"]
                THEMA["id"] = k
                gross = pygame.Surface((W, H))
                himmel(gross, (47, 111, 220), 0)
                THEMA["id"] = alt
                bild = pygame.transform.smoothscale(gross, (box.width, int(box.width * H / W)))
                self._himmel_cache[k] = bild
            s.set_clip(box)
            s.blit(bild, (box.left, box.centery - bild.get_height() // 2))
            s.set_clip(None)
        else:
            pygame.draw.rect(s, (40, 50, 90), box)
            x0 = box.left + 30 + (self.t * 60) % (box.width - 60)
            for j in range(8):
                x, y = x0 - 10 - j * 9, box.bottom - 14 - (j * 7) % 22
                if x < box.left + 4:
                    continue
                a_ = 1 - j / 8
                if k == "funken":
                    pygame.draw.circle(s, (255, int(160 + 90 * a_), 40), (int(x), int(y)), max(1, int(4 * a_)))
                elif k == "binaer":
                    blit_txt(s, "01"[j % 2], 14, (x, y), (60, 200, 90), "mono", "center")
                elif k == "regenbogen":
                    pygame.draw.circle(s, pygame.Color.from_hsva(int((self.t * 200 + j * 40) % 360), 80, 100, 100), (int(x), int(y)), max(2, int(6 * a_)))
            im = anim("laufen").bild(self.t, 50, 10)
            s.blit(im, im.get_rect(midbottom=(x0, box.bottom - 2)))
        pygame.draw.rect(s, WEISS, box, 2)


WELT_SYMBOLE = {"logik": "∧∨¬→↔", "mengen": "∪∩∈⊆∅", "relationen": "≤≡∼→∘", "beweise": "∎∀∃→ℕ",
                "graphen": "●—○◇△", "algebra": "∘⁻¹eℤ+"}


def _heller(f, k):
    return tuple(min(255, int(c + (255 - c) * k)) for c in f)


def _dunkler(f, k):
    return tuple(int(c * (1 - k)) for c in f)


def karte_zeichnen(s, rect, w, lv, art, t):
    """Sammelkarte im Trading-Card-Stil: Verlauf in Weltfarbe, Symbol-Wasserzeichen, Bildfenster mit Figur,
    Namensbanner, Fußzeile mit Seltenheit; Holo = Regenbogenrand und wandernder Glanzstreifen."""
    f = w["farbe"]
    karte = pygame.Surface(rect.size, pygame.SRCALPHA)
    kr = karte.get_rect()
    for y in range(kr.height):                       # Verlauf
        u = y / kr.height
        pygame.draw.line(karte, _heller(f, 0.55 - 0.45 * u) if u < 0.5 else _dunkler(f, (u - 0.5) * 0.5), (0, y), (kr.width, y))
    sym = WELT_SYMBOLE.get(w["id"], "∎")
    for k in range(14):                              # Wasserzeichen
        x, y = (k * 67) % kr.width, (k * 113) % kr.height
        blit_txt(karte, sym[k % len(sym)], 34, (x, y), _heller(f, 0.75), "fett", "center")
    maske = pygame.Surface(rect.size, pygame.SRCALPHA)
    pygame.draw.rect(maske, (255, 255, 255, 255), kr, border_radius=16)
    karte.blit(maske, (0, 0), special_flags=pygame.BLEND_RGBA_MIN)
    s.blit(karte, rect.topleft)
    # Bildfenster
    fenster = pygame.Rect(rect.x + 14, rect.y + 46, rect.width - 28, int(rect.height * 0.5))
    pygame.draw.rect(s, _heller(f, 0.85), fenster, border_radius=10)
    alt_clip = s.get_clip()
    s.set_clip(fenster.clip(alt_clip) if alt_clip else fenster)
    for k in range(6):
        pygame.draw.circle(s, _heller(f, 0.7), fenster.center, int(fenster.height * (0.2 + k * 0.12)), 2)
    s.set_clip(alt_clip)
    pygame.draw.rect(s, _dunkler(f, 0.3), fenster, 3, border_radius=10)
    im = anim(welten.KARTENFIGUR[w["id"]]).bild(t, fenster.height * 0.92, 6)
    s.blit(im, im.get_rect(midbottom=(fenster.centerx, fenster.bottom - 2)))
    # Kopfbanner
    kopf = pygame.Rect(rect.x + 10, rect.y + 10, rect.width - 20, 30)
    pygame.draw.rect(s, _dunkler(f, 0.25), kopf, border_radius=8)
    px = passender_text(w["name"].upper(), 18, rect.width - 70, "fett")
    blit_txt(s, w["name"].upper(), px, (kopf.left + 10, kopf.centery), WEISS, "fett", "midleft")
    blit_txt(s, lv[0], 14, (kopf.right - 8, kopf.centery), _heller(f, 0.7), "fett", "midright")
    # Namensbanner
    band = pygame.Rect(rect.x + 8, fenster.bottom + 8, rect.width - 16, int(rect.height * 0.2))
    pygame.draw.rect(s, CREME, band, border_radius=10)
    pygame.draw.rect(s, _dunkler(f, 0.2), band, 2, border_radius=10)
    pxn = passender_text(lv[1], 22, band.width - 16, "titel")
    zeilen = umbrechen(lv[1], max(pxn, 16), band.width - 16, "titel")[:2]
    for i, z in enumerate(zeilen):
        blit_txt(s, z, max(pxn, 16), (band.centerx, band.centery + (i - (len(zeilen) - 1) / 2) * (pxn + 4)), NAVY, "titel", "center")
    # Fuß: Seltenheit
    pygame.draw.rect(s, _dunkler(f, 0.35), (rect.x + 30, rect.bottom - 28, rect.width - 60, 24), border_radius=12)
    blit_txt(s, "★ HOLO ★" if art == "holo" else "● normal", 14, (rect.centerx, rect.bottom - 16),
             GOLD if art == "holo" else WEISS, "fett", "center")
    if art == "holo":
        for i in range(6):                           # Regenbogenrand
            c = pygame.Color(0)
            c.hsva = ((t * 90 + i * 60) % 360, 70, 100, 100)
            pygame.draw.rect(s, c, rect.inflate(-i * 2, -i * 2), 2, border_radius=16)
        glanz = pygame.Surface(rect.size, pygame.SRCALPHA)   # wandernder Glanzstreifen
        x = (t * 160) % (rect.width * 2.5) - rect.width * 0.5
        pygame.draw.polygon(glanz, (255, 255, 255, 70), [(x, 0), (x + 40, 0), (x - rect.height * 0.4 + 40, rect.height),
                                                         (x - rect.height * 0.4, rect.height)])
        glanz.blit(maske, (0, 0), special_flags=pygame.BLEND_RGBA_MIN)
        s.blit(glanz, rect.topleft)
    else:
        pygame.draw.rect(s, _dunkler(f, 0.35), rect, 5, border_radius=16)


URKUNDEN = [(w["id"], f"Meister:in der {w['name']}" if w["name"] in ("Logik", "Algebra") else f"Meister:in der {w['name']}",
             f"hat den Klausur-Boss der Welt {w['name']} besiegt") for w in welten.WELTEN] + \
           [("klausurbereit", "Klausurbereit", "hat den Klausur-Sprint Diskrete Strukturen mit mindestens 80 % geschafft"),
            ("gesamtsieg", "Droid Examiner gemeistert", "hat alle Level und alle Klausur-Bosse geschafft – bei über 50 % Klausur-Bereitschaft")]


def spiel_geschafft(sp):
    """Ziel des Spiels: alle Level (mit Sternen), alle Welt-Bosse besiegt und Klausur-Bereitschaft über 50 %."""
    alle_level = all(sp.d["sterne"].get(lv[0], 0) > 0 for w in welten.WELTEN for lv in w["level"])
    alle_bosse = all(w["id"] in sp.d["urkunden"] for w in welten.WELTEN)
    return alle_level and alle_bosse and sp.bereitschaft() > 0.5


URKUNDEN_MOTIV = {  # Welt-ID -> (Farbe, Figur, Leitspruch)
    "logik": ((47, 111, 220), "gluehbirne", "Wer A sagt, muss nicht B sagen – außer bei A → B."),
    "mengen": ((240, 138, 36), "lupe", "Für dich ist keine Menge zu groß – nicht mal die leere."),
    "relationen": ((40, 160, 140), "rechnen", "Reflexiv, symmetrisch, transitiv – und souverän."),
    "beweise": ((200, 60, 60), "denken", "Was zu beweisen war: ∎"),
    "graphen": ((30, 150, 110), "idee", "Jede Kante genau einmal – und keine Ecke ausgelassen."),
    "algebra": ((150, 70, 200), "tafel", "Neutral bleiben, invers denken, assoziativ handeln."),
    "klausurbereit": ((200, 150, 20), "jubeln", "Bereit für DIE KLAUSUR."),
    "gesamtsieg": ((190, 140, 20), "jubeln", "LEMMA ist stolz auf dich. Jetzt: DIE KLAUSUR!"),
}


def urkunde_bild(titel, text_, datum, breite=1200, uid=None, name=""):
    """Individuelle Urkunde je Welt: Weltfarbe, Symbol-Bordüre, Siegel, Figur, Leitspruch, Spielername."""
    h = int(breite * 0.707)
    w = next((x for x in welten.WELTEN if x["id"] == uid), None)
    farbe, figur, spruch = URKUNDEN_MOTIV.get(uid, (GOLD, "jubeln", ""))
    if w:
        farbe = w["farbe"]
    im = pygame.Surface((breite, h))
    im.fill((252, 248, 236))
    sym = WELT_SYMBOLE.get(uid, "★∎∀∃")
    for k in range(60):                              # zartes Wasserzeichen
        blit_txt(im, sym[k % len(sym)], 40, ((k * 97) % breite, (k * 61) % h), _heller(farbe, 0.88), "fett", "center")
    pygame.draw.rect(im, farbe, (14, 14, breite - 28, h - 28), 12, border_radius=22)
    pygame.draw.rect(im, GOLD, (34, 34, breite - 68, h - 68), 3, border_radius=16)
    for k in range(0, breite - 120, 46):             # Symbol-Bordüre oben/unten
        blit_txt(im, sym[(k // 46) % len(sym)], 22, (70 + k, 52), farbe, "fett", "center")
        blit_txt(im, sym[(k // 46 + 2) % len(sym)], 22, (70 + k, h - 52), farbe, "fett", "center")
    blit_txt(im, "URKUNDE", 84, (breite // 2, 72), farbe, "titel", "midtop")
    blit_txt(im, "The Droid Examiner · Diskrete Strukturen", 26, (breite // 2, 172), GRAU, "fett", "midtop")
    wer = name.strip() if name and name.strip() else "Dieser Droide"
    blit_txt(im, wer, passender_text(wer, 52, breite - 300, "titel"), (breite // 2, 220), NAVY, "titel", "midtop")
    blit_txt(im, text_, passender_text(text_, 32, breite - 200), (breite // 2, 292), NAVY, "text", "midtop")
    blit_txt(im, titel, passender_text(titel, 64, breite - 200, "titel"), (breite // 2, 345), farbe, "titel", "midtop")
    if spruch:
        blit_txt(im, f"„{spruch}“", passender_text(spruch, 26, breite - 520), (breite // 2, 430), GRAU, "text", "midtop")
    blit_txt(im, f"am {datum}", 28, (breite // 2, 480), NAVY, "text", "midtop")
    # Unterschrift
    pygame.draw.line(im, NAVY, (breite // 2 - 170, h - 110), (breite // 2 + 170, h - 110), 2)
    blit_txt(im, "LEMMA, Chef-Prüfdroide", 20, (breite // 2, h - 100), GRAU, "fett", "midtop")
    # Siegel
    sx, sy = breite - 170, h - 170
    for k in range(24):
        w_ = k / 24 * 2 * math.pi
        pygame.draw.circle(im, _dunkler(farbe, 0.2), (int(sx + math.cos(w_) * 92), int(sy + math.sin(w_) * 92)), 14)
    pygame.draw.circle(im, farbe, (sx, sy), 90)
    pygame.draw.circle(im, GOLD, (sx, sy), 76, 4)
    blit_txt(im, sym[0], 70, (sx, sy - 6), WEISS, "fett", "center")
    blit_txt(im, "GEPRÜFT", 16, (sx, sy + 46), WEISS, "fett", "center")
    fig = anim(figur).bild(0.4, 230, 10)
    im.blit(fig, (60, h - 290))
    return im


def bild_speichern(im, name):
    """Desktop: Datei in dsrun/urkunden/; Browser: Download über einen data:-Link."""
    try:
        if WEB:
            import base64
            import platform
            pfad = "/tmp/" + name
            pygame.image.save(im, pfad)
            with open(pfad, "rb") as f:
                daten = base64.b64encode(f.read()).decode()
            a = platform.window.document.createElement("a")
            a.href = "data:image/png;base64," + daten
            a.download = name
            a.click()
            return "Download gestartet"
        ordner = os.path.join(HERE, "urkunden")
        os.makedirs(ordner, exist_ok=True)
        pfad = os.path.join(ordner, name)
        pygame.image.save(im, pfad)
        return "Gespeichert: " + pfad
    except Exception as e:
        return f"Speichern fehlgeschlagen: {e}"


WF = aufgaben.WF
menge = aufgaben.menge
GRUNDKURS_GENS = {"L0_junktor", "L0_junktor_zeile", "L1_auswerten", "L1_implikation", "L1_zeilen"}
JUNKTOREN = [  # Zeichen, Name, gesprochen, Funktion, Merksatz
    ("¬", "Negation", "nicht A", lambda a, b: not a, "¬A dreht den Wahrheitswert um."),
    ("∧", "Konjunktion", "A und B", lambda a, b: a and b, "A ∧ B ist nur wahr, wenn BEIDE wahr sind."),
    ("∨", "Disjunktion", "A oder B", lambda a, b: a or b, "A ∨ B ist wahr, wenn MINDESTENS EINES wahr ist."),
    ("→", "Implikation", "wenn A, dann B", lambda a, b: (not a) or b,
     "A → B ist nur falsch, wenn A wahr und B falsch ist."),
    ("↔", "Äquivalenz", "A genau dann, wenn B", lambda a, b: a == b, "A ↔ B ist wahr, wenn A und B GLEICH sind."),
]


class Angebot(Szene):
    """Overlay im Level: Grundkurs anbieten, wenn die Junktoren noch wackeln."""

    def __init__(self, app, level):
        super().__init__(app)
        self.level = level
        p = pygame.Rect(W // 2 - 420, 150, 840, 400)
        self.panel = p
        self.knoepfe = [Knopf((p.left + 50, p.bottom - 110, 360, 80), "Kalibrieren", self.start, GRUEN, 30),
                        Knopf((p.right - 410, p.bottom - 110, 360, 80), "Weiterspielen", self.zu, GRAU, 30,
                              taste=(pygame.K_ESCAPE,))]

    def start(self):
        self.app.wechsel(Grundkurs(self.app))

    def zu(self):
        self.app.overlay.pop()

    def update(self, dt):
        super().update(dt)
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)

    def zeichnen(self, s):
        dunkel = pygame.Surface((W, H), pygame.SRCALPHA)
        dunkel.fill((0, 0, 0, 140))
        s.blit(dunkel, (0, 0))
        p = self.panel
        pygame.draw.rect(s, CREME, p, border_radius=24)
        pygame.draw.rect(s, (47, 168, 79), p, 6, border_radius=24)
        blit_txt(s, "⚠ Diagnose: Junktor-Modul instabil", 44, (p.centerx, p.top + 25), (47, 168, 79), "titel", "midtop")
        textblock(s, "Piep! Meine Sensoren melden: ¬ ∧ ∨ → ↔ wackeln noch. Geheimes Kalibrierungsprogramm "
                     "gefunden – 3 Minuten, jeder Junktor einzeln mit Wahrheitstabelle. Danach geht's hier weiter.", 28,
                  pygame.Rect(p.left + 50, p.top + 110, p.width - 280, 200))
        s.blit(anim("tafel").bild(self.t, 220, 6), (p.right - 230, p.top + 95))
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


class Grundkurs(Szene):
    """Junktoren einzeln: erst mit Tabelle, dann ohne. Weiter, wenn 3 in Folge ohne Tabelle richtig sind."""

    def __init__(self, app):
        super().__init__(app)
        self.musik = "quiz"
        self.nr = 0                      # welcher Junktor
        self.r = neuer_zufall()
        self.neuer_junktor()

    def neuer_junktor(self):
        self.mit_tabelle = 2             # die ersten 2 Fragen mit sichtbarer Tabelle
        self.serie = 0
        self.rueckmeldung = None
        self.frage()

    def frage(self):
        self.a, self.b = self.r.random() < 0.5, self.r.random() < 0.5
        z, name, sprich, f, merk = JUNKTOREN[self.nr]
        self.loesung = f(self.a, self.b)
        p = pygame.Rect(60, 40, W - 120, H - 80)
        self.knoepfe = [Knopf((20, 20 + H - 100, 160, 60), "◀ Ende", lambda: self.app.wechsel(Karte(self.app)), GRAU, 22,
                              taste=(pygame.K_ESCAPE,)),
                        Knopf((W // 2 - 330, H - 150, 300, 90), "w (wahr)", lambda: self.antwort(True), GRUEN, 34,
                              taste=(pygame.K_w, pygame.K_t, pygame.K_1)),
                        Knopf((W // 2 + 30, H - 150, 300, 90), "f (falsch)", lambda: self.antwort(False), ROT, 34,
                              taste=(pygame.K_f, pygame.K_2)),
                        Knopf((W - 330, 60, 280, 60), "▶ Video: Wahrheitstafel",
                              lambda: oeffnen(welten.VIDEO.format("40-wahrheitstafel-polka")), (138, 79, 209), 20)]

    def antwort(self, x):
        z, name, sprich, f, merk = JUNKTOREN[self.nr]
        ok = x == self.loesung
        ausdruck = f"¬{WF(self.a)}" if z == "¬" else f"{WF(self.a)} {z} {WF(self.b)}"
        self.rueckmeldung = (ok, f"{'Richtig' if ok else 'Nicht ganz'}: {ausdruck} = {WF(self.loesung)}.  {merk}")
        self.app.klang.spiel("richtig" if ok else "falsch")
        if self.mit_tabelle > 0:
            self.mit_tabelle -= 1
        else:
            self.serie = self.serie + 1 if ok else 0
            if not ok:
                self.mit_tabelle = 1     # nach einem Fehler einmal wieder mit Tabelle
        if self.serie >= 3:
            self.nr += 1
            self.app.sp.d["bits"] += 10
            if self.nr >= len(JUNKTOREN):
                self.app.sp.abzeichen("Junktoren-Grundkurs")
                self.app.sp.d["basis_fehler"] = 0
                self.app.sp.sichern()
                return self.app.wechsel(GrundkursFertig(self.app))
            self.neuer_junktor()
            self.rueckmeldung = (True, f"Super – {JUNKTOREN[self.nr - 1][1]} sitzt! Weiter mit {JUNKTOREN[self.nr][1]}.")
            return
        self.frage()

    def update(self, dt):
        super().update(dt)
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)

    def zeichnen(self, s):
        himmel(s, (47, 168, 79), self.t * 20)
        z, name, sprich, f, merk = JUNKTOREN[self.nr]
        blit_txt(s, f"Kalibrierung Junktor-Modul  {self.nr + 1}/{len(JUNKTOREN)}", 26, (40, 70), schrift_farbe(), "fett")
        blit_txt(s, f"{z}  {name}", 60, (W // 2, 110), NAVY, "fett", "midtop")
        blit_txt(s, f"gesprochen: „{sprich}“", 28, (W // 2, 190), GRAU, "fett", "midtop")
        # Wahrheitstabelle
        if self.mit_tabelle > 0:
            zeilen = [(a, None) for a in (False, True)] if z == "¬" else \
                [(a, b) for a in (False, True) for b in (False, True)]
            x0, y0 = W // 2 - 520, 250
            kopf = ["A", "¬A"] if z == "¬" else ["A", "B", f"A {z} B"]
            for j, k_ in enumerate(kopf):
                blit_txt(s, k_, 30, (x0 + 40 + j * 110, y0), NAVY, "fett", "center")
            for i, (a, b) in enumerate(zeilen):
                werte = [a, f(a, b)] if z == "¬" else [a, b, f(a, b)]
                for j, v in enumerate(werte):
                    blit_txt(s, WF(v), 30, (x0 + 40 + j * 110, y0 + 45 + i * 40),
                             GRUEN if (j == len(werte) - 1 and v) else (ROT if j == len(werte) - 1 else NAVY),
                             "mono", "center")
        else:
            blit_txt(s, "Jetzt ohne Tabelle!", 28, (W // 2 - 520 + 150, 300), GRAU, "fett", "center")
        # Frage
        frage = f"A = {WF(self.a)}.   Was ist  ¬A ?" if z == "¬" else f"A = {WF(self.a)},  B = {WF(self.b)}.   Was ist  A {z} B ?"
        blit_txt(s, frage, 38, (W // 2 + 200, 330), NAVY, "fett", "center")
        if self.mit_tabelle <= 0:
            blit_txt(s, "●" * self.serie + "○" * (3 - self.serie), 34, (W // 2 + 200, 400), (47, 168, 79), "fett", "center")
        if self.rueckmeldung:
            ok, t_ = self.rueckmeldung
            textblock(s, t_, 24, pygame.Rect(W // 2 - 520, 460, 1040, 80), GRUEN if ok else ROT, zentriert=True)
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


class GrundkursFertig(Szene):
    def __init__(self, app):
        super().__init__(app)
        self.knoepfe = [Knopf((W // 2 - 200, H - 140, 400, 84), "Zurück ins Spiel", lambda: app.wechsel(Karte(app)), GRUEN, 32,
                              taste=(pygame.K_RETURN, pygame.K_SPACE))]

    def update(self, dt):
        super().update(dt)
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)

    def zeichnen(self, s):
        himmel(s, (47, 168, 79), self.t * 30)
        blit_txt(s, "Kalibrierung abgeschlossen!", 64, (W // 2, 90), schrift_farbe(), "titel", "midtop")
        blit_txt(s, "¬  ∧  ∨  →  ↔  sitzen jetzt.  +50 Bits, Abzeichen „Junktoren-Grundkurs“", 28, (W // 2, 190),
                 NAVY, "fett", "midtop")
        im = anim("jubeln").bild(self.t, 280, 10)
        s.blit(im, im.get_rect(midbottom=(W // 2, H - 170)))
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


class Menue(Szene):
    """Untermenü mit großen, beschrifteten Einträgen (Trainieren, Optionen)."""

    def __init__(self, app, art):
        super().__init__(app)
        self.art = art
        self.aufbauen()

    def eintraege(self):
        app, sp = self.app, self.app.sp
        if self.art == "trainieren":
            return [("Training", "10 Aufgaben, gezielt deine Schwächen", lambda: app.wechsel(Quiz(app, "training")),
                     (47, 111, 220)),
                    ("Klausur-Sprint", "Endlevel: eine ganze Klausur im Schnelldurchlauf",
                     lambda: app.wechsel(Quiz(app, "pruefung")), ROT),
                    ("Bonus-Modi", "Speedrun, Endlos, Boss-Rush – mit Rekorden", lambda: app.wechsel(Bonus(app)),
                     (200, 50, 50)),
                    ("Erfolge", "Deine Abzeichen und Statistik", lambda: app.wechsel(Erfolge(app)), NAVY)]
        st = "Wischen: halten läuft, tippen springt, 2× tippen duckt" \
            if sp.d.get("steuerung", "wischen") == "wischen" else "Knöpfe: ◀ ▶ Sprung Ducken"
        name = sp.d.get("name") or "noch keiner"
        return [("Sprache / Language", "Deutsch · tap for English" if sp.d.get("sprache") != "en" else "English · tap for Deutsch",
                 self.sprache_um, (47, 168, 79)),
                ("Spielername", f"{name} – steht auf deinen Urkunden",
                 lambda: app.wechsel(NamenEingabe(app)), (138, 79, 209)),
                ("Spielstand", "als Datei speichern oder laden (Browserwechsel)",
                 lambda: app.wechsel(SpielstandDatei(app)), (190, 110, 40)),
                ("Tutorial", "Steuerung und Spielprinzip nochmal üben", lambda: app.wechsel(Tutorial(app)), (47, 111, 220)),
                ("Intro", "Den Trailer nochmal ansehen", lambda: app.wechsel(Studio(app, lambda: app.wechsel(Intro(app)))), NAVY)] + \
            ([("Siegerehrung", "Pokal und Abspann nochmal ansehen", lambda: app.wechsel(Finale(app)), (190, 140, 20))]
             if "gesamtsieg" in sp.d["urkunden"] or sp.d.get("god") else []) + [
                ("Handy-Steuerung", st, self.steuerung, GRAU),
                ("Ton", "an" if self.app.klang.an else "aus", self.ton, GRAU),
                ("Ton-Knopf", f"{TON_ECKEN[sp.d.get('ton_ecke', 'or')]}, "
                 f"{TON_ABSTAND[sp.d.get('ton_abstand', 'normal')][0]} · antippen zum Wechseln", self.ton_knopf, GRAU),
                ("Darstellung", {"auto": "automatisch (wie das System)", "hell": "hell", "dunkel": "dunkel"}
                 [sp.d.get("darstellung", "auto")] + " · antippen zum Wechseln", self.darstellung, GRAU),
                ("Musik & Lautstärke", {"standard": "Musik: Standard", "ruhig": "Musik: ruhig", "aus": "nur Effekte"}
                 [self.app.klang.stil] + " · Schieberegler", lambda: app.wechsel(Lautstaerke(app)), GRAU)]

    def ton_knopf(self):
        """Durchschalten: erst Abstand (Rand → normal → innen), dann die nächste Ecke."""
        d = self.app.sp.d
        ab = list(TON_ABSTAND)
        i = ab.index(d.get("ton_abstand", "normal"))
        if i + 1 < len(ab):
            d["ton_abstand"] = ab[i + 1]
        else:
            d["ton_abstand"] = ab[0]
            ek = list(TON_ECKEN)
            d["ton_ecke"] = ek[(ek.index(d.get("ton_ecke", "or")) + 1) % len(ek)]
        self.app.sp.sichern()
        self.aufbauen()

    def musik_um(self):
        k = self.app.klang
        k.musik_an = not k.musik_an
        k.lautstaerke_setzen()
        self.app.sp.d["musik"] = k.musik_an
        self.app.sp.sichern()
        self.aufbauen()

    def aufbauen(self):
        self.knoepfe = [Knopf((20, 20, 150, 60), "◀ Menü", lambda: self.app.wechsel(Titel(self.app)), GRAU, 24,
                              taste=(pygame.K_ESCAPE,))]
        e = self.eintraege()
        spalten = 2 if len(e) > 5 else 1                       # viele Einträge: zwei Spalten, mit Rand nach unten
        zeilen = -(-len(e) // spalten)
        hoehe = min(112, (H - 170) // zeilen - 14)
        breite = min(800, W - 80) if spalten == 1 else min(560, (W - 80) // 2)   # passt auch bei 4:3 (W = 1100)
        for i, (t_, info, akt, farbe) in enumerate(e):
            sp_, ze = (i % spalten, i // spalten)
            x = W // 2 - breite // 2 if spalten == 1 else W // 2 - breite - 10 + sp_ * (breite + 20)
            self.knoepfe.append(Knopf((x, 110 + ze * (hoehe + 14), breite, hoehe), f"{t_}\n{info}", akt, farbe, 26 if hoehe > 90 and spalten == 1 else 21))

    def steuerung(self):
        sp = self.app.sp
        sp.d["steuerung"] = "knoepfe" if sp.d.get("steuerung", "wischen") == "wischen" else "wischen"
        sp.sichern()
        self.aufbauen()

    def sprache_um(self):
        sp = self.app.sp
        sp.d["sprache"] = "de" if sp.d.get("sprache") == "en" else "en"
        sprache.AN[0] = sp.d["sprache"] == "en"
        sp.sichern()
        self.aufbauen()

    def darstellung(self):
        sp = self.app.sp
        reihe = ["auto", "hell", "dunkel"]
        sp.d["darstellung"] = reihe[(reihe.index(sp.d.get("darstellung", "auto")) + 1) % 3]
        sp.sichern()
        self.aufbauen()

    def ton(self):
        self.app.klang.umschalten()
        self.app.sp.d["ton"] = self.app.klang.an
        self.app.sp.sichern()
        self.aufbauen()

    def update(self, dt):
        super().update(dt)
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)

    def zeichnen(self, s):
        himmel(s, (47, 111, 220), self.t * 30)
        blit_txt(s, "Trainieren" if self.art == "trainieren" else "Optionen", 54, (W // 2, 18), schrift_farbe(),
                 "titel", "midtop")
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


class Lautstaerke(Szene):
    """Schieberegler für Musik und Effekte, Musik-Stil wählen (Standard / ruhig / aus)."""
    BESCHREIBUNG = {"standard": "Standard: Jede Welt hat ihre eigene Musik.",
                    "ruhig": "Ruhig: entspannte Klaviermusik für konzentriertes Lernen.",
                    "aus": "Aus: keine Musik, nur Effekte."}

    def __init__(self, app):
        super().__init__(app)
        self.zieh = None
        self.knoepfe = [Knopf((20, 20, 150, 60), "◀ Zurück", self.zurueck, GRAU, 24, taste=(pygame.K_ESCAPE,))]
        for i, (stil, txt_) in enumerate((("standard", "Standard"), ("ruhig", "Ruhig"), ("aus", "Aus"))):
            self.knoepfe.append(Knopf((W / 2 - 390 + i * 270, 470, 240, 80), txt_, lambda s_=stil: self.stil(s_),
                                      GRAU, 30))

    def regler(self):
        return {"vol_musik": pygame.Rect(W / 2 - 300, 200, 600, 30), "vol_fx": pygame.Rect(W / 2 - 300, 330, 600, 30)}

    def stil(self, s_):
        self.app.klang.stil_setzen(s_)
        self.app.sp.d["musik_stil"] = s_
        self.app.sp.d["musik"] = s_ != "aus"
        self.app.sp.sichern()

    def zurueck(self):
        self.app.sp.sichern()
        self.app.wechsel(Menue(self.app, "optionen"))

    def update(self, dt):
        super().update(dt)
        e, k = self.app.ein, self.app.klang
        for p in e.tipps:
            for name, r_ in self.regler().items():
                if r_.inflate(40, 50).collidepoint(p):
                    self.zieh = name
        if not e.zeiger:
            if self.zieh == "vol_fx":
                k.spiel("bit")                           # Probeklang beim Loslassen
            self.zieh = None
        if self.zieh:
            p = next(iter(e.zeiger.values()))
            r_ = self.regler()[self.zieh]
            v = max(0.0, min(1.0, (p[0] - r_.left) / r_.width))
            setattr(k, self.zieh, v)
            self.app.sp.d[self.zieh] = v
            k.lautstaerke_setzen()
        for ev in e.tasten:                              # Tastatur: ↑↓ Musik, ←→ Effekte
            for name, plus, minus in (("vol_musik", pygame.K_UP, pygame.K_DOWN), ("vol_fx", pygame.K_RIGHT, pygame.K_LEFT)):
                if ev.key in (plus, minus):
                    v = max(0.0, min(1.0, getattr(k, name) + (0.1 if ev.key == plus else -0.1)))
                    setattr(k, name, v)
                    self.app.sp.d[name] = v
                    k.lautstaerke_setzen()
                    if name == "vol_fx":
                        k.spiel("bit")
        knoepfe_pruefen(self.knoepfe, e, k)

    def zeichnen(self, s):
        himmel(s, (47, 111, 220), self.t * 30)
        k = self.app.klang
        tafel = pygame.Rect(W / 2 - 460, 110, 920, 540)              # helle Tafel: dunkle Schrift immer lesbar
        pygame.draw.rect(s, CREME, tafel, border_radius=22)
        pygame.draw.rect(s, (47, 111, 220), tafel, 4, border_radius=22)
        blit_txt(s, "Musik & Lautstärke", 54, (W // 2, 18), schrift_farbe(), "titel", "midtop")
        for (name, r_), titel in zip(self.regler().items(), ("♪ Musik  (↑ ↓)", "Effekte  (← →)")):
            v = getattr(k, name)
            blit_txt(s, f"{titel}:  {int(v * 100)} %", 30, (r_.left, r_.top - 48), NAVY, "fett")
            pygame.draw.rect(s, (40, 40, 60), r_, border_radius=15)
            pygame.draw.rect(s, GOLD, (r_.left, r_.top, int(r_.width * v), r_.height), border_radius=15)
            pygame.draw.circle(s, WEISS, (int(r_.left + r_.width * v), r_.centery), 26)
            pygame.draw.circle(s, NAVY, (int(r_.left + r_.width * v), r_.centery), 26, 4)
        blit_txt(s, "Musik-Stil", 30, (W / 2 - 390, 425), NAVY, "fett")
        stil = {"standard": 1, "ruhig": 2, "aus": 3}[k.stil]
        for i, kn in enumerate(self.knoepfe):
            kn.farbe = GRUEN if i == stil else GRAU
            kn.zeichnen(s, self.app.ein)
        blit_txt(s, self.BESCHREIBUNG[k.stil], 22, (W / 2, 590), NAVY, "fett", "midtop")


class SpielstandDatei(Szene):
    """Spielstand als Datei speichern bzw. aus einer Datei laden (mit Nachfrage vor dem Überschreiben)."""

    def __init__(self, app):
        super().__init__(app)
        self.meldung, self.neu = "", None
        self.aufbauen()

    def aufbauen(self):
        self.knoepfe = [Knopf((20, 20, 150, 60), "◀ Zurück", self.zurueck, GRAU, 24, taste=(pygame.K_ESCAPE,))]
        if self.neu is None:
            self.knoepfe += [Knopf((W / 2 - 410, 300, 390, 110), "Spielstand speichern\nals Datei herunterladen",
                                   self.speichern, GRUEN, 28),
                             Knopf((W / 2 + 20, 300, 390, 110), "Spielstand laden\naus einer Datei", self.laden,
                                   (47, 111, 220), 28)]
        else:
            self.knoepfe += [Knopf((W / 2 - 410, 420, 390, 90), "Ja, übernehmen", self.uebernehmen, ROT, 28),
                             Knopf((W / 2 + 20, 420, 390, 90), "Nein, abbrechen", self.abbrechen, GRAU, 28)]

    def pfad(self):
        return os.path.join(os.path.expanduser("~"), Speicher.DATEI_NAME)

    def speichern(self):
        text = self.app.sp.als_datei()
        try:
            if WEB:
                import platform
                platform.window.eval("(t => { const a = document.createElement('a');"
                                     " a.href = URL.createObjectURL(new Blob([t], {type: 'application/json'}));"
                                     f" a.download = {json.dumps(Speicher.DATEI_NAME)}; a.click(); }})({json.dumps(text)})")
                self.meldung = "Die Datei wurde heruntergeladen. Im anderen Browser: Optionen → Spielstand → laden."
            else:
                with open(self.pfad(), "w", encoding="utf-8") as f:
                    f.write(text)
                self.meldung = f"Gespeichert: {self.pfad()}"
        except Exception:
            self.meldung = "Speichern hat nicht geklappt."

    def laden(self):
        try:
            if WEB:
                import platform
                platform.window.eval("window.dsDatei = null; (() => { const i = document.createElement('input');"
                                     " i.type = 'file'; i.accept = '.json,application/json';"
                                     " i.onchange = () => { const f = i.files[0]; if (!f) return;"
                                     " f.text().then(t => { window.dsDatei = t; }); }; i.click(); })()")
                self.meldung = "Datei auswählen …"
            else:
                with open(self.pfad(), encoding="utf-8") as f:
                    self.pruefen(f.read())
        except FileNotFoundError:
            self.meldung = f"Keine Datei gefunden: {self.pfad()}"
        except Exception:
            self.meldung = "Laden hat nicht geklappt."

    def pruefen(self, text):
        try:
            self.neu = Speicher.datei_lesen(text)
            n = self.neu
            sterne = sum(v for v in n.get("sterne", {}).values() if isinstance(v, int))
            self.meldung = (f"Gefunden: {n.get('name') or 'ohne Namen'}, {sterne} Sterne, {n.get('bits', 0)} Bits.\n"
                            "Deinen jetzigen Spielstand damit ersetzen?")
        except ValueError as f:
            self.neu, self.meldung = None, str(f)
        self.aufbauen()

    def uebernehmen(self):
        self.app.sp.uebernehmen(self.neu)
        sprache.AN[0] = self.app.sp.d.get("sprache") == "en"
        self.neu, self.meldung = None, "Spielstand übernommen."
        self.aufbauen()

    def abbrechen(self):
        self.neu, self.meldung = None, "Abgebrochen, dein Spielstand ist unverändert."
        self.aufbauen()

    def zurueck(self):
        self.app.wechsel(Menue(self.app, "optionen"))

    def update(self, dt):
        super().update(dt)
        if WEB:
            try:
                import platform
                t = platform.window.dsDatei
                if t is not None and str(t) not in ("null", "undefined"):
                    platform.window.dsDatei = None
                    self.pruefen(str(t))
            except Exception:
                pass
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)

    def zeichnen(self, s):
        himmel(s, (47, 111, 220), self.t * 30)
        blit_txt(s, "Spielstand", 54, (W // 2, 18), schrift_farbe(), "titel", "midtop")
        textblock(s, "Dein Fortschritt liegt im Browser. Für einen anderen Browser oder ein anderes Gerät:"
                  " hier als Datei speichern und dort wieder laden.", 26, pygame.Rect(W / 2 - 420, 130, 840, 120),
                  schrift_farbe(), True)
        if self.meldung:
            textblock(s, self.meldung, 26, pygame.Rect(W / 2 - 440, 540 if self.neu is None else 300, 880, 110),
                      schrift_farbe(), True)
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


class NamenEingabe(Szene):
    """Spielername mit Bildschirmtastatur (klappt auch am Handy) oder echter Tastatur."""
    ZEILEN = ["1234567890", "QWERTZUIOPÜ", "ASDFGHJKLÖÄ", "YXCVBNM-. "]

    def __init__(self, app):
        super().__init__(app)
        self.name = app.sp.d.get("name", "")
        self.gross = True
        kw = 72                                          # 4 Tastenreihen + Knopfzeile müssen unter das Namensfeld passen
        self.knoepfe = [Knopf((20, 20, 150, 60), "◀ Zurück", self.zurueck, GRAU, 24, taste=(pygame.K_ESCAPE,))]
        for j, z in enumerate(self.ZEILEN):
            x0 = W / 2 - len(z) * (kw + 8) / 2
            for i, c in enumerate(z):
                self.knoepfe.append(Knopf((x0 + i * (kw + 8), 250 + j * (kw + 8), kw, kw), "␣" if c == " " else c,
                                          lambda c=c: self.zeichen(c), NAVY, 30))
        y = 250 + 4 * (kw + 8) + 14
        self.knoepfe += [Knopf((W / 2 - 440, y, 200, 80), "⇧ a/A", self.umschalten, GRAU, 26),
                         Knopf((W / 2 - 220, y, 200, 80), "⌫", lambda: self.loesch(), GRAU, 32),
                         Knopf((W / 2 + 20, y, 420, 80), "Speichern ✓", self.speichern, GRUEN, 32, taste=(pygame.K_RETURN,))]

    def zeichen(self, c):
        if len(self.name) < 18:
            self.name += c if self.gross else c.lower()
            if self.gross and c.isalpha() and len(self.name) == 1:
                self.gross = False

    def loesch(self):
        self.name = self.name[:-1]

    def umschalten(self):
        self.gross = not self.gross

    def speichern(self):
        self.app.sp.d["name"] = self.name.strip()
        self.app.sp.sichern()
        self.zurueck()

    def zurueck(self):
        self.app.wechsel(Menue(self.app, "optionen"))

    def update(self, dt):
        super().update(dt)
        for ev in self.app.ein.tasten:
            if ev.key == pygame.K_BACKSPACE:
                self.loesch()
            elif ev.unicode and ev.unicode.isprintable() and ev.key not in (pygame.K_RETURN,) and len(self.name) < 18:
                self.name += ev.unicode
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)

    def zeichnen(self, s):
        himmel(s, (138, 79, 209), self.t * 30)
        blit_txt(s, "Dein Spielername", 54, (W // 2, 18), schrift_farbe(), "titel", "midtop")
        feld = pygame.Rect(W / 2 - 400, 110, 800, 110)
        pygame.draw.rect(s, CREME, feld, border_radius=20)
        pygame.draw.rect(s, GOLD, feld, 5, border_radius=20)
        cursor = "|" if int(self.t * 2) % 2 else " "
        blit_txt(s, (self.name or "") + cursor, 52, feld.center, NAVY, "titel", "center")
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


class Sammlung(Szene):
    """Sammelkarten-Album (Seiten) und Urkunden."""

    def __init__(self, app, seite=0, reiter=0):
        super().__init__(app)
        self.seite, self.reiter = seite, reiter
        self.detail = None
        self.info = None
        self.alle = [(w, lv) for w, lv in welten.alle_level()]
        self.aufbauen()

    def aufbauen(self):
        app = self.app
        self.knoepfe = [Knopf((20, 20, 150, 60), "◀ Menü", lambda: app.wechsel(Titel(app)), GRAU, 24, taste=(pygame.K_ESCAPE,)),
                        Knopf((W // 2 - 250, 20, 240, 60), "Sammelkarten", lambda: self.zu(0), GOLD if self.reiter == 0 else GRAU, 24),
                        Knopf((W // 2 + 10, 20, 240, 60), "Urkunden", lambda: self.zu(1), GOLD if self.reiter == 1 else GRAU, 24)]
        self.felder = []
        if self.detail is not None:
            self.knoepfe.append(Knopf((W - 260, H - 100, 230, 70), "Schließen", self.schliessen, GRAU, 26,
                                      taste=(pygame.K_RETURN,)))
            if self.reiter == 1:
                self.knoepfe.append(Knopf((W - 520, H - 100, 240, 70), "Als Bild speichern", self.speichern, GRUEN, 22))
            return
        if self.reiter == 0:
            pro = 12
            n_seiten = (len(self.alle) + pro - 1) // pro
            kw, kh = min(170, (W - 130) // 6), 230              # 4:3 (W = 1100): etwas schmaler
            x0 = (W - 6 * kw - 5 * 18) // 2
            for i, (w, lv) in enumerate(self.alle[self.seite * pro:(self.seite + 1) * pro]):
                r = pygame.Rect(x0 + (i % 6) * (kw + 18), 105 + (i // 6) * (kh + 16), kw, kh)
                self.felder.append((r, w, lv))
            if self.seite > 0:
                self.knoepfe.append(Knopf((40, H - 90, 160, 64), "◀", lambda: self.blaettern(-1), NAVY, 30, taste=(pygame.K_LEFT,)))
            if self.seite < n_seiten - 1:
                self.knoepfe.append(Knopf((W - 200, H - 90, 160, 64), "▶", lambda: self.blaettern(1), NAVY, 30, taste=(pygame.K_RIGHT,)))
        else:
            kw, kh = min(360, (W - 80) // 3), 150
            for i, (uid, titel, text_) in enumerate(URKUNDEN):
                r = pygame.Rect((W - 3 * kw - 40) // 2 + (i % 3) * (kw + 20), 120 + (i // 3) * (kh + 30), kw, kh)
                self.felder.append((r, uid, titel))

    def zu(self, r):
        self.reiter, self.detail, self.info = r, None, None
        self.aufbauen()

    def blaettern(self, d):
        self.seite += d
        self.aufbauen()

    def schliessen(self):
        self.detail = None
        self.info = None
        self.aufbauen()

    def speichern(self):
        uid, titel, text_ = self.detail
        self.info = bild_speichern(urkunde_bild(titel, text_, self.app.sp.d["urkunden"][uid], uid=uid, name=self.app.sp.d.get("name", "")), f"urkunde_{uid}.png")

    def update(self, dt):
        super().update(dt)
        ein = self.app.ein
        if knoepfe_pruefen(self.knoepfe, ein, self.app.klang):
            return
        if self.detail is None:
            for p in ein.tipps:
                for f in self.felder:
                    if f[0].collidepoint(p):
                        if self.reiter == 0 and f[2][0] in self.app.sp.d["karten"]:
                            self.detail = (f[1], f[2])
                        elif self.reiter == 1 and f[1] in self.app.sp.d["urkunden"]:
                            self.detail = next(u for u in URKUNDEN if u[0] == f[1])
                        if self.detail:
                            self.app.klang.spiel("klick")
                            self.aufbauen()
                            return

    def zeichnen(self, s):
        sp = self.app.sp
        himmel(s, (138, 79, 209), self.t * 30)
        if self.detail is not None and self.reiter == 0:
            w, lv = self.detail
            karte_zeichnen(s, pygame.Rect(80, 110, 300, 420), w, lv, sp.d["karten"][lv[0]], self.t)
            r = pygame.Rect(420, 110, W - 480, 420)
            pygame.draw.rect(s, CREME, r, border_radius=20)
            pygame.draw.rect(s, w["farbe"], r, 5, border_radius=20)
            blit_txt(s, f"{w['name']}: {lv[1]}", 34, (r.left + 30, r.top + 20), w["farbe"], "titel")
            art = sp.d["karten"][lv[0]]
            sterne = sp.d["sterne"].get(lv[0], 0)
            wofuer = (f"Erhalten für: Level „{lv[1]}“ geschafft ({'★' * sterne}{'☆' * (3 - sterne)}).  "
                      + ("HOLO – weil du es fehlerfrei mit 3 Sternen geschafft hast!" if art == "holo"
                         else "Schaffe das Level fehlerfrei (3 Sterne), dann wird die Karte HOLO."))
            hh = textblock(s, wofuer, 24, pygame.Rect(r.left + 30, r.top + 72, r.width - 60, 90), (47, 111, 220))
            stichpunkte(s, lv[3], pygame.Rect(r.left + 30, r.top + 90 + hh, r.width - 60, r.height - 110 - hh), 24)
        elif self.detail is not None:
            uid, titel, text_ = self.detail
            im = urkunde_bild(titel, text_, sp.d["urkunden"][uid], uid=uid, name=sp.d.get("name", ""))
            im = pygame.transform.smoothscale(im, (int(W * 0.62), int(W * 0.62 * 0.707)))
            s.blit(im, ((W - im.get_width()) // 2, 95))
            if self.info:
                blit_txt(s, self.info, 20, (30, H - 40), NAVY, "fett")
        elif self.reiter == 0:
            for r, w, lv in self.felder:
                art = sp.d["karten"].get(lv[0])
                if art:
                    karte_zeichnen(s, r, w, lv, art, self.t)
                else:
                    pygame.draw.rect(s, (200, 200, 210), r, border_radius=14)
                    pygame.draw.rect(s, GRAU, r, 4, border_radius=14)
                    blit_txt(s, "?", 80, r.center, WEISS, "titel", "center")
                    zeilen = umbrechen(lv[1], 18, r.width - 20, "fett")[:2]
                    for i, z in enumerate(zeilen):
                        blit_txt(s, z, 18, (r.centerx, r.bottom - 22 - 22 * (len(zeilen) - 1 - i)), GRAU, "fett", "center")
            n = len(sp.d["karten"])
            blit_txt(s, f"{n} / {len(self.alle)} Karten · {sum(1 for v in sp.d['karten'].values() if v == 'holo')} Holo",
                     24, (W // 2, H - 60), schrift_farbe(), "fett", "midtop")
        else:
            for r, uid, titel in self.felder:
                da = uid in sp.d["urkunden"]
                pygame.draw.rect(s, CREME if da else (200, 200, 210), r, border_radius=16)
                pygame.draw.rect(s, GOLD if da else GRAU, r, 5, border_radius=16)
                blit_txt(s, titel, passender_text(titel, 28, r.width - 30, "titel"), (r.centerx, r.top + 40),
                         NAVY if da else GRAU, "titel", "midtop")
                blit_txt(s, f"erhalten am {sp.d['urkunden'][uid]}" if da else "noch nicht erreicht", 20,
                         (r.centerx, r.top + 95), NAVY if da else GRAU, "text", "midtop")
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


class Bonus(Szene):
    MODI = [("speed", "Speedrun", "60 Sekunden – so viele richtige Antworten wie möglich", "ab 3 geschafften Leveln",
             lambda sp: sum(1 for v in sp.d["sterne"].values() if v) >= 3),
            ("endlos", "Endlos-Modus", "Bis zum dritten Fehler – jede Aufgabe schwerer", "nach dem ersten Boss",
             lambda sp: bool(sp.d["urkunden"])),
            ("bossrush", "Boss-Rush", "15 Klausuraufgaben am Stück, mit Zeitlimit", "nach allen fünf Bossen",
             lambda sp: all(w["id"] in sp.d["urkunden"] for w in welten.WELTEN))]

    def __init__(self, app):
        super().__init__(app)
        sp = app.sp
        self.knoepfe = [Knopf((20, 20, 150, 60), "◀ Zurück", lambda: app.wechsel(Menue(app, "trainieren")), GRAU, 24, taste=(pygame.K_ESCAPE,))]
        for i, (mid, name, was, bed, frei) in enumerate(self.MODI):
            ok = frei(sp) or sp.d.get("god")
            rek = sp.d["rekorde"].get(mid)
            t_ = f"{name}\n{was}\n" + (f"Rekord: {rek}" if rek is not None else "noch kein Rekord") if ok else \
                f"{name}\ngesperrt – {bed}"
            self.knoepfe.append(Knopf((W // 2 - 380, 120 + i * 175, 760, 155), t_, lambda m=mid: app.wechsel(Quiz(app, m)),
                                      (200, 50, 50) if ok else GRAU, 26, aktiv=ok))

    def update(self, dt):
        super().update(dt)
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)

    def zeichnen(self, s):
        himmel(s, (200, 50, 50), self.t * 30)
        blit_txt(s, "Bonus-Modi", 54, (W // 2, 18), schrift_farbe(), "titel", "midtop")
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


def video_offen():
    """Browser: läuft gerade das eingebettete Video (siehe droid_video in index.html)?"""
    if not WEB:
        return False
    try:
        import platform
        return bool(platform.window.droid_video_offen)
    except Exception:
        return False


HOMEPAGE = "https://www.cs.hs-rm.de/~sabel/"     # Ziel von davidsabel.de; dort fehlt https, Chrome bricht den Aufruf ab


def oeffnen(url):
    """Videos im Browser eingebettet über dem Spiel abspielen (kein neues Fenster), sonst im Browser öffnen."""
    try:
        if WEB:
            import platform
            if url.endswith(".mp4"):
                platform.window.droid_video(url, "en" if sprache.AN[0] else "de")
            else:
                if not platform.window.open(url, "_blank"):   # Popup blockiert: im selben Tab (Fortschritt ist gesichert)
                    platform.window.location.href = url
        else:
            import webbrowser
            webbrowser.open(url)
    except Exception:
        pass


class Erfolge(Szene):
    def __init__(self, app):
        super().__init__(app)
        self.knoepfe = [Knopf((20, 20, 150, 60), "◀ Zurück", lambda: app.wechsel(Menue(app, "trainieren")), GRAU, 24, taste=(pygame.K_ESCAPE,))]

    def update(self, dt):
        super().update(dt)
        knoepfe_pruefen(self.knoepfe, self.app.ein, self.app.klang)

    def zeichnen(self, s):
        sp = self.app.sp
        himmel(s, GRUEN, self.t * 30)
        blit_txt(s, "Erfolge & Lernstand", 50, (W // 2, 18), schrift_farbe(), "titel", "midtop")
        y = 100
        for w in welten.WELTEN:
            gids = [g for l in w["level"] for g in l[2]]
            b = sp.bereitschaft(gids)
            st = sum(sp.d["sterne"].get(l[0], 0) for l in w["level"])
            balken(s, pygame.Rect(60, y, W // 2 - 100, 40), b, f"{w['name']}: {round(b * 100)} %  ·  {st} ★", w["farbe"])
            y += 56
        b = sp.bereitschaft()
        balken(s, pygame.Rect(60, y + 10, W // 2 - 100, 48), b, f"Gesamt: {round(b * 100)} %", NAVY)
        if sp.d["pruefung"]:
            blit_txt(s, f"Klausur-Sprint geschafft am {sp.d['pruefung']}", 26, (60, y + 80), schrift_farbe(), "fett")
        blit_txt(s, "Abzeichen", 34, (W // 2 + 20, 100), schrift_farbe(), "titel")
        yy = 150
        for a in sp.d["abzeichen"][-12:]:
            blit_txt(s, "🏅 " if False else "★ " + a, 24, (W // 2 + 20, yy), schrift_farbe(), "fett")
            yy += 36
        if not sp.d["abzeichen"]:
            blit_txt(s, "Noch keine – auf geht's!", 24, (W // 2 + 20, yy), GRAU)
        for k in self.knoepfe:
            k.zeichnen(s, self.app.ein)


# ---------------------------------------------------------------- App
class App:
    def __init__(self, screen):
        self.screen = screen
        self.sp = Speicher()
        self.klang = Klang()
        THEMA["id"] = self.sp.d.get("thema", "standard")
        sprache.AN[0] = self.sp.d.get("sprache") == "en"
        self.klang.an = self.sp.d.get("ton", True)
        self.klang.musik_an = self.sp.d.get("musik", True)
        self.klang.stil = self.sp.d.get("musik_stil", "standard" if self.klang.musik_an else "aus")
        self.klang.musik_an = self.klang.stil != "aus"
        self.klang.vol_fx = self.sp.d.get("vol_fx", 0.5)
        self.klang.vol_musik = self.sp.d.get("vol_musik", 0.5)
        self.ein = Eingabe()
        self.szene = Titel(self) if self.sp.d.get("intro_gesehen") else Studio(self, lambda: self.wechsel(Intro(self)))
        self.overlay = []
        self.laeuft = True

    def eier_meldung(self, text_, name):
        self.sp.ei(name)
        self.toast = (text_, 4.0)
        self.klang.spiel("tor")

    def kostuem_anim(self):
        k = self.sp.d["kostuem"]
        if k == "standard":
            return {"weihnacht": "droide_weihnacht", "ostern": "droide_ostern"}.get(self.sp.d.get("thema"), "laufen")
        return k

    def wechsel(self, szene):
        self.overlay = []
        self.szene = szene
        warte = getattr(self.klang, "musik_warte", None)
        if warte:                                        # während der Stille nach dem Intro: Ziel merken
            self.klang.musik_warte = (szene.musik, warte[1])
        else:
            self.klang.musik(szene.musik)

    def ueberlagern(self, o):
        self.overlay.append(o)

    def schliessen_overlay(self):
        if self.overlay:
            self.overlay.pop()

    def schritt(self, dt):
        self.klang.musik_takt()
        self.uhrzeit = getattr(self, "uhrzeit", 0.0) + dt   # Spielzeit, läuft auch unter Overlays
        for ev in pygame.event.get():
            if ev.type == pygame.QUIT:
                self.laeuft = False
            self.ein.event(ev, 1)
        ton_r = ton_rect(self.sp.d)                      # Lautsprecher: Ecke und Abstand in den Optionen einstellbar
        if any(ton_r.collidepoint(p) for p in self.ein.tipps):
            self.ein.tipps[:] = [p for p in self.ein.tipps if not ton_r.collidepoint(p)]
            self.klang.umschalten()
            self.sp.d["ton"] = self.klang.an
            self.sp.sichern()
        v = video_offen()
        if v != getattr(self, "video_lief", False):      # Spielmusik pausieren, solange das Video läuft
            self.video_lief = v
            self.klang.pause(v)
        if v:
            self.ein.neues_bild()
            return
        try:
            aktiv = self.overlay[-1] if self.overlay else self.szene
            aktiv.update(dt)
            self.szene.zeichnen(self.screen)
            if self.overlay:
                self.overlay[-1].zeichnen(self.screen)
        except Exception as fehler:                      # Sicherheitsnetz: nie einfrieren, Fehler zeigen
            import traceback
            text_ = traceback.format_exc()
            print(text_)
            zeilen = [z.strip() for z in text_.strip().splitlines()]
            name = type(self.szene).__name__
            self.overlay = []
            self.szene = Karte(self)
            self.toast = (f"Fehler in {name}: {type(fehler).__name__}: {fehler} · {' | '.join(zeilen[-4:-1])}"[:160], 12.0)
        lautsprecher(self.screen, ton_r, self.klang.an)
        if self.sp.d.get("god"):
            blit_txt(self.screen, "GOD MODE", 18, (W - 12, H - 8), ROT, "fett", "bottomright")
        THEMA["id"] = self.sp.d.get("thema", "standard")
        sprache.AN[0] = self.sp.d.get("sprache") == "en"
        modus = self.sp.d.get("darstellung", "auto")
        if modus == "auto":
            if not hasattr(self, "_sys_dunkel") or int(time.time()) % 10 == 0:
                self._sys_dunkel = system_dunkel()
            THEMA["dunkel"] = self._sys_dunkel
        else:
            THEMA["dunkel"] = modus == "dunkel"
        if getattr(self, "toast", None):
            t_, rest = self.toast
            im = txt(t_, passender_text(t_, 26, W - 80, "fett"), WEISS, "fett")
            r = im.get_rect(midbottom=(W // 2, H - 30)).inflate(30, 16)
            pygame.draw.rect(self.screen, (138, 79, 209), r, border_radius=12)
            self.screen.blit(im, im.get_rect(center=r.center))
            self.toast = (t_, rest - dt) if rest > dt else None
        if WEB and quer_hinweis():
            self.screen.fill(NAVY)
            blit_txt(self.screen, "Bitte das Handy quer halten ↻", 48, (W // 2, H // 2), WEISS, "titel", "center")
        self.ein.neues_bild()
        pygame.display.flip()


TON_ECKEN = {"or": "oben rechts", "ol": "oben links", "ur": "unten rechts", "ul": "unten links"}
TON_ABSTAND = {"rand": ("am Rand", 4), "normal": ("normal", 12), "innen": ("weiter innen", 28)}


def ton_rect(d):
    """Lage des Ton-Knopfs aus den Einstellungen (Handys: Leisten/abgerundete Ecken → weiter nach innen)."""
    e = d.get("ton_ecke", "or")
    a = TON_ABSTAND.get(d.get("ton_abstand", "normal"), TON_ABSTAND["normal"])[1]
    x = a if e[1] == "l" else W - 44 - a
    y = a if e[0] == "o" else H - 44 - a
    return pygame.Rect(x, y, 44, 44)


def lautsprecher(s, r, an):
    """Runder, halbtransparenter Knopf mit mittig sitzendem Lautsprecher-Symbol."""
    knopf = pygame.Surface(r.size, pygame.SRCALPHA)
    m = r.width // 2
    pygame.draw.circle(knopf, (20, 24, 48, 150), (m, m), m)
    pygame.draw.circle(knopf, (255, 255, 255, 200), (m, m), m, 2)
    x, y = m - 12, m
    weiss = (255, 255, 255)
    pygame.draw.polygon(knopf, weiss, [(x, y - 5), (x + 6, y - 5), (x + 13, y - 11), (x + 13, y + 11), (x + 6, y + 5), (x, y + 5)])
    if an:
        for k in (6, 11):
            pygame.draw.arc(knopf, weiss, (x + 14 - k, y - k, 2 * k, 2 * k), -0.9, 0.9, 2)
    else:
        pygame.draw.line(knopf, (255, 110, 110), (x + 17, y - 6), (x + 27, y + 6), 3)
        pygame.draw.line(knopf, (255, 110, 110), (x + 27, y - 6), (x + 17, y + 6), 3)
    s.blit(knopf, r.topleft)


def quer_hinweis():
    try:
        import platform
        return platform.window.innerHeight > platform.window.innerWidth
    except Exception:
        return False


def breite_waehlen():
    try:
        if WEB:                 # Bildschirm (nicht Fenster): passt dann im Vollbild ohne Balken; die Seite skaliert nur
            import platform
            w, h = int(platform.window.screen.width), int(platform.window.screen.height)
        else:
            info = pygame.display.Info()
            w, h = info.current_w, info.current_h
        if w < h:
            w, h = h, w
        return max(1100, min(1600, round(H * w / h)))
    except Exception:
        return 1280


async def main():
    global W
    pygame.mixer.pre_init(44100, -16, 2, 4096 if WEB else 1024)
    pygame.init()
    W = breite_waehlen()
    pygame.display.set_caption("The Droid Examiner – Gamified Exam Training in Diskrete Strukturen")
    flags = 0 if WEB else pygame.SCALED | pygame.RESIZABLE
    screen = pygame.display.set_mode((W, H), flags)
    if WEB:                                              # Seitenverhältnis an die Seite (CSS) melden
        try:
            import platform
            platform.window.document.documentElement.style.setProperty("--seite", str(W / H))
        except Exception:
            pass
    app = App(screen)
    if WEB:                                              # God Mode im Browser nur über die Adresse …/#<Code>
        try:
            import platform
            app.sp.d["god"] = ist_god_code(str(platform.window.location.hash)[1:])
        except Exception:
            app.sp.d["god"] = False
    app.klang.musik(app.szene.musik)                      # beim allerersten Start: Trailermusik zum Intro
    uhr = pygame.time.Clock()
    while app.laeuft:
        dt = uhr.tick(60) / 1000
        app.schritt(dt)
        await asyncio.sleep(0)
    pygame.quit()


if __name__ == "__main__":
    asyncio.run(main())
