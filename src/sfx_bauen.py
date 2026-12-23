"""Klangeffekte für The Droid Examiner berechnen (numpy) → assets/sfx/<name>.ogg.
Die Dateien landen nur im Web-Paket, nicht im Git (wie die Musik). Aufruf: ../losspiele/.venv/bin/python sfx_bauen.py"""
import os
import subprocess

import numpy as np

SR = 44100
ZIEL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "assets", "sfx")
rng = np.random.default_rng(7)


def t(d):
    return np.arange(int(SR * d)) / SR


def huelle(x, a=0.005, r=None):
    n = len(x)
    e = np.ones(n)
    k = max(1, int(SR * a))
    e[:k] = np.linspace(0, 1, k)
    if r:
        e *= np.exp(-np.arange(n) / (SR * r))
    k2 = max(1, int(SR * 0.01))
    e[-k2:] *= np.linspace(1, 0, k2)
    return x * e


def sweep(f0, f1, d, form="sin"):
    tt = t(d)
    f = f0 * (f1 / f0) ** (tt / d)
    ph = 2 * np.pi * np.cumsum(f) / SR
    if form == "sq":
        return np.sign(np.sin(ph)) * 0.5
    if form == "saw":
        return 2 * ((ph / (2 * np.pi)) % 1) - 1
    return np.sin(ph)


def glocke(f, d, r=0.35):
    tt = t(d)
    x = sum(a * np.sin(2 * np.pi * f * m * tt) * np.exp(-tt / (r / m ** 0.5))
            for m, a in ((1, 1), (2.0, 0.45), (3.0, 0.25), (4.2, 0.12)))
    return huelle(x, 0.002)


def tiefpass(x, k):
    return np.convolve(x, np.ones(k) / k, mode="same")


def folge(teile, abstand):
    n = int(SR * (abstand * (len(teile) - 1))) + max(len(p) for p in teile)
    out = np.zeros(n)
    for i, p in enumerate(teile):
        a = int(SR * abstand * i)
        out[a:a + len(p)] += p
    return out


def resonator(x, f, bw):
    """Zwei-Pol-Resonanzfilter (Formant) mit Mittenfrequenz f (Array oder Zahl) und Bandbreite bw."""
    f = np.broadcast_to(np.asarray(f, float), x.shape)
    r = np.exp(-np.pi * bw / SR)
    y = np.zeros_like(x)
    y1 = y2 = 0.0
    for n in range(len(x)):
        c = 2 * r * np.cos(2 * np.pi * f[n] / SR)
        y0 = x[n] + c * y1 - r * r * y2
        y[n] = y0
        y2, y1 = y1, y0
    return y * (1 - r)


def loewe(d=3.2, tief=1.0, rau=1.0, vokal=1.0, atem_anteil=1.0, roboter=0.0, start=95, hub=85, halt=1.3):
    tt = t(d)
    an = np.minimum(tt / 0.35, 1)
    ab = np.where(tt > halt, np.exp(-(tt - halt) / 0.7), 1.0)
    e = an * ab
    # Grundton: steigt kurz an (Anlauf), fällt dann tief ab; Jitter und Unterton machen es rau
    f0 = start + hub * np.sin(np.pi * np.minimum(tt / 0.9, 1) / 2) * np.exp(-np.maximum(0, tt - 0.9) / 1.2) - 25 * np.maximum(0, tt - 1.6)
    f0 = np.maximum(55, f0 * tief) * (1 + 0.03 * tiefpass(rng.standard_normal(len(tt)), 400) * 20)
    ph = 2 * np.pi * np.cumsum(f0) / SR
    quelle = sum(np.sin(m * ph) / m ** 0.8 for m in range(1, 25))         # obertonreicher Kehlton
    quelle += 0.5 * np.sin(ph / 2)                                        # Unterton: Knurren
    quelle *= 1 + 0.5 * rau * np.sin(2 * np.pi * 28 * tt)                       # Rauheit
    atem = rng.standard_normal(len(tt)) * (0.6 + 0.6 * (tt > halt)) * atem_anteil        # rauer Atem, im Ausklang mehr
    x = 0.7 * quelle + atem
    # Vokal wandert von „aa“ nach „ooh“ (Formanten sinken), dazu tiefer Rachenraum
    f1 = (750 - 300 * np.minimum(1, tt / d)) * vokal
    f2 = (1250 - 450 * np.minimum(1, tt / d)) * vokal
    y = resonator(x, f1, 160) * 1.0 + resonator(x, f2, 220) * 0.6 + resonator(x, 2600, 400) * 0.15 + resonator(x, 300, 120) * 0.8
    y = np.tanh(3 * y / (np.abs(y).max() + 1e-9)) * e
    if roboter:                                                           # Hauch Roboter: Ringmodulation
        y = (1 - roboter) * y + roboter * y * np.sin(2 * np.pi * 70 * tt)
    return huelle(y, 0.02)


def klausur_schlag(d=4.5):
    """Intro „DIE KLAUSUR.“: bedrohlicher Schlag – Sub-Bass-Absturz, Paukenknall, dissonanter Blechcluster
    (kleine Sekunde + Tritonus), kreischender Streicher-Abstieg, langer Hall."""
    tt = t(d)
    sub = np.sin(2 * np.pi * np.cumsum(28 + 52 * np.exp(-tt / 0.35)) / SR) * np.exp(-tt / 1.6)
    rausch = rng.standard_normal(len(tt))
    knall = tiefpass(rausch, 12) * np.exp(-tt / 0.12) * 2.5 + rausch * np.exp(-tt / 0.02) * 0.6
    blech = np.zeros(len(tt))
    for f in (65.4, 69.3, 92.5, 98.0, 138.6):              # C2, Des2, Fis2, G2, Des3: maximal unbequem
        ph = 2 * np.pi * np.cumsum(f * (1 + 0.004 * np.sin(2 * np.pi * 5.5 * tt + f))) / SR
        saege = sum(np.sin(m * ph) / m for m in range(1, 18))
        blech += saege
    blech = resonator(blech, 600, 400) + 0.4 * blech
    blech *= np.minimum(tt / 0.04, 1) * np.exp(-tt / 1.4) * (1 + 0.25 * np.sin(2 * np.pi * 7 * tt))
    kreisch = sum(np.sin(2 * np.pi * np.cumsum(f0 * (1 - 0.35 * np.minimum(tt / d, 1))) / SR) for f0 in (1480, 1568, 2093))
    kreisch *= np.minimum(tt / 0.3, 1) * np.exp(-tt / 1.8) * 0.12
    x = 1.2 * sub + 0.7 * knall + 0.5 * blech / (np.abs(blech).max() + 1e-9) + kreisch
    ir_t = t(2.2)                                         # Hall: abklingendes Rauschen als Raumantwort
    ir = rng.standard_normal(len(ir_t)) * np.exp(-ir_t / 0.6)
    ir[0] = 25
    nass = np.fft.irfft(np.fft.rfft(x, len(x) + len(ir)) * np.fft.rfft(ir, len(x) + len(ir)))[:len(x)]
    y = np.tanh(1.8 * nass / (np.abs(nass).max() + 1e-9))
    return huelle(y, 0.002, 0.8)


def klappe(d=0.55):
    """Filmklappe: Holz schlägt auf Holz (harter Anschlag, kurze Holzresonanzen, leichter Nachpreller) im kleinen Studio."""
    r = np.random.default_rng(11)
    tt = t(d)
    x = np.zeros(len(tt))

    def schlag(ab, laut):
        n = int(ab * SR)
        z = tt[:len(tt) - n]
        y = r.normal(0, 1, len(z)) * np.exp(-z / 0.0022) * 1.3                        # Anschlag
        y += tiefpass(r.normal(0, 1, len(z)), 5) * np.exp(-z / 0.011) * 0.9           # Klatschen der Flächen
        for f, a, ab_ in ((240, .5, .022), (615, .6, .026), (1130, .75, .02), (1870, .6, .014), (2950, .4, .009), (4300, .25, .006)):
            y += a * np.sin(2 * np.pi * f * z + r.uniform(0, 6)) * np.exp(-z / ab_)   # Eigenschwingungen des Holzes
        x[n:] += laut * y

    schlag(0.0, 1.0)
    schlag(0.0035, 0.45)                                                              # Arm trifft nicht überall zugleich
    schlag(0.052, 0.10)                                                               # Nachpreller
    trocken = x.copy()
    for ab, laut in ((.011, .22), (.019, .17), (.027, .13), (.041, .09), (.058, .06)):  # Studiowände
        n = int(ab * SR)
        x[n:] += laut * tiefpass(trocken, 4)[:-n]
    hall = tiefpass(r.normal(0, 1, len(tt)), 6) * np.exp(-tt / 0.09) * np.minimum(1, tt / 0.01)
    x += 0.07 * hall
    return np.tanh(huelle(x, 0.0002) / np.abs(x).max() * 2.2)


def klaenge():
    k = {}
    k["laser"] = huelle(0.6 * sweep(1900, 260, 0.16, "sq") + 0.4 * sweep(1900, 260, 0.16), 0.002, 0.08)
    rausch = rng.standard_normal(int(SR * 0.7))
    k["explosion"] = huelle(tiefpass(rausch, 30) * 3 + 0.6 * sweep(120, 40, 0.7), 0.002, 0.18)
    k["beam"] = huelle(sweep(250, 2200, 0.9) * (0.6 + 0.4 * np.sin(2 * np.pi * 18 * t(0.9)))
                       + 0.3 * sweep(500, 4400, 0.9), 0.05, 0.6)
    tt = t(0.45)
    blech = sum(np.sin(2 * np.pi * f * tt) * np.exp(-tt / r) for f, r in ((523, .25), (1247, .15), (2110, .09), (3320, .05)))
    k["dose"] = huelle(blech + 0.8 * tiefpass(rng.standard_normal(len(tt)), 3) * np.exp(-tt / 0.02), 0.001)
    whoosh = rng.standard_normal(int(SR * 0.6))
    k["turbo"] = huelle(tiefpass(whoosh, 6) * np.sin(np.pi * t(0.6) / 0.6) * 0.8 + 0.3 * sweep(90, 260, 0.6, "saw"), 0.02)
    k["richtig"] = folge([glocke(f, 0.6) for f in (784, 988, 1175, 1568)], 0.07)
    k["falsch"] = huelle(folge([0.5 * sweep(330, 300, 0.18, "saw") + 0.5 * sweep(330, 300, 0.18),
                               0.5 * sweep(247, 196, 0.35, "saw") + 0.5 * sweep(247, 196, 0.35)], 0.17), 0.005)
    k["bit"] = folge([huelle(sweep(988, 988, 0.06, "sq"), 0.001), huelle(sweep(1319, 1319, 0.22, "sq"), 0.001, 0.1)], 0.06)
    k["tor"] = folge([glocke(f, 0.8, 0.5) for f in (523, 659, 784, 1046, 1319)], 0.09)
    k["sprung"] = huelle(sweep(300, 900, 0.14, "sq") * 0.7, 0.002, 0.1)
    k["aua"] = huelle(0.6 * sweep(420, 140, 0.3, "saw") + 0.4 * tiefpass(rng.standard_normal(int(SR * .3)), 8), 0.002, 0.12)
    k["plopp"] = huelle(sweep(900, 200, 0.09), 0.001, 0.04)
    k["klick"] = huelle(sweep(2000, 1500, 0.025), 0.001, 0.01)
    # Studio-Vorspann: LEMMA brüllt wie ein Löwe – kehliger Grundton mit Zittern, Vokal-Formanten („aao“), rauer Atem
    k["klausur"] = klausur_schlag()
    k["klappe"] = klappe()
    k["bruellen"] = loewe2()                     # Ersatz, falls die Aufnahme fehlt (siehe main)
    return k


def loewe2(d=1.7, f0=205, ende=185, puls=33, puls_tiefe=0.85, heiser=1.0, f_form=(420, 1000, 2500), anstieg=0.15, halt=0.9):
    """Nach Analyse eines echten Löwengebrülls: stabiler Grundton um 200 Hz mit kräftigen Obertönen,
    Lautstärke pulsiert ~33-mal pro Sekunde (Knurren), viel heiseres Rauschen über 1 kHz, kurz (~1,5 s)."""
    tt = t(d)
    e = np.minimum(tt / anstieg, 1) * np.where(tt > halt, np.exp(-(tt - halt) / 0.28), 1.0)
    f = f0 + (ende - f0) * np.minimum(1, tt / d) + 8 * np.sin(np.pi * np.minimum(tt / 0.5, 1))
    f = f * (1 + 0.006 * tiefpass(rng.standard_normal(len(tt)), 300) * 20)
    ph = 2 * np.pi * np.cumsum(f) / SR
    ton = sum(np.sin(m * ph) * (1.0 if m == 2 else 0.8 / m ** 0.6) for m in range(1, 30))
    pp = 2 * np.pi * np.cumsum(puls * (1 + 0.08 * np.sin(2 * np.pi * 1.3 * tt))) / SR
    pulsen = (1 - puls_tiefe) + puls_tiefe * ((0.5 + 0.5 * np.sin(pp)) ** 2.5)
    rausch = rng.standard_normal(len(tt))
    rausch = rausch - tiefpass(rausch, 20)                         # nur die Höhen: heiser
    x = (ton * 0.6 + rausch * 0.9 * heiser) * pulsen
    y = sum(g * resonator(x, ff, bw) for ff, bw, g in zip(f_form, (90, 250, 500), (1.0, 0.7, 0.35)))
    y = y + 0.15 * x
    y = np.tanh(2.5 * y / (np.abs(y).max() + 1e-9)) * e
    return huelle(y, 0.01)


VARIANTEN = {  # zum Anhören: python sfx_bauen.py auswahl  →  bruellen_auswahl/1…5.ogg
    1: dict(),                                                            # wie das Vorbild: ~200 Hz, Knurren 33/s
    2: dict(f0=180, ende=160, puls=28, d=2.0, halt=1.2),                  # etwas tiefer und länger
    3: dict(f0=230, ende=200, puls=38, heiser=1.4),                       # heller, heiserer
    4: dict(puls_tiefe=0.95, heiser=1.2, f_form=(380, 900, 2300)),        # stark knurrend, dunkle Vokalfarbe
    5: dict(f0=195, ende=170, d=2.4, halt=1.5, puls=30, heiser=0.8),      # lang gezogen, voller Ton
}


def auswahl():
    ziel = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bruellen_auswahl")
    os.makedirs(ziel, exist_ok=True)
    for nr, p in VARIANTEN.items():
        x = loewe2(**p)
        x = x / max(1e-9, np.abs(x).max()) * 0.8
        st = np.repeat(x[:, None], 2, axis=1).astype(np.float32)
        subprocess.run(["ffmpeg", "-v", "error", "-y", "-f", "f32le", "-ar", str(SR), "-ac", "2", "-i", "-",
                        "-c:a", "libvorbis", "-q:a", "5", os.path.join(ziel, f"{nr}.ogg")], input=st.tobytes(), check=True)
        print(os.path.join(ziel, f"{nr}.ogg"))


# Echte Löwen-Aufnahme für den Studio-Vorspann (vom Nutzer ausgewählt, nicht im Git): wird nur umgewandelt
BRUELL_QUELLE = os.environ.get("BRUELL_QUELLE", os.path.expanduser("~/Downloads/stu9-roar-1-352871.mp3"))


def main():
    os.makedirs(ZIEL, exist_ok=True)
    k = klaenge()
    if os.path.exists(BRUELL_QUELLE):
        del k["bruellen"]
        subprocess.run(["ffmpeg", "-v", "error", "-y", "-i", BRUELL_QUELLE, "-af", "afade=t=out:st=1.25:d=0.2,loudnorm=I=-14",
                        "-ac", "2", "-c:a", "libvorbis", "-q:a", "5", os.path.join(ZIEL, "bruellen.ogg")], check=True)
        print("bruellen (Aufnahme)")
    for name, x in k.items():
        x = x / max(1e-9, np.abs(x).max()) * 0.8
        st = np.repeat(x[:, None], 2, axis=1).astype(np.float32)
        subprocess.run(["ffmpeg", "-v", "error", "-y", "-f", "f32le", "-ar", str(SR), "-ac", "2", "-i", "-",
                        "-c:a", "libvorbis", "-q:a", "4", os.path.join(ZIEL, name + ".ogg")], input=st.tobytes(), check=True)
        print(name, round(len(x) / SR, 2), "s")


if __name__ == "__main__":
    import sys
    auswahl() if sys.argv[1:] == ["auswahl"] else main()
