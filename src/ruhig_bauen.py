"""Ruhige Hintergrundmusik synthetisieren (numpy, offline): weiche E-Piano-Arpeggien über warmen Flächen.

    python3 ruhig_bauen.py      → assets/musik/ruhig_1.ogg … ruhig_3.ogg  (je ca. 2 Minuten, nahtlos loopbar)
"""
import os
import subprocess

import numpy as np

SR = 44100
ZIEL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "assets", "musik")


def hz(m):
    return 440.0 * 2 ** ((m - 69) / 12)


def epiano(f, dauer, laut):
    t = np.arange(int(SR * dauer)) / SR
    hull = np.exp(-t * 2.2) * np.minimum(1, t / 0.008)
    x = (np.sin(2 * np.pi * f * t) + 0.25 * np.sin(2 * np.pi * 2 * f * t) * np.exp(-t * 4)
         + 0.08 * np.sin(2 * np.pi * 3.01 * f * t) * np.exp(-t * 6))
    return x * hull * laut


def flaeche(freqs, dauer, laut):
    t = np.arange(int(SR * dauer)) / SR
    hull = np.minimum(1, t / 1.5) * np.minimum(1, (dauer - t) / 1.5)
    x = sum(np.sin(2 * np.pi * f * t + np.sin(2 * np.pi * 0.2 * t) * 0.6) + 0.3 * np.sin(2 * np.pi * f * 1.003 * t)
            for f in freqs)
    return x * hull * laut / len(freqs)


def stueck(seed, grund, folge, tempo):
    rng = np.random.default_rng(seed)
    takt = 60 / tempo * 4
    takte = int(120 / takt)
    n = int(SR * takt * takte)
    links, rechts = np.zeros(n + SR * 4), np.zeros(n + SR * 4)
    for k in range(takte):
        akk = folge[k % len(folge)]
        start = int(k * takt * SR)
        noten = [grund + i for i in akk]
        fl = flaeche([hz(m - 12) for m in noten], takt + 0.6, 0.10)
        links[start:start + len(fl)] += fl
        rechts[start:start + len(fl)] += fl
        bass = epiano(hz(noten[0] - 24), takt, 0.16)
        links[start:start + len(bass)] += bass
        rechts[start:start + len(bass)] += bass
        for s in range(8):                                       # Achtel-Arpeggio, leicht menschlich
            if rng.random() < 0.18:
                continue
            m = noten[[0, 1, 2, 1, 3 % len(noten), 2, 1, 2][s] % len(noten)] + (12 if rng.random() < 0.3 else 0)
            p = max(0, start + int((s * takt / 8 + rng.normal(0, 0.008)) * SR))
            x = epiano(hz(m), 1.6, 0.11 * rng.uniform(0.7, 1.0))
            pan = rng.uniform(0.3, 0.7)
            links[p:p + len(x)] += x * (1 - pan)
            rechts[p:p + len(x)] += x * pan
    for kanal in (links, rechts):                                # einfacher Hall: verzögerte, gedämpfte Kopien
        for d, g in ((0.11, 0.3), (0.23, 0.22), (0.37, 0.15)):
            v = int(d * SR)
            kanal[v:] += kanal[:-v] * g
    ende = np.copy(links[n:]), np.copy(rechts[n:])               # Ausklang an den Anfang falten → nahtloser Loop
    links, rechts = links[:n], rechts[:n]
    links[:len(ende[0])] += ende[0]
    rechts[:len(ende[1])] += ende[1]
    st = np.stack([links, rechts], 1)
    st = st / np.max(np.abs(st)) * 0.7
    return st.astype(np.float32)


def main():
    os.makedirs(ZIEL, exist_ok=True)
    stuecke = [  # (Grundton MIDI, Akkordfolge als Intervalle, Tempo)
        (60, [[0, 4, 7, 11], [-3, 0, 4, 7], [-7, -3, 0, 4], [-5, -1, 2, 5]], 72),     # C-Dur, Maj7
        (57, [[0, 3, 7, 10], [-4, 0, 3, 7], [-7, -4, 0, 3], [-2, 2, 5, 9]], 66),      # a-Moll, weich
        (62, [[0, 4, 7, 9], [5, 9, 12, 16], [-3, 0, 4, 7], [7, 11, 14, 17]], 76),     # D, hell
    ]
    for i, (g, f, tempo) in enumerate(stuecke, 1):
        st = stueck(i, g, f, tempo)
        name = f"ruhig_{i}"
        subprocess.run(["ffmpeg", "-v", "error", "-y", "-f", "f32le", "-ar", str(SR), "-ac", "2", "-i", "-",
                        "-c:a", "libvorbis", "-q:a", "3", os.path.join(ZIEL, name + ".ogg")], input=st.tobytes(), check=True)
        print(name, round(len(st) / SR, 1), "s")


if __name__ == "__main__":
    main()
