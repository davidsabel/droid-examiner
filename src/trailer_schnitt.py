"""Verlängert die Trailermusik passend zum ruhigeren Intro → assets/musik/trailer.ogg.

Vorlage: musik_quellen/trailer_original.ogg (nicht im Git). Schnitte, alle in Sekunden der Vorlage:
1. Anfang: Grollen gekürzt, Melodietakt (1,71 s) fünfmal zusätzlich – die Musik spielt schon, wenn der Lauftext beginnt
2. Gewitter: 60,9–68,9 s ohne Tonhöhenänderung gedehnt – mehr Zeit für die beiden Release-Sätze
3. Schlussbild: Partyteil bis zu seinem echten Schlussakkord, 0,5 s Pause, dann der Aufbruch-Rock (musik_quellen/aufgehts.ogg)
   einen Halbton tiefer (Es-Dur, passt zur Partymusik): die ersten vier und die letzten fünf Takte
Gibt die Zusatzzeiten (in Intro-Sekunden, Tempo 0,7) für spiel.Intro aus.
Aufruf: ../losspiele/.venv/bin/python trailer_schnitt.py
"""
import os
import subprocess

import numpy as np

HIER = os.path.dirname(os.path.abspath(__file__))
QUELLE = os.path.join(HIER, "musik_quellen", "trailer_original.ogg")
ZIEL = os.path.join(HIER, "assets", "musik", "trailer.ogg")
SR, TEMPO = 44100, 0.7
GROLLEN_AB, TAKT_A, TAKT, TAKTE = 5.25, 10.472, 1.712, 5
DEHN_A, DEHN_B, DEHNUNG = 60.9, 68.9, 1.5
ROCK = os.path.join(HIER, "musik_quellen", "aufgehts.ogg")
ROCK_START, ROCK_ENDE, ROCK_TAKT = 0.51, 40.95, 4 * 60 / 112    # erster Schlag, Schlussschlag, Taktlänge
PAUSE = 0.5


def ffmpeg(x, *filter_):
    r = subprocess.run(["ffmpeg", "-v", "error", "-f", "f32le", "-ar", str(SR), "-ac", "2", "-i", "-", *filter_,
                        "-f", "f32le", "-"], input=x.astype(np.float32).tobytes(), capture_output=True, check=True)
    return np.frombuffer(r.stdout, np.float32).reshape(-1, 2)


def genau(x, a, b, suche=0.03, fenster=0.25):
    """Verschiebt b um höchstens ±suche, bis die Wellenform zu der bei a passt (kein Phasensprung)."""
    m, n, w = x.mean(1), int(suche * SR), int(fenster * SR)
    i, j = int(a * SR), int(b * SR)
    ref = m[i - w // 2:i + w // 2]
    bereich = m[j - w // 2 - n:j + w // 2 + n]
    k = np.correlate(bereich, ref, "valid")
    e = np.sqrt(np.convolve(bereich ** 2, np.ones(len(ref)), "valid") * (ref ** 2).sum()) + 1e-9
    q = k / e
    return i, j - n + int(q.argmax()), float(q.max())


def kleben(a, b, vor, dauer=0.04):
    """a, dann b weich überblendet; vor = Samples vor Beginn von b (zum Einblenden)."""
    n = int(dauer * SR)
    t = np.linspace(0, np.pi / 2, n)[:, None]
    return np.concatenate([a[:-n], a[-n:] * np.cos(t) ** 2 + vor[-n:] * np.sin(t) ** 2, b])


def schlag(x, t, weite=0.08):
    """Stärkster Anschlag im Bereich t ± weite (Spektralfluss)."""
    a, h, n = max(0, t - weite - 0.3), 441, 2048
    m = x[int(a * SR):int((t + weite + 0.3) * SR)].mean(1)
    f = np.array([np.abs(np.fft.rfft(m[i:i + n] * np.hanning(n))) for i in range(0, len(m) - n, h)])
    d = np.maximum(0, np.diff(np.log1p(f * 3), axis=0)).sum(1)
    z = a + (np.arange(len(d)) + 1) * h / SR + n / 2 / SR
    ok = np.abs(z - t) <= weite
    return float(z[ok][d[ok].argmax()]) - 0.02


def rock():
    r = subprocess.run(["ffmpeg", "-v", "error", "-i", ROCK, "-af", f"rubberband=pitch={2 ** (-1 / 12)}", "-ar", str(SR),
                        "-ac", "2", "-f", "f32le", "-"], capture_output=True, check=True)
    x = np.frombuffer(r.stdout, np.float32).reshape(-1, 2)
    a, b = schlag(x, ROCK_START + 4 * ROCK_TAKT), schlag(x, ROCK_ENDE - 5 * ROCK_TAKT)
    v, i, j = int((ROCK_START - 0.02) * SR), int(a * SR), int(b * SR)
    y = kleben(x[v:i], x[j:], x[:j], 0.02)
    y[:441] *= np.linspace(0, 1, 441)[:, None]
    return y, (i - v) / SR + ROCK_ENDE - b                 # Musik, Zeitpunkt des Schlussschlags


def main():
    r = subprocess.run(["ffmpeg", "-v", "error", "-i", QUELLE, "-f", "f32le", "-ar", str(SR), "-ac", "2", "-"],
                       capture_output=True, check=True)
    x = np.frombuffer(r.stdout, np.float32).reshape(-1, 2)
    t1, t2, q1 = genau(x, TAKT_A, TAKT_A + TAKT)
    g, d1, d2 = int(GROLLEN_AB * SR), int(DEHN_A * SR), int(DEHN_B * SR)
    y = x[g:t2].copy()
    y[:int(0.5 * SR)] *= np.linspace(0, 1, int(0.5 * SR))[:, None]
    for _ in range(TAKTE):
        y = kleben(y, x[t1:t2], x[:t1])
    y = np.concatenate([y, x[t2:d1]])
    soll = int((d2 - d1) * DEHNUNG)
    rand = int(0.5 * SR)                                   # Überstand, damit die Dehnung an den Rändern sauber ist
    z = ffmpeg(x[d1 - rand:d2 + rand], "-af", f"rubberband=tempo={1 / DEHNUNG}:transients=crisp")
    vr = int(rand * DEHNUNG)
    z = z[:vr + soll + vr] if len(z) >= vr + soll else np.pad(z, ((0, vr + soll - len(z)), (0, 0)))
    y = kleben(y, z[vr:vr + soll], z[:vr])
    y = kleben(y, x[d2:len(x) - int(0.15 * SR)], x[:d2])
    e = int(0.25 * SR)
    y[-e:] *= np.linspace(1, 0, e)[:, None]
    rk, schluss = rock()
    pegel = np.sqrt((y[85 * SR:105 * SR] ** 2).mean() / (rk[:16 * SR] ** 2).mean())
    rock_ab = len(y) / SR + PAUSE
    y = np.concatenate([y, np.zeros((int(PAUSE * SR), 2), np.float32), rk * pegel])
    y *= min(1, 0.97 / np.abs(y).max())
    ffmpeg_ziel = ["ffmpeg", "-v", "error", "-y", "-f", "f32le", "-ar", str(SR), "-ac", "2", "-i", "-",
                   "-c:a", "libvorbis", "-b:a", "160k", ZIEL]
    subprocess.run(ffmpeg_ziel, input=y.astype(np.float32).tobytes(), check=True)
    vor = (TAKTE * (t2 - t1) - g) / SR
    dehn = (soll - (d2 - d1)) / SR
    print(f"Passung Takt {q1:.2f}; Länge {len(y) / SR:.2f} s; Rock ab {rock_ab:.2f} s, Schlussschlag {rock_ab + schluss:.2f} s")
    print(f"VORLAUF = {vor * TEMPO:.2f}, G = {dehn * TEMPO:.2f}, T_BUEHNE = {(rock_ab - vor) * TEMPO:.2f}, "
          f"DAUER = {(rock_ab + schluss + 2.3 - vor) * TEMPO:.2f} (Intro-Sekunden)")


if __name__ == "__main__":
    main()
