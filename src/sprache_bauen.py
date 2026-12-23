"""Stimmen der Outtakes und der Szene nach dem Abspann → assets/sfx/ot_<i>_<teil>.ogg, nach_*.ogg, outtakes.json.

Regie und Lerngruppe: deutsche Piper-Stimmen (lokal), je Figur fest, siehe STIMMEN. Nur Stimmen mit freien Daten auch in der
Grundlage: eva_k und ramona (M-AILABS, von Grund auf trainiert), thorsten_emotional (CC0). Nicht: kerstin, karlsson (Grundlage
nicht-kommerziell), thorsten-high (Grundlage nur Forschung). Neu sprechen: sprache_bauen.py --neu (danach wieder anhören!).
LEMMA, Turi, Busy Beaver: Chatterbox (lokal, mitgelieferte Standardstimme, keine Stimmen echter Personen nachgebaut), ausgewählt nach
Gehör und per Spracherkennung auf vollständigen Text geprüft; sie liegen in musik_quellen/ (nicht im Git).
Hier: Schnitt am Satzende (das Modell hängt manchmal Unsinn an), eigener Klang je Figur, gleiche Lautheit.
Teile: a = Regie liest die Aufgabe, r = Reaktion (LEMMA bzw. Busy Beaver), e = Einwurf aus der Lerngruppe.
Englische Fassung (ot_*_en.ogg, outtakes_en.json): Regie = Piper norman (gemeinfrei, von Grund auf trainiert), Lerngruppe = Piper vctk
(CC BY 4.0, Grundlage hifi_tts_92 ebenfalls CC BY 4.0). Nicht: lessac, ryan und alles, was darauf aufbaut (auch libritts_r).
Aufruf: ../losspiele/.venv/bin/python sprache_bauen.py
"""
import json
import os
import subprocess
import sys

import numpy as np

HIER = os.path.dirname(os.path.abspath(__file__))
ZIEL = os.path.join(HIER, "assets", "sfx")
QUELLEN = os.path.join(HIER, "musik_quellen")
SR = 44100

# Figur: (Tonhöhe, Tempo, Blechklang 0…1)
KLANG = {"lemma": (1.16, 1.03, 0.4), "biber": (1.45, 1.22, 0), "turi": (0.82, 1.0, 0.3), "regie": (1.0, 1.0, 0),
         "sam": (1.0, 1.0, 0), "kim": (1.17, 1.04, 0), "lea": (1.0, 1.0, 0), "kofi": (0.9, 1.0, 0), "ben": (1.09, 1.03, 0), "mei": (1.1, 1.02, 0),
         "elif": (1.07, 0.98, 0), "mia": (1.2, 1.05, 0), "robin": (0.92, 1.04, 0), "alex": (1.05, 1.08, 0)}
# Figur: (Piper-Stimme, Sprecher-Nummer der Emotion oder None)
STIMMEN = {"regie": ("thorsten_emotional-medium", 4), "kofi": ("thorsten_emotional-medium", 0), "ben": ("thorsten_emotional-medium", 1),
           "alex": ("thorsten_emotional-medium", 5), "sam": ("eva_k-x_low", None), "mei": ("eva_k-x_low", None), "mia": ("eva_k-x_low", None),
           "robin": ("eva_k-x_low", None), "lea": ("ramona-low", None), "kim": ("ramona-low", None), "elif": ("ramona-low", None)}
# Gesprochener Text; [[…]] = Lautschrift, wo die Stimme sonst falsch betont
TEXTE = {
    "de_0a_regie": "Fülle die Wahrheitstafel mit zwanzig Variablen aus.",
    "de_0e_sam": "Ich hab schon zwölf Zeilen! Von über einer Million.",
    "de_0f_kim": "Ich sing sie dir vor. [[dˈaʊɜt nuːɾ aɪn pɑːɾ vˈɔxən]].",
    "de_1a_regie": "Zeichne den vollständigen Graphen K hundert.",
    "de_1e_lea": "Ohne [[ˈaptsuzˌɛtsən]]? [[ɡˈɪp miːɾ drˈaɪ vˌɔxən]].",
    "de_1f_kofi": "Jeder Knoten hat Grad neunundneunzig. Viel Spaß beim Zählen!",
    "de_2a_regie": "Nenne eine Teilmenge der leeren Menge mit drei Elementen.",
    "de_2e_ben": "Die Aufgabe ist doof. Wer hat die geschrieben?!",
    "de_2f_mei": "Die leere Menge hat genau eine Teilmenge: sich selbst.",
    "de_3a_regie": "Beweise: Jede natürliche Zahl ist gerade.",
    "de_3e_elif": "Da ist eine Lücke. So groß wie der ganze Beweis.",
    "de_3f_mia": "Gegenbeispiel: Eins.",
    "de_4a_regie": "Zeichne einen Baum, der einen Kreis enthält.",
    "de_4e_robin": "Das ist kein Baum. Das ist ein Kranz!",
    "de_4f_alex": "Ich zeichne morgen einen ohne Kreis. Ganz bestimmt."}
# Englisch: Figur → Sprecher-Nummer von vctk (Regie: norman)
STIMMEN_EN = {"sam": 85, "kim": 90, "lea": 107, "kofi": 92, "ben": 95, "mei": 68, "elif": 34, "mia": 39, "robin": 80, "alex": 97}
TEXTE_EN = {
    "en_0a_regie": "Fill in the truth table with twenty variables.",
    "en_0e_sam": "I already have twelve rows! Out of more than a million.",
    "en_0f_kim": "I'll sing it for you. It only takes a few weeks.",
    "en_1a_regie": "Draw the complete graph K one hundred.",
    "en_1e_lea": "Without lifting the pen? Give me three weeks.",
    "en_1f_kofi": "Every vertex has degree ninety-nine. Have fun counting!",
    "en_2a_regie": "Name a subset of the empty set with three elements.",
    "en_2e_ben": "This task is silly. Who wrote that?!",
    "en_2f_mei": "The empty set has exactly one subset: itself.",
    "en_3a_regie": "Prove: every natural number is even.",
    "en_3e_elif": "There is a gap. As big as the whole proof.",
    "en_3f_mia": "Counterexample: one.",
    "en_4a_regie": "Draw a tree that contains a cycle.",
    "en_4e_robin": "That's not a tree. That's a wreath!",
    "en_4f_alex": "I'll draw one without a cycle tomorrow. Definitely."}
PIPER = os.path.expanduser("~/ki-tools/tts")

# (Datei, Satzende in Sekunden oder None, Figur), Reihenfolge wie Finale.OUTTAKES
_LEMMA = [("satz_0r_1", 1.34), ("neu_1r_1", 3.56), ("satz_3r_2", 0.75), ("neu2_7r_1", 1.5), ("neu_8r_1", None)]
OUTTAKES = [[(n, None, n.split("_")[2]) for n in TEXTE if n.startswith(f"de_{i}")] for i in range(5)]
for _szene, _l in zip(OUTTAKES, _LEMMA):
    _szene.insert(1, (*_l, "lemma"))
_LEMMA_EN = [("en_0r_lemma_1", None), ("en_1r_lemma_2", None), ("en_2r_lemma_1", None), ("en_3r_lemma_1", None), ("en_4r_lemma_2", None)]
OUTTAKES_EN = [[(n, None, n.split("_")[2]) for n in TEXTE_EN if n.startswith(f"en_{i}")] for i in range(5)]
for _szene, _l in zip(OUTTAKES_EN, _LEMMA_EN):
    _szene.insert(1, (*_l, "lemma"))
NACHSPANN_EN = {"nach_turi_en": ("en_turi_2", None, "turi"), "nach_biber_en": ("en_biber_2", None, "biber")}
NACHSPANN = {"nach_turi": ("satz_7t_2", None, "turi"), "nach_biber": ("satz_7b_1", 2.45, "biber")}


def laden(datei, *filter_):
    r = subprocess.run(["ffmpeg", "-v", "error", "-i", os.path.join(QUELLEN, datei), *filter_, "-ac", "1", "-ar", str(SR),
                        "-f", "f32le", "-"], capture_output=True, check=True)
    return np.frombuffer(r.stdout, np.float32).copy()


def schneiden(x, ende):
    """Am leisesten Punkt kurz nach dem Satzende abschneiden; Stille am Anfang und Ende entfernen."""
    if ende is not None:
        h, a = int(0.02 * SR), int((ende + 0.04) * SR)
        bereich = range(a, min(len(x) - h, a + int(0.4 * SR)), h)
        if len(bereich):
            x = x[:min(bereich, key=lambda i: float((x[i:i + h] ** 2).sum())) + h // 2]
    laut = np.flatnonzero(np.abs(x) > 0.012 * np.abs(x).max())
    x = x[max(0, laut[0] - int(0.03 * SR)):laut[-1] + int(0.08 * SR)].copy()
    n = min(int(0.06 * SR), len(x) // 4)
    x[:n // 4] *= np.linspace(0, 1, n // 4)
    x[-n:] *= np.linspace(1, 0, n)
    return x


def verkleiden(x, figur):
    hoehe, tempo, blech = KLANG[figur]
    r = subprocess.run(["ffmpeg", "-v", "error", "-f", "f32le", "-ar", str(SR), "-ac", "1", "-i", "-", "-af",
                        f"rubberband=pitch={hoehe}:tempo={tempo}:formant=shifted", "-f", "f32le", "-"],
                       input=x.astype(np.float32).tobytes(), capture_output=True, check=True)
    y = np.frombuffer(r.stdout, np.float32).astype(float)
    if blech:                                            # kurzer Kammfilter: Blechdose, aber klar verständlich
        z, v = y.copy(), int(SR * 0.0045)
        for k in range(1, 4):
            z[k * v:] += 0.5 ** k * y[:-k * v]
        y = (1 - blech) * y + blech * z
    return y


def speichern(x, name):
    laut = np.abs(x) > 0.05 * np.abs(x).max()
    x = np.tanh(x / np.sqrt((x[laut] ** 2).mean()) * 0.2)     # alle Stimmen gleich laut
    subprocess.run(["ffmpeg", "-v", "error", "-y", "-f", "f32le", "-ar", str(SR), "-ac", "1", "-i", "-", "-c:a", "libvorbis",
                    "-q:a", "3", os.path.join(ZIEL, name + ".ogg")], input=x.astype(np.float32).tobytes(), check=True)
    return round(len(x) / SR, 2)


def sprechen():
    """Regie und Lerngruppe neu sprechen lassen (klingt jedes Mal etwas anders)."""
    for name, text in TEXTE.items():
        stimme, nr = STIMMEN[name.split("_")[2]]
        subprocess.run([os.path.join(PIPER, "venv", "bin", "python"), "-m", "piper", "-m", os.path.join(PIPER, "stimmen", f"de_DE-{stimme}.onnx"),
                        "-f", os.path.join(QUELLEN, name + ".wav"),
                        *(["--noise-scale", "0.3", "--noise-w-scale", "0.3"] if nr is None else ["-s", str(nr)])],
                       input=text, text=True, check=True)


def sprechen_en():
    for name, text in TEXTE_EN.items():
        nr = STIMMEN_EN.get(name.split("_")[2])
        subprocess.run([os.path.join(PIPER, "venv", "bin", "python"), "-m", "piper", "-m",
                        os.path.join(PIPER, "stimmen", "en_US-norman-medium.onnx" if nr is None else "en_GB-vctk-medium.onnx"),
                        "-f", os.path.join(QUELLEN, name + ".wav"), "--noise-scale", "0.5", "--noise-w-scale", "0.5",
                        *([] if nr is None else ["-s", str(nr)])], input=text, text=True, check=True)


def englisch():
    if "--neu" in sys.argv:
        sprechen_en()
    baue = lambda d, ende, figur, name: speichern(verkleiden(schneiden(laden(d + ".wav"), ende), figur), name)
    zeiten = [[baue(*teil, f"ot_{i}_{t}_en") for t, teil in zip("aref", szene)] for i, szene in enumerate(OUTTAKES_EN)]
    for z in zeiten:
        print(*z)
    for name, teil in NACHSPANN_EN.items():
        print(name, baue(*teil, name))
    with open(os.path.join(ZIEL, "outtakes_en.json"), "w") as f:
        json.dump(zeiten, f)


def main():
    os.makedirs(ZIEL, exist_ok=True)
    if "--en" in sys.argv:                               # nur die englische Fassung
        return englisch()
    if "--neu" in sys.argv:
        sprechen()
    baue = lambda d, ende, figur, name: speichern(verkleiden(schneiden(laden(d + ".wav"), ende), figur), name)
    zeiten = [[baue(*teil, f"ot_{i}_{t}") for t, teil in zip("aref", szene)] for i, szene in enumerate(OUTTAKES)]
    for z in zeiten:
        print(*z)
    for name, teil in NACHSPANN.items():
        print(name, baue(*teil, name))
    subprocess.run(["ffmpeg", "-v", "error", "-y", "-i", os.path.join(QUELLEN, "lachen_gruppe_3.ogg"), "-c:a", "libvorbis",
                    "-q:a", "4", os.path.join(ZIEL, "ot_lachen.ogg")], check=True)
    with open(os.path.join(ZIEL, "outtakes.json"), "w") as f:
        json.dump(zeiten, f)


if __name__ == "__main__":
    main()
