"""Englische Untertitel der Song-Videos: untertitel_en.txt + Zeiten der deutschen Zeilen -> untertitel_en.json.

Die deutschen Untertitel sind ins Video eingebrannt. Der Player der Web-Fassung legt den englischen Kasten genau
darüber, darum steht bei jeder Zeile auch die Breite des deutschen Kastens (Anteil der Videobreite).
Aufruf:  ../losspiele/.venv/bin/python untertitel_bauen.py      (danach web_bauen.py)
"""
import json
import os
import subprocess
import wave

HERE = os.path.dirname(os.path.abspath(__file__))
TEXT, ZIEL = os.path.join(HERE, "untertitel_en.txt"), os.path.join(HERE, "untertitel_en.json")
COMICS = os.path.join(HERE, "..", "ressourcen", "skins", "droiden", "comics")
VERSATZ = 3.05          # Sekunden: Titel und Überblendung vor dem Song (in allen Videos nachgemessen)


def lesen():
    """{Song: [englische Zeilen]}"""
    aus, name = {}, None
    for z in open(TEXT, encoding="utf-8").read().splitlines():
        if z.startswith("## "):
            name = z[3:].strip()
            aus[name] = []
        elif z.strip() and not z.startswith("#"):
            aus[name].append(z.strip())
    return aus


def breite(schrift, text):
    return round((schrift.size(text)[0] + 40) / 960, 3)      # Kasten: Text plus Rand, Video ist 960 breit


def main():
    import pygame
    pygame.font.init()
    datei = subprocess.run(["fc-match", "-f", "%{file}", "Noto Sans:bold"], capture_output=True, text=True).stdout
    schrift = pygame.font.Font(datei, 18)
    aus = {}
    for name, zeilen in lesen().items():
        ton = os.path.join(COMICS, name, "ton", "01_1")
        deutsch = json.load(open(ton + ".json", encoding="utf-8"))["untertitel"]
        if len(deutsch) != len(zeilen):
            raise SystemExit(f"{name}: {len(deutsch)} deutsche, aber {len(zeilen)} englische Zeilen")
        with wave.open(ton + ".wav") as w:
            ende = w.getnframes() / w.getframerate() + VERSATZ + 0.15
        aus[name] = {"ende": round(ende, 2),
                     "zeilen": [[round(t / 1000 + VERSATZ, 2), e, breite(schrift, d)] for (t, d), e in zip(deutsch, zeilen)]}
    with open(ZIEL, "w", encoding="utf-8") as f:
        json.dump(aus, f, ensure_ascii=False, indent=0)
    print(f"→ {ZIEL}: {len(aus)} Songs, {sum(len(a['zeilen']) for a in aus.values())} Zeilen")


if __name__ == "__main__":
    main()
