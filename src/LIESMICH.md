# The Droid Examiner

Online: https://davidsabel.github.io/droid-examiner/

## Starten

Nötig ist **Python ab 3.12** (spiel.py hat verschachtelte Anführungszeichen in f-Strings, 3.11 bricht mit einem Syntaxfehler ab).

- Starten: `pip install pygame-ce`, dann `python spiel.py`
- Tests: `python -m unittest discover -s tests -t .`

## Dateien

- spiel.py: Ablauf, Grafik und Minispiele
- aufgaben.py: alle Aufgabentypen (`GEN`). Das Feld `daten` enthält die Angaben einer Aufgabe in strukturierter Form für die Lean-Prüfung.
- welten.py, begriffe.py, erklaerungen.py: Level, Fachbegriffe, Erklärungen
- skript_abschnitte.py: zu jedem Aufgabentyp der Abschnitt im Skript
- sprache.py, englisch.tsv, englisch_texte.py: englische Fassung (Optionen → „Sprache / Language“). Neue Texte in englisch.tsv eintragen, dann `python englisch_bauen.py`.
- untertitel_en.txt, untertitel_en.json: englische Untertitel der Song-Videos (nur Web-Fassung)
- `*_bauen.py`, pokal_3d.py, trailer_schnitt.py: erzeugen Bilder, Ton und die Web-Fassung

## Prüfung mit Lean

    cd lean_projekt && lake exe cache get && cd ..      # einmalig: Mathlib v4.32.1 laden (einige GB)
    python lean_pruefen.py

Ein anderes Lean-Projekt mit derselben Mathlib-Version geht auch: `LEAN_PROJEKT=<Pfad> python lean_pruefen.py`.

Optionen: `--anzahl 20` (Aufgaben pro Typ), `--saat 0` (Startwert), `--typ A2_tafel R4` (nur diese Typen, der Anfang genügt), `--prozesse 8`,
`--ablage lean_lauf` (die geprüften Lean-Dateien und die unveränderte Ausgabe von Lean dort ablegen).

Beleg zum letzten Lauf: `lean_lauf/` mit allen geprüften Lean-Dateien und `lean_lauf/LEAN_AUSGABE.txt` (Ausgabe von Lean je Datei).

- lean_pruefen.py erzeugt zufällige Aufgaben mit festem Startwert, lean_saetze.py übersetzt ihre Daten in Lean-Sätze.
- Lean rechnet selbst. Die Lösung aus dem Spiel kommt nur als Behauptung vor. Bei Auswahlaufgaben wird auch gezeigt, dass jede andere Option falsch ist.
- Bei Typen mit wenigen verschiedenen Aufgaben werden alle Varianten geprüft, die in 2000 Ziehungen vorkommen.
- lean/ enthält die Formalisierung des Skripts (7 Kapitel) und PruefVorspann.lean mit den Hilfssätzen. Erlaubt sind nur die Standardaxiome propext, Classical.choice und Quot.sound.
- Nicht geprüft werden Begriffs- und Textfragen (Liste mit Gründen in `NICHT_GEPRUEFT`) und die Antworten, die Minispiele selbst bilden. Letztere rechnet tests/test_antworten.py nach.
- tests/test_lean.py verfälscht je Typ zwei Lösungen; Lean muss sie ablehnen. Ohne Lean-Projekt wird dieser Test übersprungen.
- Verwendete Version: Lean 4.32.1, Mathlib 520045ab14e26149ee970e2e617ca04b09bde5d6

## Neuer Aufgabentyp

1. Generator in aufgaben.py mit `daten` anlegen.
2. In lean_saetze.py einen Prüfer ergänzen oder den Typ mit Grund in `NICHT_GEPRUEFT` eintragen.
3. In skript_abschnitte.py den Abschnitt eintragen.

Fehlt 2 oder 3, schlagen die Tests fehl.
