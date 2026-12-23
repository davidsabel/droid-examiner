# The Droid Examiner: source code

A game for exam practice in the first-semester course *Diskrete Strukturen* (discrete structures):
logic, sets, relations, proofs, graphs and algebra. Play it online: https://davidsabel.github.io/droid-examiner/
(German and English, switch under Options → "Sprache / Language").

The game itself is written in Python with pygame-ce; the web version is built with pygbag.
Comments and file names are in German. A German overview of all files is in `LIESMICH.md`.

## Run the game

Python 3.12 or newer is required.

    pip install pygame-ce
    python spiel.py

Tests: `python -m unittest discover -s tests -t .`

## How the tasks are checked with Lean

Every task in the game is generated at random by `aufgaben.py` (one generator per task type, listed in `GEN`).
Besides the text, each task carries its data in structured form (field `daten`). The Lean check uses exactly
this generator, so it checks the tasks that players actually see:

1. `lean_pruefen.py` generates random tasks for every task type, with a fixed seed.
2. `lean_saetze.py` turns the data of each task into Lean theorems that are provable exactly when the answer
   the game accepts as correct is indeed correct. For multiple-choice tasks it also shows that every other
   option is wrong.
3. Lean proves these theorems by computation, using the definitions of a Lean formalisation of the lecture notes
   (`lean/Chapter02` to `Chapter07`; `Chapter01` is the introduction) and helper lemmas in `lean/PruefVorspann.lean`. Only the standard axioms
   `propext`, `Classical.choice` and `Quot.sound` are allowed; `sorry`, new axioms and `native_decide` are rejected.
4. As a counter-check, `tests/test_lean.py` falsifies two answers per task type; Lean must reject them.

Task types whose answer is a text rather than a mathematical fact (terms, proof texts, ordering proof steps,
modelling) are not formalised; `lean_pruefen.py` lists them with reasons. The summary of the last run is in
`lean_ausgabe.txt`.

**Evidence from Lean itself:** the folder `lean_lauf/` contains every Lean file that was checked in that run
(4525 theorems in 14 files, `Pruefung0.lean` …) and, in `lean_lauf/LEAN_AUSGABE.txt`, Lean's unmodified output for
each file: exit code 0, no errors, and the axioms used. The run is deterministic; `python lean_pruefen.py --ablage lean_lauf`
regenerates the same files.

### Running the Lean check

You need [elan](https://github.com/leanprover/elan). The folder `lean_projekt/` is a minimal Lean project that
pins Lean 4.32.1 and Mathlib v4.32.1, the versions the check was run with.

    cd lean_projekt
    lake exe cache get        # once: downloads the prebuilt Mathlib (several GB)
    cd ..
    python lean_pruefen.py --anzahl 20 --prozesse 8

Options: `--anzahl` tasks per type, `--saat` seed, `--typ` only these types (prefix is enough), `--prozesse`
parallel Lean processes. Any other Lean project with Mathlib v4.32.1 works too: `LEAN_PROJEKT=<path> python lean_pruefen.py`.

## Credits

Idea, tasks and mathematics: David Sabel. Made with the help of AI: code and texts with Claude (Anthropic),
characters with ChatGPT, backgrounds with FLUX.1 [dev], music with ACE-Step. The full credits are at the end of the game.

## License

MIT, see `LICENSE`. The fonts in `assets/schrift/` have their own licenses.
