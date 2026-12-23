"""Aufgaben für Droiden-Run: je Unterkapitel mehrere Generatoren.

Jeder Generator bekommt ein random.Random und liefert ein Aufgaben-dict:
    typ:        "mc" (Auswahl, genau eine Option richtig), "wf" (wahr/falsch) oder "zahl" (ganze Zahl)
    frage:      Text; Zeilen, die mit "|  " (Strich + 2 Leerzeichen) beginnen, werden in Festbreitenschrift gesetzt (Tabellen)
    optionen:   nur bei "mc": Liste von Texten
    loesung:    Index (mc), bool (wf) oder int (zahl)
    erklaerung: kurzer Lösungsweg, wird nach der Antwort gezeigt
    stufe:      1 (Einstieg) bis 3 (Klausurniveau)
    daten:      strukturierte Angaben (Formel als Tupel, Mengen, Relation, …) für die Lean-Prüfung, nicht für das Spiel

Eindeutigkeit: Lösungen werden berechnet, nicht eingetippt; bei "mc" prüft mc() per Funktion, dass genau
eine Option zutrifft. Die Selbstprüfung (python3 aufgaben.py) erzeugt jede Aufgabe viele Male und prüft das.
"""
import itertools
import math
import random
import re

import begriffe as _begriffe

GEN = {}            # id -> (funktion, stufe)


NICHT_IM_SPIEL = ("A2_ordnung", "A3_gleichung")          # kein Vorlesungsstoff: weder in Leveln noch in Training, Speed, Endlos


def im_spiel():
    return [g for g in GEN if g not in NICHT_IM_SPIEL]


def gen(gid, stufe=1):
    def deko(f):
        GEN[gid] = (f, stufe)
        return f
    return deko


_TIEF = str.maketrans("0123456789mnp", "₀₁₂₃₄₅₆₇₈₉ₘₙₚ")


def tiefstellen(s):
    """K_5 → K₅, K_3,3 → K₃,₃, C_6 → C₆, ℤ_12 → ℤ₁₂, K_n → Kₙ"""
    return re.sub(r"([ℤKC])_(\d+(?:,\d+)?|[mnp](?:,n)?)", lambda m: m[1] + m[2].translate(_TIEF), s)


def erzeuge(gid, r=None):
    f, stufe = GEN[gid]
    a = f(r or random.Random())
    for feld in ("frage", "erklaerung"):
        if isinstance(a.get(feld), str):
            a[feld] = tiefstellen(a[feld])
    if "optionen" in a:
        a["optionen"] = [tiefstellen(o) if isinstance(o, str) else o for o in a["optionen"]]
    a.setdefault("stufe", stufe)
    a["gen"] = gid
    return a


def mc(frage, richtig, falsche, r, erklaerung="", pruef=None, daten=None, opt=None):
    """Auswahlaufgabe: richtig + bis zu 3 verschiedene falsche Optionen, gemischt.
    pruef(option) -> bool: optionale Kontrolle, dass genau die richtige Option zutrifft.
    daten: strukturierte Angaben für die Lean-Prüfung; opt: Optionstext -> strukturierte Form (landet in daten["opt"])."""
    falsche = [f for f in dict.fromkeys(falsche) if f != richtig][:3]
    opts = [richtig] + falsche
    r.shuffle(opts)
    if pruef is not None:
        treffer = [o for o in opts if pruef(o)]
        assert treffer == [richtig], (frage, treffer)
    a = {"typ": "mc", "frage": frage, "optionen": opts, "loesung": opts.index(richtig), "erklaerung": erklaerung}
    if opt is not None:
        daten = dict(daten or {}, opt=[opt[o] for o in opts])
    return mit_daten(a, daten)


def mit_daten(a, daten):
    """Strukturierte Daten der Aufgabe (Formel, Mengen, Relation, …) für lean_pruefen.py; das Spiel benutzt sie nicht."""
    if daten is not None:
        a["daten"] = daten
    return a


def wf(frage, wert, erklaerung="", daten=None):
    return mit_daten({"typ": "wf", "frage": frage, "loesung": bool(wert), "erklaerung": erklaerung}, daten)


def zahl(frage, wert, erklaerung="", daten=None):
    return mit_daten({"typ": "zahl", "frage": frage, "loesung": int(wert), "erklaerung": erklaerung}, daten)


def menge(xs):
    xs = sorted(xs)
    return "∅" if not xs else "{" + ", ".join(str(x) for x in xs) + "}"


# ---------------------------------------------------------------- Aussagenlogik: Formeln als Tupel
SYM = {"and": "∧", "or": "∨", "imp": "→", "eq": "↔"}
OP_ZU = {z: o for o, z in SYM.items()}              # "∧" -> "and", …
VA, VB = ("var", "A"), ("var", "B")


def zufallsformel(r, vars_, tiefe):
    if tiefe == 0 or r.random() < 0.25:
        v = ("var", r.choice(vars_))
        return ("not", v) if r.random() < 0.3 else v
    if r.random() < 0.15:
        return ("not", zufallsformel(r, vars_, tiefe - 1))
    return (r.choice(["and", "or", "imp", "eq", "and", "or"]), zufallsformel(r, vars_, tiefe - 1),
            zufallsformel(r, vars_, tiefe - 1))


def text(f, aussen=True):
    if f[0] == "var":
        return f[1]
    if f[0] == "not":
        return "¬" + text(f[1], False)
    s = f"{text(f[1], False)} {SYM[f[0]]} {text(f[2], False)}"
    return s if aussen else "(" + s + ")"


def wert(f, b):
    o = f[0]
    if o == "var":
        return b[f[1]]
    if o == "not":
        return not wert(f[1], b)
    x, y = wert(f[1], b), wert(f[2], b)
    return {"and": x and y, "or": x or y, "imp": (not x) or y, "eq": x == y}[o]


def variablen(*fs):
    s = set()

    def sammeln(f):
        if f[0] == "var":
            s.add(f[1])
        else:
            for g in f[1:]:
                sammeln(g)
    for f in fs:
        sammeln(f)
    return sorted(s)


def _bel(b):
    return ", ".join(f"{v} = {WF(x)}" for v, x in b.items())


def belegungen(vs):
    for werte in itertools.product([False, True], repeat=len(vs)):
        yield dict(zip(vs, werte))


def aequivalent(f, g):
    vs = variablen(f, g)
    return all(wert(f, b) == wert(g, b) for b in belegungen(vs))


def WF(x):
    return "w" if x else "f"


@gen("L1_auswerten", 1)
def _(r):
    vs = ["A", "B", "C"][:r.choice([2, 3])]
    f = zufallsformel(r, vs, 2)
    while len(variablen(f)) < 2 or f[0] in ("var", "not"):
        f = zufallsformel(r, vs, 2)
    b = {v: r.random() < 0.5 for v in variablen(f)}
    bel = ", ".join(f"{v} = {WF(b[v])}" for v in variablen(f))
    return wf(f"Belegung: {bel}\nIst die Formel  {text(f)}  wahr?", wert(f, b),
              f"Von innen nach außen auswerten: {text(f)} ist unter dieser Belegung {WF(wert(f, b))}.",
              daten={"formel": f, "belegung": b})


@gen("L1_belegung", 1)
def _(r):
    """Klausurstil „Geben Sie eine Belegung an, sodass …“: jede passende Belegung zählt."""
    while True:
        vs = ["A", "B", "C"][:r.choice([2, 2, 3])]
        f = zufallsformel(r, vs, 2)
        vs = variablen(f)
        if len(vs) < 2 or f[0] in ("var", "not"):
            continue
        ziel = r.random() < 0.5
        ok = [[b[v] for v in vs] for b in belegungen(vs) if wert(f, b) == ziel]
        if 1 <= len(ok) <= 2 ** len(vs) - 1:
            break
    return {"typ": "belegung", "vars": vs, "daten": {"formel": f, "ziel": ziel}, "loesung": ok[0], "gueltig": ok,
            "frage": f"Gib eine Belegung an, unter der die Formel  {text(f)}  {'wahr' if ziel else 'falsch'} ist.",
            "erklaerung": f"Passend sind genau {len(ok)} von {2 ** len(vs)} Belegungen. Prüfen: Belegung einsetzen "
                          "und von innen nach außen auswerten."}


@gen("L0_junktor", 1)
def _(r):
    a, b = r.random() < 0.5, r.random() < 0.5
    j = r.choice(["∧", "∨", "→", "↔", "¬"])
    if j == "¬":
        return wf(f"A ist {WF(a)}. Ist  ¬A  wahr?", not a, "¬A ist genau dann wahr, wenn A falsch ist.",
                  daten={"formel": ("not", VA), "belegung": {"A": a}})
    w = {"∧": a and b, "∨": a or b, "→": (not a) or b, "↔": a == b}[j]
    regel = {"∧": "A ∧ B ist nur wahr, wenn beide wahr sind.",
             "∨": "A ∨ B ist wahr, wenn mindestens eines wahr ist (einschließendes Oder).",
             "→": "A → B ist nur falsch, wenn A wahr und B falsch ist.",
             "↔": "A ↔ B ist wahr, wenn beide den gleichen Wahrheitswert haben."}[j]
    return wf(f"A ist {WF(a)}, B ist {WF(b)}. Ist  A {j} B  wahr?", w, regel,
              daten={"formel": (OP_ZU[j], VA, VB), "belegung": {"A": a, "B": b}})


@gen("L0_junktor_zeile", 1)
def _(r):
    j = r.choice(["∧", "∨", "→", "↔"])
    f = {"∧": lambda a, b: a and b, "∨": lambda a, b: a or b, "→": lambda a, b: (not a) or b, "↔": lambda a, b: a == b}[j]
    n = sum(f(a, b) for a in (False, True) for b in (False, True))
    return zahl(f"In wie vielen der 4 Zeilen der Wahrheitstafel ist  A {j} B  wahr?", n,
                "Die vier Belegungen ww, wf, fw, ff einzeln prüfen.",
              daten={"formel": (OP_ZU[j], VA, VB)})


@gen("L0_quantor", 1)
def _(r):
    D = sorted(r.sample(range(1, 10), r.randint(3, 5)))
    k = r.randint(2, 9)
    q = r.choice(["∀", "∃"])
    art, f, ps = r.choice([(f"x > {k}", lambda x: x > k, (">", "x", k)), (f"x < {k}", lambda x: x < k, ("<", "x", k)),
                           ("x ist gerade", lambda x: x % 2 == 0, ("teilbar", "x", 2)),
                           ("x ist ungerade", lambda x: x % 2 == 1, ("¬", ("teilbar", "x", 2))),
                           (f"x ≠ {k}", lambda x: x != k, ("≠", "x", k))])
    w = all(f(x) for x in D) if q == "∀" else any(f(x) for x in D)
    return wf(f"D = {menge(D)}. Gilt  {q}x ∈ D: {art} ?", w,
              "∀: Die Aussage muss für jedes Element gelten. ∃: Ein passendes Element genügt.",
              daten={"D": D, "formel": (q, "x", ps)})


@gen("L1_zeilen", 1)
def _(r):
    n = r.randint(2, 6)
    vs = ", ".join("ABCDEFG"[:n])
    return zahl(f"Wie viele Zeilen hat die Wahrheitstafel einer Formel mit den Variablen {vs}?", 2 ** n,
                f"Jede der {n} Variablen ist w oder f: 2^{n} = {2 ** n} Belegungen.",
              daten={"n": n})


@gen("L1_modelle", 2)
def _(r):
    vs = ["A", "B", "C"]
    while True:
        f = zufallsformel(r, vs, 2)
        if len(variablen(f)) == 3:
            break
    n = sum(wert(f, b) for b in belegungen(vs))
    return zahl(f"Unter wie vielen der 8 Belegungen von A, B, C ist  {text(f)}  wahr?", n,
                "Wahrheitstafel mit 8 Zeilen aufstellen und die w-Zeilen zählen.",
              daten={"formel": f})


@gen("L1_implikation", 1)
def _(r):
    a, b = r.random() < 0.5, r.random() < 0.5
    return wf(f"A ist {WF(a)}, B ist {WF(b)}. Ist  A → B  wahr?", (not a) or b,
              "A → B ist nur dann falsch, wenn A wahr und B falsch ist.",
              daten={"formel": ("imp", VA, VB), "belegung": {"A": a, "B": b}})


def umformungen(f):
    """Äquivalente Umformungen (Gesetze) einer Formel; liefert (Formel, Gesetz)."""
    o = f[0]
    out = []
    if o == "not" and f[1][0] == "and":
        out.append((("or", ("not", f[1][1]), ("not", f[1][2])), "De Morgan"))
    if o == "not" and f[1][0] == "or":
        out.append((("and", ("not", f[1][1]), ("not", f[1][2])), "De Morgan"))
    if o == "imp":
        out.append((("or", ("not", f[1]), f[2]), "A → B ≡ ¬A ∨ B"))
        out.append((("imp", ("not", f[2]), ("not", f[1])), "Kontraposition"))
    if o in ("and", "or"):
        out.append(((o, f[2], f[1]), "Kommutativität"))
    if o == "not" and f[1][0] == "not":
        out.append((f[1][1], "doppelte Negation"))
    if o == "not" and f[1][0] == "imp":
        out.append((("and", f[1][1], ("not", f[1][2])), "¬(A → B) ≡ A ∧ ¬B"))
    return out


def faelschungen(f, r):
    """Typische Fehler: sehen ähnlich aus, sind aber nicht äquivalent (wird geprüft)."""
    o = f[0]
    c = []
    if o == "not" and f[1][0] in ("and", "or"):
        a, b = f[1][1], f[1][2]
        anders = "or" if f[1][0] == "and" else "and"
        c += [(f[1][0], ("not", a), ("not", b)), (anders, a, b), (anders, ("not", a), b)]
    if o == "imp":
        a, b = f[1], f[2]
        c += [("imp", b, a), ("imp", ("not", a), ("not", b)), ("or", a, ("not", b)), ("and", ("not", a), b)]
    if o == "not" and f[1][0] == "imp":
        a, b = f[1][1], f[1][2]
        c += [("imp", ("not", a), ("not", b)), ("and", ("not", a), b), ("or", ("not", a), b)]
    c += [zufallsformel(r, variablen(f), 2) for _ in range(6)]
    return [g for g in c if not aequivalent(f, g)]


@gen("L2_gesetze", 2)
def _(r):
    A, B = ("var", "A"), ("var", "B")
    basis = [("not", ("and", A, B)), ("not", ("or", A, B)), ("imp", A, B), ("not", ("imp", A, B)),
             ("not", ("and", A, ("not", B))), ("imp", ("not", A), B)]
    f = r.choice(basis)
    um = umformungen(f)
    g, gesetz = r.choice(um)
    fl = faelschungen(f, r)
    falsch = [text(x) for x in fl]
    falsch = [x for x in dict.fromkeys(falsch) if x != text(g)]
    r.shuffle(falsch)
    return mc(f"Welche Formel ist äquivalent zu  {text(f)} ?", text(g), falsch[:3], r, f"Gesetz: {gesetz}.",
              daten={"formel": f}, opt={text(x): x for x in [g] + fl})


@gen("L2_tautologie_gesetz", 2)
def _(r):
    A, B, C = ("var", "A"), ("var", "B"), ("var", "C")
    paare = [
        (("and", A, ("or", B, C)), ("or", ("and", A, B), ("and", A, C)), "Distributivgesetz"),
        (("or", A, ("and", B, C)), ("and", ("or", A, B), ("or", A, C)), "Distributivgesetz"),
        (("or", A, ("and", A, B)), A, "Absorption"),
        (("and", A, ("or", A, B)), A, "Absorption"),
        (("not", ("and", A, B)), ("or", ("not", A), ("not", B)), "De Morgan"),
        (("imp", A, B), ("imp", ("not", B), ("not", A)), "Kontraposition"),
        (("and", A, ("or", B, C)), ("or", ("and", A, B), C), None),
        (("imp", A, B), ("imp", B, A), None),
        (("not", ("or", A, B)), ("or", ("not", A), ("not", B)), None),
        (("or", A, ("and", A, B)), B, None),
        (("imp", ("and", A, B), C), ("imp", A, ("imp", B, C)), "Exportation"),
        (("imp", ("or", A, B), C), ("or", ("imp", A, C), ("imp", B, C)), None),
    ]
    f, g, gesetz = r.choice(paare)
    w = aequivalent(f, g)
    assert w == (gesetz is not None)
    a = wf(f"Gilt  {text(f)}  ≡  {text(g)} ?", w,
           f"Ja: {gesetz}." if w else "Nein: Es gibt eine Belegung, unter der beide Seiten verschieden sind.",
           daten={"links": f, "rechts": g})
    if not w:
        b = next(b for b in belegungen(variablen(f, g)) if wert(f, b) != wert(g, b))
        a["gegenbeispiel"] = (f"Belegung {_bel(b)}: links {WF(wert(f, b))}, rechts {WF(wert(g, b))}.")
    return a


VOLLST = {"{¬, ∧}": True, "{¬, ∨}": True, "{¬, →}": True, "{NAND}": True, "{NOR}": True, "{→, 0}": True,
          "{∧, ∨}": False, "{∧, ∨, →}": False, "{↔, ¬}": False, "{∨}": False, "{→}": False, "{∧, ↔}": False,
          "{∧, ∨, ↔}": False}
VOLLST_GRUND = ("Nicht vollständig sind Mengen, deren Junktoren alle 1 erhalten (∧, ∨, →, ↔: alles w ergibt w) "
                "oder die nur ¬ und ↔ enthalten (damit lässt sich ∧ nicht ausdrücken).")


@gen("L3_vollstaendig", 2)
def _(r):
    ja = [k for k, v in VOLLST.items() if v]
    nein = [k for k, v in VOLLST.items() if not v]
    if r.random() < 0.5:
        return mc("Welche Junktormenge ist funktional vollständig?", r.choice(ja), r.sample(nein, 3), r,
                  VOLLST_GRUND, pruef=lambda o: VOLLST[o],
                  daten={"gesucht": True}, opt={k: k.strip("{}").split(", ") for k in VOLLST})
    return mc("Welche Junktormenge ist NICHT funktional vollständig?", r.choice(nein), r.sample(ja, 3), r,
              VOLLST_GRUND, pruef=lambda o: not VOLLST[o],
              daten={"gesucht": False}, opt={k: k.strip("{}").split(", ") for k in VOLLST})


@gen("L3_anzahl", 2)
def _(r):
    n = r.randint(1, 3)
    return zahl(f"Wie viele verschiedene {n}-stellige Boolesche Funktionen gibt es?", 2 ** (2 ** n),
                f"Eine Funktion legt für jede der 2^{n} = {2 ** n} Belegungen w oder f fest: 2^{2 ** n}.",
              daten={"n": n})


@gen("L3_ausdruecken", 1)
def _(r):
    A, B = ("var", "A"), ("var", "B")
    ziel, richtig, falsch = r.choice([
        ("A ∨ B", ("not", ("and", ("not", A), ("not", B))),
         [("not", ("and", A, B)), ("and", ("not", A), ("not", B)), ("not", ("and", A, ("not", B)))]),
        ("A ∧ B", ("not", ("or", ("not", A), ("not", B))),
         [("not", ("or", A, B)), ("or", ("not", A), ("not", B)), ("not", ("or", ("not", A), B))]),
        ("A → B", ("not", ("and", A, ("not", B))),
         [("not", ("and", ("not", A), B)), ("and", ("not", A), B), ("not", ("and", A, B))]),
    ])
    zf = {"A ∨ B": ("or", A, B), "A ∧ B": ("and", A, B), "A → B": ("imp", A, B)}[ziel]
    return mc(f"Welche Formel drückt  {ziel}  nur mit ¬ und dem anderen Junktor aus?", text(richtig),
              [text(x) for x in falsch], r, "De Morgan bzw. A → B ≡ ¬(A ∧ ¬B).",
              pruef=lambda o: aequivalent(zf, {text(x): x for x in falsch + [richtig]}[o]),
              daten={"ziel": zf}, opt={text(x): x for x in falsch + [richtig]})


KLASSEN = ["Tautologie", "erfüllbar, aber keine Tautologie", "unerfüllbar"]


def klasse(f):
    vs = variablen(f)
    n = sum(wert(f, b) for b in belegungen(vs))
    return 0 if n == 2 ** len(vs) else (2 if n == 0 else 1)


@gen("L4_klasse", 2)
def _(r):
    ziel = r.randrange(3)
    for _ in range(5000):
        f = zufallsformel(r, ["A", "B"], 3)
        if klasse(f) == ziel and len(variablen(f)) == 2 and len(text(f)) <= 34:
            break
    else:
        f = [("or", ("var", "A"), ("not", ("var", "A"))), ("var", "A"), ("and", ("var", "A"), ("not", ("var", "A")))][ziel]
    k = klasse(f)
    return {"typ": "mc", "frage": f"Was ist  {text(f)} ?", "optionen": KLASSEN, "loesung": k, "daten": {"formel": f},
            "erklaerung": "Wahrheitstafel: alle Zeilen w = Tautologie, keine Zeile w = unerfüllbar."}


@gen("L4_folgerung", 3)
def _(r):
    A, B, C = ("var", "A"), ("var", "B"), ("var", "C")
    pr, sch = r.choice([
        ([("imp", A, B), A], B), ([("imp", A, B), ("not", B)], ("not", A)), ([("imp", A, B), B], A),
        ([("imp", A, B), ("not", A)], ("not", B)), ([("or", A, B), ("not", A)], B),
        ([("imp", A, B), ("imp", B, C)], ("imp", A, C)), ([("imp", A, B), ("imp", A, C)], ("imp", B, C)),
        ([("or", A, B), ("imp", A, C), ("imp", B, C)], C),
    ])
    vs = variablen(*pr, sch)
    gilt = all(wert(sch, b) for b in belegungen(vs) if all(wert(p, b) for p in pr))
    praemisse = pr[0]
    for p in pr[1:]:
        praemisse = ("and", praemisse, p)
    f = ("imp", praemisse, sch)                         # Schlussregel als eine Formel (Notation wie im Skript)
    a = wf(f"Ist  {text(f)}  eine Tautologie?", gilt,
              "Ja: In jeder Zeile, in der der linke Teil wahr ist, ist auch der rechte Teil wahr." if gilt else
              "Nein: Es gibt eine Belegung, die den linken Teil wahr und den rechten falsch macht.",
           daten={"formel": f})
    if not gilt:
        b = next(b for b in belegungen(vs) if all(wert(p, b) for p in pr) and not wert(sch, b))
        a["gegenbeispiel"] = f"Belegung {_bel(b)}: links w, rechts f – also ist die Formel falsch."
    return a


@gen("L5_quantoren", 2)
def _(r):
    a = r.choice([0, 1])
    b = a + r.randint(3, 5)
    D = list(range(a, b + 1))
    k = r.randint(2, 6)
    m = r.choice([2, 3])
    aussagen = [                                         # (Text, Wahrheitswert, Struktur für die Lean-Prüfung)
        ("∀x ∃y: x < y", all(any(x < y for y in D) for x in D), ("∀", "x", ("∃", "y", ("<", "x", "y")))),
        ("∃y ∀x: x ≤ y", any(all(x <= y for x in D) for y in D), ("∃", "y", ("∀", "x", ("≤", "x", "y")))),
        (f"∀x ∃y: x + y = {k}", all(any(x + y == k for y in D) for x in D), ("∀", "x", ("∃", "y", ("=", ("+", "x", "y"), k)))),
        (f"∃x ∀y: x + y ≥ {k}", any(all(x + y >= k for y in D) for x in D), ("∃", "x", ("∀", "y", ("≥", ("+", "x", "y"), k)))),
        ("∃x ∀y: x · y = 0", any(all(x * y == 0 for y in D) for x in D), ("∃", "x", ("∀", "y", ("=", ("·", "x", "y"), 0)))),
        ("∀x: x² ≥ x", all(x * x >= x for x in D), ("∀", "x", ("≥", ("·", "x", "x"), "x"))),
        (f"∀x ∃y: x + y ist durch {m} teilbar", all(any((x + y) % m == 0 for y in D) for x in D),
         ("∀", "x", ("∃", "y", ("teilbar", ("+", "x", "y"), m)))),
        ("∀x ∀y: x ≤ y ∨ y ≤ x", True, ("∀", "x", ("∀", "y", ("∨", ("≤", "x", "y"), ("≤", "y", "x"))))),
        (f"∃x: x² = {k}", any(x * x == k for x in D), ("∃", "x", ("=", ("·", "x", "x"), k))),
    ]
    s, w, struktur = r.choice(aussagen)
    return wf(f"Grundmenge D = {menge(D)} (x, y ∈ D).\nGilt  {s} ?", w,
              "Alle Elemente von D durchprobieren: ∀ verlangt jedes, ∃ mindestens eines.",
              daten={"D": D, "formel": struktur})


@gen("L5_verteilen", 2)
def _(r):
    """∀ über ∧ und ∃ über ∨ gelten, ∀ über ∨ und ∃ über ∧ nicht (Skript: Äquivalenzen mit Quantoren)."""
    q, j = r.choice("∀∃"), r.choice("∧∨")
    gilt = (q, j) in (("∀", "∧"), ("∃", "∨"))
    innen = lambda q, j: f"{q}x: (P(x) {j} Q(x))"
    aussen = lambda q, j: f"({q}x: P(x)) {j} ({q}x: Q(x))"
    struktur = {f(q_, j_): (art_, q_, j_) for art_, f in (("innen", innen), ("aussen", aussen)) for q_ in "∀∃" for j_ in "∧∨"}
    regel = "Erlaubt: ∀ über ∧ und ∃ über ∨.  Verboten: ∀ über ∨ und ∃ über ∧."
    beispiel = {("∀", "∨"): "Jede natürliche Zahl ist gerade oder ungerade, aber weder sind alle gerade noch alle ungerade.",
                ("∃", "∧"): "Es gibt gerade und es gibt ungerade Zahlen, aber keine Zahl ist beides."}
    if r.random() < 0.5:
        links, rechts = innen(q, j), aussen(q, j)
        if r.random() < 0.5:
            links, rechts = rechts, links
        return wf(f"Gilt für alle Aussageformen P und Q:\n{links}  ≡  {rechts} ?", gilt, regel if gilt else f"{beispiel[q, j]}  {regel}",
                  daten={"links": struktur[links], "rechts": struktur[rechts]})
    if r.random() < 0.5:
        q, j = r.choice([("∀", "∧"), ("∃", "∨")])
        a, b = "∀∃".replace(q, ""), "∧∨".replace(j, "")
        return mc(f"Welche Formel ist äquivalent zu  {innen(q, j)} ?", aussen(q, j), [aussen(q, b), aussen(a, j), aussen(a, b)], r, regel,
                  daten={"formel": ("innen", q, j)}, opt=struktur)
    q, j = r.choice([("∀", "∨"), ("∃", "∧")])
    wahr, falsch = (innen, aussen) if q == "∀" else (aussen, innen)
    return mc(f"Grundmenge ℕ.  P(x): x ist gerade,  Q(x): x ist ungerade.\nWelche Aussage ist wahr?", wahr(q, j),
              [falsch(q, j), aussen("∀", "∧"), innen("∀", "∧")], r, beispiel[q, j],
              daten={"P": "gerade", "Q": "ungerade"}, opt=struktur)


@gen("L5_negation", 1)
def _(r):
    P = r.choice(["P", "Q", "R"])
    q1, q2 = r.choice([("∀", "∃"), ("∃", "∀"), ("∀", "∀"), ("∃", "∃")])
    neg = {"∀": "∃", "∃": "∀"}
    richtig = f"{neg[q1]}x {neg[q2]}y: ¬{P}(x, y)"
    falsch = [f"{q1}x {q2}y: ¬{P}(x, y)", f"{neg[q1]}x {q2}y: ¬{P}(x, y)", f"{q1}x {neg[q2]}y: ¬{P}(x, y)",
              f"{neg[q1]}x {neg[q2]}y: {P}(x, y)"]
    return mc(f"Was ist die Negation von  {q1}x {q2}y: {P}(x, y) ?", richtig, falsch, r,
              "Negation zieht nach innen und dreht jeden Quantor um: ¬∀ = ∃¬, ¬∃ = ∀¬.",
              daten={"formel": (q1, q2)}, opt={f"{a}x {b}y: {n}{P}(x, y)": (a, b, n == "¬") for a in "∀∃" for b in "∀∃" for n in ("", "¬")})


# ---------------------------------------------------------------- Mengen
def zmenge(r, lo=1, hi=9, k=None):
    k = k if k is not None else r.randint(2, 5)
    return set(r.sample(range(lo, hi + 1), k))


@gen("M1_beschreiben", 1)
def _(r):
    n = r.choice([20, 24, 30, 36])
    k = r.choice([2, 3, 4, 5])
    art, f, ps = r.choice([("durch {k} teilbar", lambda x: x % k == 0, ("teilbar", "x", k)),
                           ("nicht durch {k} teilbar", lambda x: x % k != 0, ("¬", ("teilbar", "x", k))),
                           ("durch {k} teilbar und gerade", lambda x: x % k == 0 and x % 2 == 0,
                            ("∧", ("teilbar", "x", k), ("teilbar", "x", 2))),
                           ("eine Quadratzahl", lambda x: int(math.isqrt(x)) ** 2 == x, ("quadrat", "x"))])
    art = art.format(k=k)
    c = sum(1 for x in range(1, n + 1) if f(x))
    return zahl(f"Wie viele Elemente hat  {{x ∈ {{1, …, {n}}} | x ist {art}}} ?", c, "Elemente aufzählen und zählen.",
              daten={"n": n, "praedikat": ps})


@gen("M1_element", 1)
def _(r):
    A = zmenge(r)
    fragen = [("∅ ∈ A", False, ([], "∈")), ("∅ ⊆ A", True, ([], "⊆")), (f"{min(A)} ∈ A", True, (min(A), "∈")),
              (f"{{{min(A)}}} ∈ A", False, ([min(A)], "∈")), (f"{{{min(A)}}} ⊆ A", True, ([min(A)], "⊆")),
              (f"{max(A) + 1} ∈ A", False, (max(A) + 1, "∈")), ("A ⊆ A", True, ("A", "⊆")), ("A ∈ A", False, ("A", "∈"))]
    s, w, struktur = r.choice(fragen)
    return wf(f"A = {menge(A)}. Gilt  {s} ?", w,
              "∈ fragt nach einem Element, ⊆ nach einer Teilmenge. ∅ ist Teilmenge jeder Menge, aber kein Element von A.",
              daten={"A": sorted(A), "links": struktur[0], "zeichen": struktur[1]})


@gen("M1_potenzmenge_klein", 2)
def _(r):
    fragen = [("|{∅}|", 1, [[]]), ("|∅|", 0, []), ("|{∅, {∅}}|", 2, [[], [[]]]), ("|P(∅)|", 1, ("P", [])),
              ("|P({∅})|", 2, ("P", [[]])), ("|P(P(∅))|", 2, ("P", ("P", []))), ("|{{1, 2}, {2, 1}}|", 1, [[1, 2], [2, 1]]),
              ("|{1, {1}, {1, {1}}}|", 3, [1, [1], [1, [1]]]), ("|{1, 1, 2, 2, 3}|", 3, [1, 1, 2, 2, 3])]
    s, w, struktur = r.choice(fragen)
    return zahl(f"Bestimme  {s} .", w, "Gleiche Elemente zählen nur einmal; {∅} ist nicht leer, sondern enthält ∅.",
              daten={"menge": struktur})


OPS = {"∪": lambda a, b: a | b, "∩": lambda a, b: a & b, "\\": lambda a, b: a - b}


@gen("M2_operation", 1)
def _(r):
    A, B = zmenge(r), zmenge(r)
    op = r.choice(list(OPS))
    erg = OPS[op](A, B)
    falsch = [menge(OPS[o](A, B)) for o in OPS if OPS[o](A, B) != erg] + [menge(OPS["\\"](B, A))]
    return mc(f"A = {menge(A)},  B = {menge(B)}.\nWas ist  A {op} B ?", menge(erg), falsch, r,
              {"∪": "Alle Elemente aus A oder B.", "∩": "Elemente, die in A und B liegen.",
               "\\": "Elemente aus A, die nicht in B liegen."}[op],
              daten={"A": sorted(A), "B": sorted(B), "op": op}, opt={menge(m): sorted(m) for m in [f(x, y) for f in OPS.values() for x, y in ((A, B), (B, A))]})


@gen("M2_element", 1)
def _(r):
    """Klausurstil „Geben Sie ein Element an …“: jedes passende Element zählt."""
    while True:
        A, B = zmenge(r, k=r.randint(3, 6)), zmenge(r, k=r.randint(3, 6))
        op = r.choice(list(OPS))
        erg = sorted(OPS[op](A, B))
        if erg:
            break
    return {"typ": "zahl", "loesung": erg[0], "gueltig": erg, "daten": {"A": sorted(A), "B": sorted(B), "op": op},
            "frage": f"A = {menge(A)},  B = {menge(B)}.\nGib ein Element von  A {op} B  an.",
            "erklaerung": f"A {op} B = {menge(set(erg))}."}


@gen("M2_anzahl", 2)
def _(r):
    U = set(range(1, 11))
    A, B, C = zmenge(r, k=r.randint(3, 6)), zmenge(r, k=r.randint(3, 6)), zmenge(r, k=r.randint(3, 6))
    ausdr = [("(A ∪ B) ∩ C", (A | B) & C, ("∩", ("∪", "A", "B"), "C")), ("A \\ (B ∪ C)", A - (B | C), ("\\", "A", ("∪", "B", "C"))),
             ("(A ∩ B) ∪ C", (A & B) | C, ("∪", ("∩", "A", "B"), "C")), (f"{strich('A')} ∩ B", (U - A) & B, ("∩", ("komp", "A"), "B"))]
    s, e, struktur = r.choice(ausdr)
    gegeben = ",  ".join(f"{n} = {menge(m)}" for n, m in (("A", A), ("B", B), ("C", C)) if n in s)
    return zahl(f"U = {{1, …, 10}},  {gegeben}.\nWie viele Elemente hat  {s} ?",
                len(e), f"{s} = {menge(e)}.",
              daten={"U": sorted(U), "A": sorted(A), "B": sorted(B), "C": sorted(C), "ausdruck": struktur})


def strich(t):
    """Komplement wie im Skript: Überstrich über dem ganzen Ausdruck (spiel.txt zeichnet ihn durchgehend)."""
    return "".join(c + "\u0305" for c in t.replace(" ", "\u00a0"))


GESETZE = [
    ("A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)", lambda A, B, C, U: A & (B | C) == (A & B) | (A & C)),
    ("A ∪ (B ∩ C) = (A ∪ B) ∩ C", lambda A, B, C, U: A | (B & C) == (A | B) & C),
    ("A \\ (B ∪ C) = (A \\ B) ∩ (A \\ C)", lambda A, B, C, U: A - (B | C) == (A - B) & (A - C)),
    ("A \\ (B ∩ C) = (A \\ B) ∩ (A \\ C)", lambda A, B, C, U: A - (B & C) == (A - B) & (A - C)),
    ("(A \\ B) ∪ B = A", lambda A, B, C, U: (A - B) | B == A),
    ("(A \\ B) ∪ (A ∩ B) = A", lambda A, B, C, U: (A - B) | (A & B) == A),
    (f"{strich('A ∩ B')} = {strich('A')} ∪ {strich('B')}", lambda A, B, C, U: U - (A & B) == (U - A) | (U - B)),
    (f"{strich('A ∪ B')} = {strich('A')} ∪ {strich('B')}", lambda A, B, C, U: U - (A | B) == (U - A) | (U - B)),
    ("A ⊆ B  →  A ∩ B = A", lambda A, B, C, U: not A <= B or A & B == A),
    ("A ∩ B = ∅  →  A = ∅ oder B = ∅", lambda A, B, C, U: bool(A & B) or not A or not B),
    ("A ∪ B = A ∪ C  →  B = C", lambda A, B, C, U: A | B != A | C or B == C),
    ("A \\ B = B \\ A", lambda A, B, C, U: A - B == B - A),
    ("(A ∪ B) \\ C = (A \\ C) ∪ (B \\ C)", lambda A, B, C, U: (A | B) - C == (A - C) | (B - C)),
]


@gen("M3_gesetz", 2)
def _(r):
    s, f = r.choice(GESETZE)
    U = set(range(5))
    teil = [set(x for x in U if m >> x & 1) for m in range(32)]
    gilt = all(f(A, B, C, U) for A in teil for B in teil for C in teil)
    namen = [m for m in "ABC" if m in s]                 # nur die Mengen nennen, die auch vorkommen
    quant = (f"alle Mengen {', '.join(namen)} ⊆ U" if len(namen) > 1 else f"alle Mengen {namen[0]} ⊆ U") \
        if "\u0305" in s else (f"alle Mengen {', '.join(namen)}" if len(namen) > 1 else f"alle Mengen {namen[0]}")
    a = wf(f"Gilt für {quant}:\n{s} ?", gilt,
           "Ja: mit Venn-Diagramm oder Elementargument (x ∈ links ↔ x ∈ rechts) zeigen." if gilt else
           "Nein: Ein Gegenbeispiel mit kleinen Mengen genügt.",
           daten={"gesetz": s})
    if not gilt:                                         # kleinstes Gegenbeispiel suchen
        klein = sorted(teil, key=len)
        A, B, C = min(((A, B, C) for A in klein[:16] for B in klein[:16] for C in klein[:16] if not f(A, B, C, U)),
                      key=lambda t: sum(map(len, t)))
        mg = lambda m: "{" + ", ".join(map(str, sorted(m))) + "}" if m else "∅"
        a["gegenbeispiel"] = ", ".join(f"{n} = {mg(m)}" for n, m in zip("ABC", (A, B, C)) if n in namen) + \
            (", U = {0, …, 4}" if "\u0305" in s else "") + " – dann sind beide Seiten verschieden."
    return a


@gen("M3_logik", 1)
def _(r):
    paare = [("A ∩ B", "x ∈ A ∧ x ∈ B"), ("A ∪ B", "x ∈ A ∨ x ∈ B"), ("A \\ B", "x ∈ A ∧ x ∉ B"),
             ("A ⊆ B", "∀x: x ∈ A → x ∈ B"), ("A = B", "∀x: x ∈ A ↔ x ∈ B")]
    s, richtig = r.choice(paare)
    falsch = [b for a, b in paare if a != s]
    r.shuffle(falsch)
    return mc(f"Welche logische Aussage beschreibt  {s} ?", richtig, falsch, r,
              "∩ entspricht ∧, ∪ entspricht ∨, \\ entspricht ∧¬, ⊆ entspricht →.",
              daten={"menge": s}, opt={b: a for a, b in paare})


@gen("M4_produkt", 1)
def _(r):
    A, B = zmenge(r, k=r.randint(2, 4)), zmenge(r, k=r.randint(2, 3))
    s, w, e, faktoren = r.choice([("|A × B|", len(A) * len(B), "|A × B| = |A| · |B|.", "AB"),
                                  ("|A × A|", len(A) ** 2, "|A × A| = |A|².", "AA"),
                                  ("|A × B × B|", len(A) * len(B) ** 2, "Produkt der Mächtigkeiten.", "ABB")])
    return zahl(f"A = {menge(A)},  B = {menge(B)}.  Bestimme  {s} .", w, e,
              daten={"A": sorted(A), "B": sorted(B), "faktoren": faktoren})


@gen("M4_paar", 1)
def _(r):
    A = zmenge(r, 1, 5, 2)
    B = set(r.sample("abcd", 2))
    a, b = r.choice(sorted(A)), r.choice(sorted(B))
    nA = r.choice([x for x in range(1, 7) if x not in A])
    nB = r.choice([x for x in "abcde" if x not in B])
    richtig = f"({a}, {b})"
    falsch = [f"({b}, {a})", f"({nA}, {b})", f"({a}, {nB})"]
    Bs = "{" + ", ".join(sorted(B)) + "}"
    return mc(f"A = {menge(A)},  B = {Bs}.  Welches Paar liegt in  A × B ?", richtig, falsch, r,
              "In A × B steht an erster Stelle ein Element von A, an zweiter eines von B.",
              daten={"A": sorted(A), "B": sorted(B)}, opt={f"({x}, {y})": (x, y) for x, y in ((a, b), (b, a), (nA, b), (a, nB))})


@gen("M4_potenz_produkt", 3)
def _(r):
    art = r.choice(["produkt", "vereinigung_disjunkt", "vereinigung", "schnitt", "pp"])
    a, b = r.randint(1, 4), r.randint(1, 4)
    if art == "produkt":
        a, b = r.choice([(1, 2), (2, 1), (1, 3), (2, 2), (2, 3), (3, 2), (1, 4)])
        return zahl(f"Es gilt  |A| = {a}  und  |B| = {b}. Wie viele Elemente hat  P(A × B) ?", 2 ** (a * b),
                    f"|A × B| = {a} · {b} = {a * b}, also |P(A × B)| = 2^{a * b} = {2 ** (a * b)}.",
                  daten={"art": art, "a": a, "b": b})
    if art == "vereinigung_disjunkt":
        return zahl(f"A und B sind disjunkt,  |A| = {a},  |B| = {b}. Wie viele Elemente hat  P(A ∪ B) ?", 2 ** (a + b),
                    f"Disjunkt: |A ∪ B| = {a} + {b} = {a + b}, also |P(A ∪ B)| = 2^{a + b} = {2 ** (a + b)}.",
                  daten={"art": art, "a": a, "b": b})
    if art == "vereinigung":
        c = r.randint(1, min(a, b))
        return zahl(f"Es gilt  |A| = {a},  |B| = {b},  |A ∩ B| = {c}. Wie viele Elemente hat  P(A ∪ B) ?", 2 ** (a + b - c),
                    f"|A ∪ B| = {a} + {b} − {c} = {a + b - c}, also |P(A ∪ B)| = 2^{a + b - c} = {2 ** (a + b - c)}.",
                  daten={"art": art, "a": a, "b": b, "c": c})
    if art == "schnitt":
        c = r.randint(0, min(a, b))
        return zahl(f"Es gilt  |A| = {a},  |B| = {b},  |A ∩ B| = {c}. Wie viele Elemente hat  P(A ∩ B) ?", 2 ** c,
                    f"|P(A ∩ B)| = 2^|A ∩ B| = 2^{c} = {2 ** c}.  (|A| und |B| braucht man gar nicht!)",
                  daten={"art": art, "a": a, "b": b, "c": c})
    n = r.randint(0, 2)
    return zahl(f"Es gilt  |A| = {n}. Wie viele Elemente hat  P(P(A)) ?", 2 ** (2 ** n),
                f"|P(A)| = 2^{n} = {2 ** n}, also |P(P(A))| = 2^{2 ** n} = {2 ** (2 ** n)}.",
              daten={"art": art, "a": n})


def _begriff_aufgabe(welt, r):
    liste = [b for b in _begriffe.BEGRIFFE if b[0] == welt]
    _, name, besch = r.choice(liste)
    andere = [b for b in liste if b[1] != name and _begriffe.ablenker_ok(name, b[1])]
    falsche = r.sample(andere, min(3, len(andere)))
    if r.random() < 0.5:
        return mc(f"Wie heißt das?\n{besch}", name, [b[1] for b in falsche], r,
                  f"{name}: {besch}.")
    return mc(f"Was bedeutet „{name}“?", besch, [b[2] for b in falsche], r, f"{name}: {besch}.")


for _w, _gid in (("logik", "L0_sprech"), ("mengen", "M1_sprech"), ("relationen", "R1_sprech"),
                 ("beweise", "B1_sprech"), ("graphen", "G1_sprech"), ("algebra", "A1_sprech")):
    gen(_gid, 1)(lambda r, w=_w: _begriff_aufgabe(w, r))


def _venn_ausdruck(r, n, tiefe=2):
    """Zufälliger Mengenausdruck über A, B (, C) mit ∪, ∩, \\ und Komplement X̅ (= U \\ X, Überstrich wie im Skript).
    Liefert (Text, Menge der Regionen, atomar?, Baum); Region = Bitmaske (Bit i ↔ in Menge i), 0 = nur in U."""
    namen = "ABC"[:n]
    alle = set(range(2 ** n))
    if tiefe == 0 or r.random() < 0.25:
        i = r.randrange(n)
        return namen[i], {m for m in alle if m >> i & 1}, True, namen[i]
    op = r.choice(["∪", "∩", "∩", "\\", "\\", "U"])
    if op == "U":
        t, m, atom, b = _venn_ausdruck(r, n, tiefe - 1)
        return strich(t), alle - m, True, ("komp", b)    # Komplement: Überstrich wie im Skript
    t1, m1, a1, b1 = _venn_ausdruck(r, n, tiefe - 1)
    t2, m2, a2, b2 = _venn_ausdruck(r, n, tiefe - 1)
    k = lambda t, a: t if a else f"({t})"
    m = m1 | m2 if op == "∪" else m1 & m2 if op == "∩" else m1 - m2
    return f"{k(t1, a1)} {op} {k(t2, a2)}", m, False, (op, b1, b2)


def _venn_gut(r, n):
    while True:
        t, m, atom, b = _venn_ausdruck(r, n)
        if (not atom or "\u0305" in t) and 0 < len(m) < 2 ** n and len(t.replace("\u0305", "")) <= 22 and all(t.count(x) <= 1 for x in "ABC") and "\u0305\u0305" not in t:
            return t, m, b


@gen("M2_venn_lesen", 2)
def _(r):
    n = r.choice([2, 3, 3])
    t, m, b = _venn_gut(r, n)
    falsche, gesehen, baum = [], {frozenset(m)}, {t: b}
    while len(falsche) < 3:
        t2, m2, b2 = _venn_gut(r, n)
        if frozenset(m2) not in gesehen:
            gesehen.add(frozenset(m2))
            falsche.append(t2)
            baum[t2] = b2
    a = mc("Welche Menge ist im Venn-Diagramm markiert?  (U = Grundmenge)", t, falsche, r,
           f"Markiert ist {t}. Tipp: für jede Fläche prüfen, ob ihre Elemente im Ausdruck liegen.",
           daten={"n": n, "regionen": sorted(m)}, opt=baum)
    a["venn"] = (n, sorted(m))
    return a


@gen("M2_venn_klick", 2)
def _(r):
    n = r.choice([2, 3, 3])
    t, m, b = _venn_gut(r, n)
    return {"typ": "venn", "n": n, "loesung": sorted(m), "daten": {"n": n, "ausdruck": b},
            "frage": f"Markiere im Venn-Diagramm die Menge   {t}   (Flächen antippen, U = Grundmenge).",
            "erklaerung": f"{t}: für jede Fläche prüfen, ob ihre Elemente dazugehören."}


@gen("M5_potenzmenge", 1)
def _(r):
    n = r.randint(0, 6)
    M = list(range(1, n + 1))
    return zahl(f"Wie viele Elemente hat die Potenzmenge von  {menge(M)} ?", 2 ** n,
                f"|P(M)| = 2^|M| = 2^{n}.",
              daten={"M": M})


@gen("M5_binom", 2)
def _(r):
    n = r.randint(4, 9)
    k = r.randint(2, n - 2)
    return zahl(f"Wie viele {k}-elementige Teilmengen hat eine {n}-elementige Menge?", math.comb(n, k),
                f"(n über k) = ({n} über {k}) = {math.comb(n, k)}.",
              daten={"n": n, "k": k})


@gen("M5_sieb", 2)
def _(r):
    while True:
        ab = r.randint(1, 6)
        a, b = ab + r.randint(1, 8), ab + r.randint(1, 8)
        if a + b - ab <= 30:
            break
    return zahl(f"Es gilt  |A| = {a},  |B| = {b}  und  |A ∩ B| = {ab}. Bestimme  |A ∪ B| .", a + b - ab,
                "Siebformel: |A ∪ B| = |A| + |B| − |A ∩ B|.",
              daten={"a": a, "b": b, "c": ab})



ALLTAG_SIEB = [  # (Satz mit {a}, {b}, {c}, Frage) – anschauliche Siebformel-Aufgaben
    ("In der Mensa essen {a} Studis Pizza und {b} Schnitzel; {c} nehmen beides.", "Wie viele essen Pizza oder Schnitzel?"),
    ("Im Musikkurs spielen {a} Gitarre und {b} Klavier; {c} spielen beides.", "Wie viele spielen mindestens eins der beiden Instrumente?"),
    ("In einer WG-Chatgruppe haben {a} eine Katze und {b} einen Hund; {c} haben beides.", "Wie viele haben ein Haustier (Katze oder Hund)?"),
    ("Beim Sportfest laufen {a} mit und {b} schwimmen; {c} machen beides.", "Wie viele machen bei mindestens einer Disziplin mit?"),
    ("Im Café bestellen {a} Gäste Kaffee und {b} Kuchen; {c} bestellen beides.", "Wie viele bestellen Kaffee oder Kuchen?"),
    ("In der Bibliothek leihen {a} ein Buch und {b} eine DVD aus; {c} leihen beides.", "Wie viele leihen etwas aus?"),
    ("Von den Erstis haben {a} Mathe-LK und {b} Informatik-LK gehabt; {c} hatten beide.", "Wie viele hatten mindestens einen der beiden LKs?"),
    ("Im Streaming-Abo schauen {a} Serien und {b} Dokus; {c} schauen beides.", "Wie viele schauen Serien oder Dokus?"),
    ("Auf der Party tanzen {a} Leute und {b} singen Karaoke; {c} machen beides.", "Wie viele tanzen oder singen?"),
    ("Im Droiden-Labor haben {a} Roboter Räder und {b} Beine; {c} haben beides.", "Wie viele Roboter haben Räder oder Beine?"),
    ("Im Kino kaufen {a} Popcorn und {b} Nachos; {c} kaufen beides.", "Wie viele kaufen Popcorn oder Nachos?"),
    ("Im Semester geben {a} Studis Blatt 1 und {b} Blatt 2 ab; {c} geben beide ab.", "Wie viele geben mindestens ein Blatt ab?"),
]


@gen("M5_sieb_vorzeichen", 1)
def _(r):
    """Siebformel: |M₁ ∪ … ∪ Mₙ| = α₁ − α₂ + α₃ − α₄ …  –  Vorzeichen und Anzahl der Schnitte."""
    n = r.randint(3, 5)
    ind = "₁₂₃₄₅"
    art = r.choice(["vorzeichen", "vorzeichen", "anzahl", "formel"])
    if art == "vorzeichen":
        k = r.randint(2, n)
        idx = sorted(r.sample(range(n), k))
        term = "|" + " ∩ ".join(f"M{ind[i]}" for i in idx) + "|"
        plus = k % 2 == 1
        return mc(f"Siebformel für |M₁ ∪ … ∪ M{ind[n - 1]}|:  Mit welchem Vorzeichen kommt  {term}  vor?",
                  "+" if plus else "−", ["−" if plus else "+", "gar nicht", "+ und −"], r,
                  f"Schnitt von {k} Mengen gehört zu α{ind[k - 1]}; α₁ − α₂ + α₃ − …: ungerade Anzahl → +, gerade → −.",
                  daten={"art": art, "n": n, "indizes": idx}, opt={"+": [1], "−": [-1], "gar nicht": [0], "+ und −": [1, -1]})
    if art == "anzahl":
        k = r.randint(2, n - 1)
        return zahl(f"Siebformel für {n} Mengen M₁, …, M{ind[n - 1]}:\nAus wie vielen Schnitten von je {k} Mengen besteht α{ind[k - 1]}?",
                    math.comb(n, k), f"Je {k} von {n} Mengen auswählen: ({n} über {k}) = {math.comb(n, k)}.",
                  daten={"art": art, "n": n, "k": k})
    falsch = ["|A| + |B| + |C| + |A ∩ B| + |A ∩ C| + |B ∩ C| + |A ∩ B ∩ C|",
              "|A| + |B| + |C| − |A ∩ B| − |A ∩ C| − |B ∩ C| − |A ∩ B ∩ C|",
              "|A| + |B| + |C| − |A ∩ B ∩ C|"]
    return mc("Welche Formel ist die Siebformel für  |A ∪ B ∪ C| ?",
              "|A| + |B| + |C| − |A ∩ B| − |A ∩ C| − |B ∩ C| + |A ∩ B ∩ C|", falsch, r,
              "α₁ − α₂ + α₃: Einzelmengen addieren, Zweierschnitte abziehen, den Dreierschnitt wieder addieren.",
              daten={"art": art}, opt=dict(zip([f"|A| + |B| + |C| − |A ∩ B| − |A ∩ C| − |B ∩ C| + |A ∩ B ∩ C|"] + falsch, [(-1, 1), (1, 1), (-1, -1), (0, -1)])))


@gen("M5_sieb_alltag", 1)
def _(r):
    satz, frage = r.choice(ALLTAG_SIEB)
    c = r.randint(1, 5)
    a, b = c + r.randint(2, 9), c + r.randint(2, 9)
    return zahl(satz.format(a=a, b=b, c=c) + "\n" + frage, a + b - c,
                f"Siebformel |A ∪ B| = |A| + |B| − |A ∩ B| = {a} + {b} − {c} = {a + b - c} "
                "(wer beides macht, würde sonst doppelt gezählt).",
              daten={"a": a, "b": b, "c": c})

@gen("M5_sieb_zahlen", 3)
def _(r):
    n = r.choice([12, 15, 20, 24, 30])                   # kleine Zahlen: im Kopf abzählbar
    p, q = r.sample([2, 3, 5], 2)
    c = sum(1 for x in range(1, n + 1) if x % p == 0 or x % q == 0)
    return zahl(f"Betrachte die Zahlen von 1 bis {n}. Wie viele davon sind durch {p} oder durch {q} teilbar?", c,
                f"Siebformel: ⌊{n}/{p}⌋ + ⌊{n}/{q}⌋ − ⌊{n}/{p * q}⌋ = {n // p} + {n // q} − {n // (p * q)} = {c}.",
              daten={"n": n, "p": p, "q": q})


# ---------------------------------------------------------------- Relationen
def rel_text(R):
    return "{" + ", ".join(f"({a},{b})" for a, b in sorted(R)) + "}"


EIGENSCHAFTEN = {
    "reflexiv": lambda R, M: all((x, x) in R for x in M),
    "symmetrisch": lambda R, M: all((b, a) in R for a, b in R),
    "transitiv": lambda R, M: all((a, d) in R for a, b in R for c, d in R if b == c),
}


@gen("R1_eigenschaft", 2)
def _(r):
    M = [1, 2, 3]
    alle = [(a, b) for a in M for b in M]
    R = set(r.sample(alle, r.randint(2, 6)))
    if r.random() < 0.4:
        R |= {(x, x) for x in M}
    e = r.choice(list(EIGENSCHAFTEN))
    w = EIGENSCHAFTEN[e](R, M)
    hilfe = {"reflexiv": "Alle (x, x) mit x ∈ M müssen enthalten sein.",
             "symmetrisch": "Zu jedem (a, b) muss auch (b, a) enthalten sein.",
             "transitiv": "Aus (a, b) und (b, c) muss (a, c) folgen."}[e]
    a = wf(f"M = {{1, 2, 3}},  R = {rel_text(R)}.\nIst R {e}?", w, hilfe,
           daten={"M": M, "R": sorted(R), "eigenschaft": e})
    if not w:
        if e == "reflexiv":
            x = next(x for x in M if (x, x) not in R)
            a["gegenbeispiel"] = f"({x},{x}) fehlt in R, obwohl {x} ∈ M."
        elif e == "symmetrisch":
            x, y = next((x, y) for x, y in sorted(R) if (y, x) not in R)
            a["gegenbeispiel"] = f"({x},{y}) ∈ R, aber ({y},{x}) ∉ R."
        else:
            x, y, z = next((x, y, z) for x, y in sorted(R) for y2, z in sorted(R) if y == y2 and (x, z) not in R)
            a["gegenbeispiel"] = f"({x},{y}) ∈ R und ({y},{z}) ∈ R, aber ({x},{z}) ∉ R."
    return a


@gen("R1_klassen", 2)
def _(r):
    n = r.randint(6, 15)
    k = r.randint(2, 5)
    return zahl(f"Auf {{1, …, {n}}} sei  x ~ y genau dann, wenn x ≡ y (mod {k}).\nWie viele Äquivalenzklassen gibt es?", min(k, n),
                f"Eine Klasse pro möglichem Rest 0, …, {k - 1}.",
              daten={"n": n, "k": k})


@gen("R1_anzahl", 2)
def _(r):
    n = r.randint(4, 8)
    art, f, ps = r.choice([("x < y", lambda x, y: x < y, ("<", "x", "y")), ("x teilt y", lambda x, y: y % x == 0, ("teilt", "x", "y")),
                           ("x ≤ y", lambda x, y: x <= y, ("≤", "x", "y")),
                           ("x + y ist gerade", lambda x, y: (x + y) % 2 == 0, ("teilbar", ("+", "x", "y"), 2))])
    c = sum(1 for x in range(1, n + 1) for y in range(1, n + 1) if f(x, y))
    return zahl(f"Wie viele Paare enthält  R = {{(x, y) ∈ {{1, …, {n}}}² | {art}}} ?", c, "Alle Paare durchgehen und zählen.",
              daten={"n": n, "praedikat": ps})


@gen("R2_eigenschaft", 1)
def _(r):
    m, n = r.choice([(3, 3), (3, 4), (4, 3), (4, 4)])
    f = {x: r.randint(1, n) for x in range(1, m + 1)}
    if r.random() < 0.4 and m == n:
        bild = list(range(1, n + 1))
        r.shuffle(bild)
        f = dict(zip(range(1, m + 1), bild))
    e = r.choice(["injektiv", "surjektiv", "bijektiv"])
    inj = len(set(f.values())) == m
    sur = set(f.values()) == set(range(1, n + 1))
    w = {"injektiv": inj, "surjektiv": sur, "bijektiv": inj and sur}[e]
    tab = "|  x   | " + " | ".join(str(x) for x in f) + "\n|  f(x)| " + " | ".join(str(f[x]) for x in f)
    return wf(f"f: {{1, …, {m}}} → {{1, …, {n}}} mit\n{tab}\nIst f {e}?", w,
              {"injektiv": "Injektiv: keine zwei x mit gleichem f(x).",
               "surjektiv": "Surjektiv: jedes Element der Zielmenge wird getroffen.",
               "bijektiv": "Bijektiv: injektiv und surjektiv."}[e],
              daten={"m": m, "n": n, "f": [f[x] for x in sorted(f)], "eigenschaft": e})


FUNKTIONSBEISPIELE = [  # (Funktion, injektiv, surjektiv)
    ("f: ℕ → ℕ,  f(x) = x + 1", True, False), ("f: ℤ → ℤ,  f(x) = x + 1", True, True),
    ("f: ℕ → ℕ,  f(x) = 2x", True, False), ("f: ℤ → ℤ,  f(x) = 2x", True, False),
    ("f: ℤ → ℤ,  f(x) = x²", False, False), ("f: ℕ → ℕ,  f(x) = x²", True, False),
    ("f: ℤ → ℤ,  f(x) = −x", True, True), ("f: ℝ → ℝ,  f(x) = 2x", True, True),
    ("f: ℤ → ℕ₀,  f(x) = |x|", False, True), ("f: ℝ → ℝ,  f(x) = x²", False, False),
]


@gen("R2_beispiel", 1)
def _(r):
    f, inj, sur = r.choice(FUNKTIONSBEISPIELE)
    e = r.choice(["injektiv", "surjektiv", "bijektiv"])
    w = {"injektiv": inj, "surjektiv": sur, "bijektiv": inj and sur}[e]
    return wf(f"Ist  {f}  {e}?", w,
              f"{f}: {'injektiv' if inj else 'nicht injektiv'}, {'surjektiv' if sur else 'nicht surjektiv'}"
              f"{' – also bijektiv' if inj and sur else ''}.",
              daten={"funktion": f, "eigenschaft": e})

ABZAEHLBAR = [  # nur Beispiele aus dem Skript (Abschnitt Abzählbarkeit)
    ("ℕ", True), ("ℤ", True), ("ℚ", True), ("die Menge aller Vielfachen von 3", True), ("{1, 2, …, 100}", True),
    ("ℝ", False), ("das Intervall [0, 1) ⊆ ℝ", False), ("P(ℕ)", False), ("P(ℤ)", False), ("P(ℚ)", False)]


@gen("R3_abzaehlbar", 2)
def _(r):
    s, w = r.choice(ABZAEHLBAR)
    return wf(f"Ist {s} abzählbar?", w,
              "Abzählbar: endlich oder gleichmächtig zu ℕ (für ℚ: Cantorsches Abzählschema)." if w else
              "Überabzählbar (im Skript per Diagonalisierung bewiesen).",
              daten={"menge": s})


# ---------------------------------------------------------------- Komposition von Relationen (Klausur!)
def _komp_paar(r):
    """T ⊆ {A, B, C} × {1, …, 4},  V ⊆ {1, …, 4} × {W, X, Y, Z}  wie in den Klausuren."""
    while True:
        T = set(r.sample([(x, y) for x in "ABC" for y in range(1, 5)], r.randint(3, 4)))
        V = set(r.sample([(y, z) for y in range(0, 6) for z in "WXYZ"], r.randint(4, 5)))
        K = {(x, z) for x, y in T for y2, z in V if y == y2}
        if 2 <= len(K) <= 5:
            return T, V, K


def _rel(R):
    return "{" + ", ".join(f"({a}, {b})" for a, b in sorted(R, key=str)) + "}"


KOMP_DEF = "T ∘ V = {(x, z) | ∃y: (x, y) ∈ T ∧ (y, z) ∈ V}"


@gen("R4_komp_menge", 2)
def _(r):
    T, V, K = _komp_paar(r)
    falsch = []
    alle = [(x, z) for x in "ABC" for z in "WXYZ"]
    rest = [k for k in alle if k not in K]
    falsch.append(frozenset(K - {r.choice(sorted(K))}))                  # ein Paar vergessen
    falsch.append(frozenset(K | {r.choice(rest)}))                        # ein Paar zu viel
    falsch.append(frozenset((x, z) for x, y in T for y2, z in V if abs(y - y2) == 1) or frozenset(rest[:2]))
    falsch.append(frozenset(K - {r.choice(sorted(K))} | {r.choice(rest)}))
    a = mc(f"T = {_rel(T)}\nV = {_rel(V)}\nWelche Menge ist  T ∘ V ?", _rel(K), [_rel(F) for F in falsch], r,
           f"{KOMP_DEF}: Pfeile x → y aus T und y → z aus V verschmelzen zu x → z.",
           pruef=lambda o: o == _rel(K),
           daten={"T": sorted(T), "V": sorted(V)}, opt={_rel(F): sorted(F) for F in falsch + [K]})
    return a


@gen("R4_komp_element", 2)
def _(r):
    T, V, K = _komp_paar(r)
    x, z = r.choice(sorted(K)) if r.random() < 0.5 else (r.choice("ABC"), r.choice("WXYZ"))
    w = (x, z) in K
    if w:
        y = next(y for xx, y in sorted(T) if xx == x and (y, z) in V)
        e = f"Ja: ({x}, {y}) ∈ T und ({y}, {z}) ∈ V."
    else:
        e = f"Nein: Es gibt kein y mit ({x}, y) ∈ T und (y, {z}) ∈ V."
    a = wf(f"T = {_rel(T)}\nV = {_rel(V)}\nGilt  ({x}, {z}) ∈ T ∘ V ?", w, e,
           daten={"T": sorted(T), "V": sorted(V), "paar": (x, z)})
    return a


@gen("R4_komp_anzahl", 2)
def _(r):
    T, V, K = _komp_paar(r)
    return zahl(f"T = {_rel(T)}\nV = {_rel(V)}\nWie viele Elemente hat  T ∘ V ?", len(K),
                f"T ∘ V = {_rel(K)}.  {KOMP_DEF}.",
              daten={"T": sorted(T), "V": sorted(V)})


# ---------------------------------------------------------------- Relationen auf Paaren (Klausur!)
PAAR_RELATIONEN = [   # (Text, Funktion, ist Äquivalenzrelation)
    ("a · b = c · d", lambda a, b, c, d: a * b == c * d),
    ("a + b = c + d", lambda a, b, c, d: a + b == c + d),
    ("a + 2b = c + 2d", lambda a, b, c, d: a + 2 * b == c + 2 * d),
    ("{a, b} = {c, d}", lambda a, b, c, d: {a, b} == {c, d}),
    ("max(a, b) = max(c, d)", lambda a, b, c, d: max(a, b) == max(c, d)),
    ("a − b = c − d", lambda a, b, c, d: a - b == c - d),
    ("a + b ≤ c + d", lambda a, b, c, d: a + b <= c + d),
    ("a ≤ c und b ≤ d", lambda a, b, c, d: a <= c and b <= d),
    ("|a − c| ≤ 1", lambda a, b, c, d: abs(a - c) <= 1),
    ("a · b ≠ c · d", lambda a, b, c, d: a * b != c * d),
    ("a = d", lambda a, b, c, d: a == d),
    ("a < c", lambda a, b, c, d: a < c),
]
_P = [(a, b) for a in range(1, 8) for b in range(1, 8)]


def _paar_eig(f):
    """Gegenbeispiele (None = Eigenschaft gilt) für reflexiv/symmetrisch/transitiv, Suche auf {1, …, 7}²."""
    ref = next((p for p in _P if not f(*p, *p)), None)
    sym = next(((p, q) for p in _P for q in _P if f(*p, *q) and not f(*q, *p)), None)
    tra = next(((p, q, u) for p in _P[:30] for q in _P for u in _P if f(*p, *q) and f(*q, *u) and not f(*p, *u)), None)
    return {"reflexiv": ref, "symmetrisch": sym, "transitiv": tra}


_PAAR_CACHE = {}


@gen("R5_paar_eigenschaft", 2)
def _(r):
    txt, f = r.choice(PAAR_RELATIONEN)
    eig = _PAAR_CACHE.setdefault(txt, _paar_eig(f))
    e = r.choice(list(eig))
    gb = eig[e]
    a = wf(f"Sei ∼ ⊆ (ℕ × ℕ) × (ℕ × ℕ) mit\n(a, b) ∼ (c, d)  genau dann, wenn  {txt}.\nIst ∼ {e}?", gb is None,
           {"reflexiv": "Reflexiv: (a, b) ∼ (a, b) für jedes Paar.",
            "symmetrisch": "Symmetrisch: aus (a, b) ∼ (c, d) folgt (c, d) ∼ (a, b).",
            "transitiv": "Transitiv: aus (a, b) ∼ (c, d) und (c, d) ∼ (e, f) folgt (a, b) ∼ (e, f)."}[e]
           + (" Gleichheit von Zahlen (bzw. Mengen) hat diese Eigenschaft." if gb is None and "=" in txt and "≠" not in txt else ""),
           daten={"relation": txt, "eigenschaft": e})
    if gb is not None:
        if e == "reflexiv":
            a["gegenbeispiel"] = f"{gb} ∼ {gb} gilt nicht."
        elif e == "symmetrisch":
            a["gegenbeispiel"] = f"{gb[0]} ∼ {gb[1]}, aber nicht {gb[1]} ∼ {gb[0]}."
        else:
            a["gegenbeispiel"] = f"{gb[0]} ∼ {gb[1]} und {gb[1]} ∼ {gb[2]}, aber nicht {gb[0]} ∼ {gb[2]}."
    return a


@gen("R5_paar_partner", 2)
def _(r):
    txt, f = r.choice([x for x in PAAR_RELATIONEN if all(v is None for v in _PAAR_CACHE.setdefault(x[0], _paar_eig(x[1])).values())])
    while True:
        p = (r.randint(2, 6), r.randint(2, 6))
        ok = [q for q in _P if q != p and f(*p, *q)]
        no = [q for q in _P if not f(*p, *q) and abs(q[0] - p[0]) + abs(q[1] - p[1]) <= 4]
        if ok and len(no) >= 3:
            break
    q = r.choice(ok)
    a = mc(f"Sei (a, b) ∼ (c, d)  genau dann, wenn  {txt}   (a, b, c, d ∈ ℕ).\nWelches Paar steht in Relation zu {p}?",
           str(q), [str(x) for x in r.sample(no, 3)], r,
           f"Einsetzen: für {q} ist die Bedingung {txt} erfüllt.", pruef=lambda o: f(*p, *eval(o)),
           daten={"relation": txt, "paar": p}, opt={str(x): x for x in _P})
    return a


TIERE_FUTTER = [("Hund", "Fleisch"), ("Katze", "Milch"), ("Maus", "Getreide"), ("Kuh", "Gras"), ("Hase", "Möhre"),
                ("Katze", "Fisch"), ("Hund", "Knochen"), ("Maus", "Käse")]


@gen("R4_umkehr", 1)
def _(r):
    if r.random() < 0.5:
        R = set(r.sample(TIERE_FUTTER, 3))
    else:
        R = set(r.sample([(a, b) for a in range(1, 5) for b in range(1, 5) if a != b], 4))
    U = {(b, a) for a, b in R}
    k = r.choice(sorted(R, key=str))
    falsch = [frozenset(R), frozenset(R - {k} | {(k[1], k[0])}), frozenset(U - {(k[1], k[0])})]
    if all(isinstance(a, int) for a, _ in R):
        falsch.append(frozenset((a, b) for a, b in R if a < b) | frozenset((b, a) for a, b in R if a > b))
    return mc(f"R = {_rel(R)}\nWelche Menge ist die Umkehrrelation  R⁻¹ ?", _rel(U),
              [_rel(F) for F in falsch if F != frozenset(U)], r,
              "R⁻¹ = {(y, x) | (x, y) ∈ R}: jedes Paar umdrehen – keins weglassen, keins dazu.",
              pruef=lambda o: o == _rel(U),
              daten={"R": sorted(R)}, opt={_rel(F): sorted(F) for F in falsch + [U]})


@gen("R4_umkehr_element", 1)
def _(r):
    R = set(r.sample([(a, b) for a in range(1, 6) for b in range(1, 6) if a != b], 4))
    a_, b_ = r.choice(sorted(R))
    x, y = ((b_, a_) if r.random() < 0.5 else (a_, b_))
    w = (y, x) in R
    return wf(f"R = {_rel(R)}\nGilt  ({x}, {y}) ∈ R⁻¹ ?", w,
              f"({x}, {y}) ∈ R⁻¹  genau dann, wenn  ({y}, {x}) ∈ R" + (" – und das stimmt." if w else " – und das ist nicht der Fall."),
              daten={"R": sorted(R), "paar": (x, y)})


@gen("R4_komp_selbst", 2)
def _(r):
    while True:
        R = set(r.sample([(a, b) for a in range(1, 5) for b in range(1, 5)], r.randint(3, 4)))
        K = {(x, z) for x, y in R for y2, z in R if y == y2}
        if 1 <= len(K) <= 5:
            break
    rest = [(a, b) for a in range(1, 5) for b in range(1, 5) if (a, b) not in K]
    falsch = [frozenset(R), frozenset(K | {r.choice(rest)}), frozenset(K - {r.choice(sorted(K))}) or frozenset(rest[:1]),
              frozenset({(z, x) for x, z in K})]
    return mc(f"Auf M = {{1, 2, 3, 4}} sei  R = {_rel(R)}.\nWelche Menge ist  R ∘ R ?", _rel(K),
              [_rel(F) for F in falsch if F != frozenset(K)], r,
              "R ∘ R: zwei R-Pfeile x → y → z hintereinander ergeben (x, z).  Tipp: R ∘ R ⊆ R gilt genau dann, wenn R transitiv ist.",
              pruef=lambda o: o == _rel(K),
              daten={"M": [1, 2, 3, 4], "R": sorted(R)}, opt={_rel(F): sorted(F) for F in falsch + [K]})


@gen("R4_komp_zeuge", 2)
def _(r):
    while True:
        T, V, K = _komp_paar(r)
        x, z = r.choice(sorted(K))
        ys = [y for xx, y in T if xx == x and (y, z) in V]
        if len(ys) == 1:
            break
    y = ys[0]
    return mc(f"T = {_rel(T)}\nV = {_rel(V)}\nÜber welches y entsteht  ({x}, {z}) ∈ T ∘ V ?", f"y = {y}",
              [f"y = {k}" for k in range(0, 6) if k != y][:0] + [f"y = {k}" for k in r.sample([k for k in range(1, 6) if k != y], 3)], r,
              f"({x}, {y}) ∈ T und ({y}, {z}) ∈ V.",
              daten={"T": sorted(T), "V": sorted(V), "paar": (x, z)}, opt={f"y = {k}": k for k in range(0, 6)})


# ---------------------------------------------------------------- Äquivalenzklassen, modulo
@gen("R6_mod", 1)
def _(r):
    n = r.randint(2, 9)
    a = r.choice([r.randint(10, 60), -r.randint(1, 20)])
    w = a % n
    return mc(f"Berechne  {a} mod {n}.", str(w), [str(x) for x in r.sample([x for x in range(n + 2) if x != w] + [-((-a) % n)] * (a < 0), 3)], r,
              f"Kleinster nicht-negativer Rest: {a} = {(a - w) // n} · {n} + {w}.",
              daten={"a": a, "n": n}, opt={str(x): x for x in range(-n, n + 2)})


def tief(n):
    """Zahl als Index (wie im Skript: ≡₃)."""
    return str(n).translate(str.maketrans("0123456789-", "₀₁₂₃₄₅₆₇₈₉₋"))


@gen("R6_gleiche_klasse", 1)
def _(r):
    n = r.randint(3, 7)
    x = r.randint(-15, 40)
    y = x + n * r.randint(-4, 4) if r.random() < 0.5 else x + r.randint(1, n - 1) + n * r.randint(0, 3)
    w = (x - y) % n == 0
    return wf(f"Gilt  [{x}]≡{tief(n)} = [{y}]≡{tief(n)} ?   (Klassen bzgl. x ≡ y mod {n})", w,
              f"Gleiche Klasse genau dann, wenn {x} ≡ {y} mod {n}, d. h. {x} mod {n} = {y} mod {n}: "
              f"{x % n} {'=' if w else '≠'} {y % n}.",
              daten={"n": n, "x": x, "y": y})


@gen("R6_klasse", 2)
def _(r):
    n = r.randint(3, 6)
    x = r.randint(0, n - 1)
    z = lambda k: "{…, " + ", ".join(str(k + n * i) for i in range(-1, 3)) + ", …}"
    falsch = [z((x + 1) % n), z((x + n - 1) % n), "{" + ", ".join(str(x * i) for i in range(1, 5)) + ", …}" if x > 1 else z((x + 2) % n)]
    return mc(f"Welche Menge ist die Äquivalenzklasse  [{x + n}]≡{tief(n)}  (in ℤ, Kongruenz modulo {n})?", z(x), falsch, r,
              f"[{x + n}]≡{tief(n)} = alle y mit y ≡ {x + n} mod {n}, also Rest {x}: Abstand {n}.",
              daten={"n": n, "x": x + n}, opt=dict([(falsch[2], ("vielfache", x))] + [(z(k), ("rest", k)) for k in range(n)]))


@gen("R6_klassen_anzahl", 2)
def _(r):
    M = list(range(1, 7))
    while True:
        blocks, rest = [], M[:]
        r.shuffle(rest)
        while rest:
            k = r.randint(1, min(3, len(rest)))
            blocks.append(sorted(rest[:k])); rest = rest[k:]
        if 2 <= len(blocks) <= 4:
            break
    R = {(a, b) for bl in blocks for a in bl for b in bl if a < b}
    return zahl(f"Die Äquivalenzrelation ∼ auf M = {{1, …, 6}} besteht aus allen (x, x), den Paaren\n"
                f"{_rel(R) if R else '∅'} und deren Umkehrungen.  Wie viele Äquivalenzklassen hat ∼?", len(blocks),
                "Klassen: " + ", ".join("{" + ", ".join(map(str, b)) + "}" for b in sorted(blocks)) +
                ".  Elemente ohne Partner bilden eine eigene Klasse.",
              daten={"M": M, "R": sorted(R)})


# ---------------------------------------------------------------- Beweis-Lückentexte (Klausur: „Vervollständigen Sie …“)
BEWEIS_LUECKEN = [  # (Aussage, Beweis mit ___, richtig, falsche, Erklärung)
    ("Seien A, B, C Mengen. Wenn A ⊆ B, dann A ∩ C ⊆ B ∩ C.",
     "Durch Kontraposition. Wir nehmen an: ___ und zeigen, dass dann A ⊈ B gilt.",
     "A ∩ C ⊈ B ∩ C", ["A ⊈ B", "A ∩ C ⊆ B ∩ C", "A ⊆ B"],
     "Kontraposition von A → B ist ¬B → ¬A: also ¬(A ∩ C ⊆ B ∩ C) annehmen."),
    ("Seien A, B, C Mengen. Wenn A ⊆ B, dann A ∩ C ⊆ B ∩ C.",
     "Durch Kontraposition. Sei A ∩ C ⊈ B ∩ C. Dann gibt es ein x mit x ∈ A ∩ C und x ∉ B ∩ C. "
     "Wegen x ∈ C folgt ___ . Mit x ∈ A ist also A ⊈ B.",
     "x ∉ B", ["x ∈ B", "x ∉ A", "x ∉ C"],
     "x ∉ B ∩ C heißt x ∉ B oder x ∉ C; da x ∈ C, muss x ∉ B sein."),
    ("Wenn a und b ungerade natürliche Zahlen sind, dann ist a · b ungerade.",
     "Durch Widerspruch. Annahme: ___ .",
     "a und b sind ungerade, und a · b ist gerade", ["a und b sind gerade", "a · b ist ungerade",
                                                      "a oder b ist gerade, und a · b ist ungerade"],
     "Widerspruch zu A → B: A ∧ ¬B annehmen."),
    ("Wenn a und b ungerade natürliche Zahlen sind, dann ist a · b ungerade.",
     "Durch Widerspruch. Annahme: a, b ungerade, a · b gerade. Dann a = 2k + 1, b = 2m + 1 und "
     "a · b = 4km + 2k + 2m + 1 = 2(2km + k + m) + 1, also ist a · b ___ – Widerspruch.",
     "ungerade", ["gerade", "durch 4 teilbar", "eine Primzahl"],
     "2(…) + 1 ist ungerade – das widerspricht der Annahme „a · b gerade“."),
    ("Für a, b ∈ ℝ: Wenn a rational und a · b irrational ist, dann ist b irrational.",
     "Durch Widerspruch. Annahme: a rational, a · b irrational und ___ .",
     "b rational", ["b irrational", "a irrational", "a · b rational"],
     "A ∧ ¬B annehmen: ¬(b irrational) heißt b rational."),
    ("Für a, b ∈ ℝ: Wenn a rational und a · b irrational ist, dann ist b irrational.",
     "Durch Widerspruch. Annahme: a = p/q und b = r/s rational, a · b irrational. "
     "Dann ist a · b = (p · r)/(q · s) ___ – Widerspruch.",
     "rational", ["irrational", "ganzzahlig", "gleich 0"],
     "Ein Bruch ganzer Zahlen ist rational – widerspricht „a · b irrational“."),
    ("Für jede natürliche Zahl n gilt: Wenn n² gerade ist, dann ist n gerade.",
     "Durch Kontraposition. Wir zeigen: ___ .",
     "Wenn n ungerade ist, dann ist n² ungerade", ["Wenn n gerade ist, dann ist n² gerade",
                                                  "Wenn n² ungerade ist, dann ist n ungerade",
                                                  "n² ist gerade und n ist ungerade"],
     "Kontraposition von A → B ist ¬B → ¬A."),
    ("Für jede natürliche Zahl n gilt: Wenn n² gerade ist, dann ist n gerade.",
     "Durch Kontraposition. Sei n ungerade, also n = 2k + 1. Dann ist n² = 4k² + 4k + 1 = ___ , also ungerade.",
     "2(2k² + 2k) + 1", ["2(2k² + 2k)", "2(4k² + 4k + 1)", "4(k² + k)"],
     "Form 2·(ganze Zahl) + 1 heißt ungerade."),
    ("Es gibt keine größte natürliche Zahl.",
     "Durch Widerspruch. Annahme: ___ . Dann ist n + 1 ∈ ℕ und n + 1 > n – Widerspruch.",
     "Es gibt eine größte natürliche Zahl n", ["Jede natürliche Zahl ist klein", "n + 1 ist keine natürliche Zahl",
                                               "Es gibt keine kleinste natürliche Zahl"],
     "Widerspruchsbeweis: das Gegenteil der Aussage annehmen."),
    ("Für alle Mengen M, N: Wenn M ⊆ N, dann P(M) ⊆ P(N).",
     "Direkt. Sei A ∈ P(M), also A ⊆ M. Wegen M ⊆ N gilt ___ , also A ∈ P(N).",
     "A ⊆ N", ["A ∈ N", "N ⊆ A", "M ∈ N"],
     "⊆ ist transitiv: A ⊆ M und M ⊆ N ergibt A ⊆ N."),
]


@gen("B2_luecke", 2)
def _(r):
    aussage, beweis, richtig, falsche, e = r.choice(BEWEIS_LUECKEN)
    return mc(f"Aussage: {aussage}\nBeweis: {beweis}\nWas gehört in die Lücke ___ ?", richtig, falsche, r, e)


PERSONEN = ["Anna", "Bert", "Carl", "Dora"]
TIERE = ["Emu", "Fisch", "Gnu", "Hund", "Igel"]


@gen("R2_zuordnung", 1)
def _(r):
    A = PERSONEN
    B = r.choice([PERSONEN, TIERE, TIERE[:4]])
    art = r.random()
    if art < 0.3 and len(B) >= len(A):
        bild = r.sample(B, len(A))                      # injektiv
    elif art < 0.5:
        bild = [r.choice(B)] * len(A)                   # konstant
    else:
        bild = [r.choice(B) for _ in A]
    f = dict(zip(A, bild))
    inj = len(set(bild)) == len(A)
    sur = set(bild) == set(B)
    e = r.choice(["injektiv", "surjektiv", "bijektiv"])
    w = {"injektiv": inj, "surjektiv": sur, "bijektiv": inj and sur}[e]
    ziel = "Person" if B is PERSONEN else ("Tier" if len(B) == 5 else "{" + ", ".join(B) + "}")
    tab = ",  ".join(f"h({x}) = {y}" for x, y in f.items())
    a = wf(f"Person = {{Anna, Bert, Carl, Dora}}" + ("" if B is PERSONEN else f",  Tier = {{{', '.join(B)}}}") +
           f".\nh : Person → {'Person' if B is PERSONEN else 'Tier'} mit  {tab}.\nIst h {e}?", w,
           f"h ist {'injektiv' if inj else 'nicht injektiv'} und {'surjektiv' if sur else 'nicht surjektiv'}"
           + (" – also bijektiv." if inj and sur else "."),
           daten={"A": A, "B": B, "f": bild, "eigenschaft": e})
    if not w:
        if e != "surjektiv" and not inj:
            x1, x2 = next((x, y) for x in A for y in A if x < y and f[x] == f[y])
            a["gegenbeispiel"] = f"h({x1}) = h({x2}) = {f[x1]}, aber {x1} ≠ {x2}."
        else:
            y = next(y for y in B if y not in bild)
            a["gegenbeispiel"] = f"{y} wird von keiner Person getroffen."
    return a


@gen("M1_schreibweise", 1)
def _(r):
    k = r.randint(2, 9)
    art = r.choice(["vielfache", "quadrate", "ungerade"])
    if art == "vielfache":
        menge = f"{{{k}, {2 * k}, {3 * k}, {4 * k}, …}}"
        richtig = f"{{x ∈ ℕ | ∃y ∈ ℕ: x = {k} · y}}"
        falsch = [f"{{x ∈ ℕ | ∃y ∈ ℕ: y = {k} · x}}", f"{{x ∈ ℕ | x < {k}}}", f"{{{k} · x | x ∈ ℕ, x < {k}}}"]
    elif art == "quadrate":
        menge = "{1, 4, 9, 16, 25, …}"
        richtig = "{x² | x ∈ ℕ}"
        falsch = ["{2x | x ∈ ℕ}", "{x ∈ ℕ | x² ∈ ℕ}", "{x + x | x ∈ ℕ}"]
    else:
        menge = "{1, 3, 5, 7, …}"
        richtig = "{2x − 1 | x ∈ ℕ}"
        falsch = ["{2x | x ∈ ℕ}", "{x ∈ ℕ | x ist gerade}", "{2x + 1 | x ∈ ℕ, x > 1}"]
    return mc(f"Welche Mengenbeschreibung beschreibt  {menge}   (ℕ = {{1, 2, 3, …}})?", richtig, falsch, r,
              "Einsetzen: die ersten Elemente nachrechnen – und prüfen, dass nichts anderes herauskommt.",
              daten={"art": art, "k": k}, opt={o: (art, i) for i, o in enumerate([richtig] + falsch)})


@gen("L2_vereinfachen", 2)
def _(r):
    A, B = ("var", "A"), ("var", "B")
    faelle = [   # (Formel, einfachste äquivalente Form, falsche Vereinfachungen)
        (("not", ("and", A, ("imp", A, A))), ("not", A), [A, ("not", B), ("and", A, ("not", A))]),
        (("or", A, ("and", A, B)), A, [B, ("and", A, B), ("or", A, B)]),
        (("and", A, ("or", A, B)), A, [B, ("or", A, B), ("and", A, B)]),
        (("not", ("not", ("or", A, B))), ("or", A, B), [("and", A, B), ("not", ("or", A, B)), ("or", ("not", A), B)]),
        (("not", ("or", ("not", A), ("not", B))), ("and", A, B), [("or", A, B), ("not", ("and", A, B)), ("and", ("not", A), B)]),
        (("imp", A, ("not", A)), ("not", A), [A, ("imp", ("not", A), A), ("not", B)]),
        (("and", ("or", A, B), ("or", A, ("not", B))), A, [B, ("or", A, B), ("and", A, B)]),
        (("or", ("and", A, B), ("and", A, ("not", B))), A, [B, ("and", A, B), ("not", A)]),
        (("not", ("imp", A, B)), ("and", A, ("not", B)), [("imp", ("not", A), ("not", B)), ("and", ("not", A), B), ("or", ("not", A), B)]),
    ]
    f, g, fs = r.choice(faelle)
    assert aequivalent(f, g) and not any(aequivalent(f, h) for h in fs)
    return mc(f"Vereinfache  {text(f)}  so weit wie möglich.", text(g), [text(h) for h in fs], r,
              "Mit Gesetzen umformen (Absorption, De Morgan, doppelte Negation, A → B ≡ ¬A ∨ B, Distributivität).",
              daten={"formel": f}, opt={text(h): h for h in [g] + fs})


@gen("R3_hilbert", 1)
def _(r):
    n = r.randint(1, 9)
    k = r.randint(1, 30)
    return zahl(f"Hilberts Hotel ist voll. {n} neue Gäste kommen. Jeder Gast in Zimmer k zieht nach k + {n}.\n"
                f"In welches Zimmer zieht der Gast aus Zimmer {k}?", k + n, "Verschiebung k ↦ k + n macht die Zimmer 1 … n frei.",
              daten={"n": n, "k": k})


# ---------------------------------------------------------------- Beweise
@gen("B1_kontraposition", 1)
def _(r):
    a, b = r.sample(["A", "B", "P", "Q"], 2)
    art = r.choice(["Kontraposition", "Negation"])
    loes = {"Kontraposition": f"¬{b} → ¬{a}", "Negation": f"{a} ∧ ¬{b}"}
    falsch = [f"¬{a} → ¬{b}", f"{b} → {a}", f"¬{b} → ¬{a}", f"{a} ∧ ¬{b}", f"¬{a} ∨ {b}"]
    return mc(f"Was ist die {art} von  {a} → {b} ?", loes[art], [x for x in falsch if x != loes[art]], r,
              "Kontraposition: ¬B → ¬A (äquivalent zu A → B, anders als B → A). Negation: A ∧ ¬B.",
              daten={"art": art, "a": a, "b": b}, opt={x: k for k, x in zip(("Inversion", "Umkehrung", "Kontraposition", "Negation", "Implikation"), falsch)})


GEGENBEISPIEL_FAELLE = [("n² + n + 41 ist eine Primzahl", lambda n: istprim(n * n + n + 41), 0),   # mit Lean geprüft
                        ("2ⁿ + 1 ist eine Primzahl", lambda n: istprim(2 ** n + 1), 0),
                        ("n² − n + 11 ist eine Primzahl", lambda n: istprim(n * n - n + 11), 0),
                        ("2ⁿ > n²", lambda n: 2 ** n > n * n, 1),
                        ("n! < 3ⁿ", lambda n: math.factorial(n) < 3 ** n, 1),
                        ("n² + 1 ist ungerade", lambda n: (n * n + 1) % 2 == 1, 0)]


@gen("B1_gegenbeispiel", 2)
def _(r):
    s, P, start = r.choice(GEGENBEISPIEL_FAELLE)
    gueltig = [n for n in range(start, 100) if not P(n)]
    tipp = {"n² + n + 41 ist eine Primzahl": "n = 41: 41² + 41 + 41 = 41 · 43 ist keine Primzahl",
            "n² − n + 11 ist eine Primzahl": "n = 11: 11² − 11 + 11 = 11² ist keine Primzahl",
            "2ⁿ + 1 ist eine Primzahl": "n = 3: 2³ + 1 = 9 = 3 · 3"}.get(s, f"z. B. n = {gueltig[0]}")
    a = zahl(f"Behauptung: Für alle n ≥ {start} gilt: {s}.\nGib ein Gegenbeispiel n < 100 an.", gueltig[0],
             f"Jedes n, für das die Aussage falsch ist, zählt – {tipp}.",
           daten={"behauptung": s, "start": start})
    a["gueltig"] = gueltig                               # alle richtigen Gegenbeispiele werden akzeptiert
    return a


@gen("B2_beweisart", 1)
def _(r):
    faelle = [
        ("Beim Widerspruchsbeweis von  A → B  nimmt man an:", "A und ¬B", ["¬A", "B und ¬A", "¬A und ¬B"]),
        ("Beim Beweis durch Kontraposition von  A → B  zeigt man:", "¬B → ¬A", ["¬A → ¬B", "B → A", "A ∧ ¬B"]),
        ("Um  ∀x: P(x)  zu widerlegen, genügt:", "ein x mit ¬P(x)", ["ein x mit P(x)", "für alle x gilt ¬P(x)",
                                                                       "P(x) für unendlich viele x"]),
        ("Um  ∃x: P(x)  zu beweisen, genügt:", "ein x mit P(x)", ["für alle x gilt P(x)", "ein x mit ¬P(x)",
                                                                   "kein x mit ¬P(x)"]),
        ("Beim direkten Beweis von  A → B  nimmt man an:", "A", ["B", "¬B", "¬A"]),
    ]
    f, rt, fa = r.choice(faelle)
    return mc(f, rt, fa, r, "Widerspruch: A ∧ ¬B annehmen und zu einem Widerspruch führen; Kontraposition: ¬B → ¬A zeigen.")


def _euklid_paar(r):
    while True:
        g = r.choice([1, 2, 3, 4, 5, 6, 7, 8, 9, 12])
        a, b = g * r.randint(4, 30), g * r.randint(3, 25)
        if a > b and a % b:
            zeilen, x, y = [], a, b
            while y:
                zeilen.append((x, x // y, y, x % y))
                x, y = y, x % y
            if 3 <= len(zeilen) <= 5:
                return a, b, zeilen, x


@gen("A4_euklid", 1)
def _(r):
    a, b, zeilen, g = _euklid_paar(r)
    i = r.randrange(len(zeilen))
    feld = r.choice(["q", "r"] + (["b"] if i > 0 else []))
    txt = []
    for j, (x, q, y, rest) in enumerate(zeilen):
        t = [str(x), str(q), str(y), str(rest)]
        if j == i:
            t[{"q": 1, "b": 2, "r": 3}[feld]] = "□"
        txt.append(f"   {t[0]} = {t[1]} · {t[2]} + {t[3]}")
    wert = {"q": zeilen[i][1], "b": zeilen[i][2], "r": zeilen[i][3]}[feld]
    return zahl(f"Euklidischer Algorithmus für ggT({a}, {b}). Was gehört in das Kästchen □?\n" + "\n".join(txt), wert,
                "Jede Zeile: a = q · b + r mit 0 ≤ r < b; die nächste Zeile rechnet mit (b, r) weiter.",
              daten={"a": a, "b": b, "zeile": i, "feld": feld})


@gen("A4_euklid_ggt", 1)
def _(r):
    a, b, zeilen, g = _euklid_paar(r)
    txt = [f"   {x} = {q} · {y} + {rest}" for x, q, y, rest in zeilen]
    return zahl(f"Euklidischer Algorithmus:\n" + "\n".join(txt) + f"\nWie lautet ggT({a}, {b})?", g,
                "Der letzte Rest ungleich 0 ist der ggT.",
              daten={"a": a, "b": b})


@gen("B3_reste", 2)
def _(r):
    m = r.choice([3, 4, 5, 8])
    e = r.choice([2, 2, 3])
    richtig = sorted({pow(n, e, m) for n in range(m)})
    rt = menge(richtig)
    kand = [menge(sorted(set(r.sample(range(m), r.randint(1, m))))) for _ in range(30)]
    falsch = [k for k in dict.fromkeys(kand) if k != rt]
    return mc(f"Welche Reste kann  n{'²' if e == 2 else '³'}  bei Division durch {m} haben (n ∈ ℤ)?", rt, falsch, r,
              f"Fallunterscheidung nach n mod {m}: n ≡ 0, …, {m - 1} einsetzen.",
              daten={"m": m, "e": e}, opt={menge(x): sorted(x) for x in [[i for i in range(m) if b >> i & 1] for b in range(2 ** m)]})


TEILBAR_FAELLE = [("n³ − n", lambda n: n ** 3 - n), ("n(n + 1)", lambda n: n * (n + 1)),     # mit Lean geprüft (lean_pruefen.py)
                  ("n(n + 1)(n + 2)", lambda n: n * (n + 1) * (n + 2)), ("n³ + 2n", lambda n: n ** 3 + 2 * n),
                  ("n² + n", lambda n: n * n + n)]
TEILBAR_KANDIDATEN = (2, 3, 4, 5, 6, 8, 9, 10, 12)


@gen("B3_teiler", 2)
def _(r):
    s, f = r.choice(TEILBAR_FAELLE)
    g = 0
    for n in range(1, 60):
        g = math.gcd(g, f(n))
    teiler = [d for d in range(2, g + 1) if g % d == 0]
    nicht = [d for d in TEILBAR_KANDIDATEN if g % d]
    d = r.choice(teiler) if r.random() < 0.6 or not nicht else r.choice(nicht)
    gilt = g % d == 0
    if gilt:
        e = f"Ja. Fallunterscheidung nach dem Rest von n bei Division durch {d} zeigt: {d} teilt {s} immer."
    else:
        n0 = next(n for n in range(1, 60) if f(n) % d)
        e = f"Nein. Gegenbeispiel n = {n0}: {s} = {f(n0)} ist nicht durch {d} teilbar."
    a = wf(f"Gilt für alle n ≥ 1:  {d}  teilt  {s} ?", gilt, e,
           daten={"term": s, "d": d})
    if not gilt:
        a["gegenbeispiel"] = f"n = {n0}: {s} = {f(n0)}, und das ist nicht durch {d} teilbar."
    return a
@gen("B4_schubfach", 1)
def _(r):
    faelle = []
    k = r.randint(2, 4)
    f = r.randint(2, 5)
    faelle.append((f"Eine Schublade enthält Socken in {f} Farben (von jeder Farbe genug). Wie viele muss man "
                   f"blind ziehen, um sicher {k} gleichfarbige zu haben?", f * (k - 1) + 1,
                   f"Schubfach: {f} Farben · {k - 1} + 1 = {f * (k - 1) + 1}."))
    faelle.append((f"Wie viele Personen braucht man mindestens, damit sicher {k} im selben Monat Geburtstag haben?",
                   12 * (k - 1) + 1, f"12 Monate · {k - 1} + 1 = {12 * (k - 1) + 1}."))
    n = r.randint(3, 8)
    faelle.append((f"Wie viele Zahlen aus {{1, …, {2 * n}}} muss man mindestens wählen, damit sicher zwei "
                   f"aufeinanderfolgende dabei sind?", n + 1,
                   f"Paare {{1, 2}}, {{3, 4}}, …: {n} Schubfächer, also {n} + 1."))
    i = r.randrange(len(faelle))
    s, w, e = faelle[i]
    return zahl(s, w, e, daten=[{"art": "sorten", "f": f, "k": k}, {"art": "sorten", "f": 12, "k": k}, {"art": "nachbarn", "n": n}][i])


SUMMEN = {"n²": lambda n: n * n, "n(n + 1)/2": lambda n: n * (n + 1) // 2, "n(n + 1)": lambda n: n * (n + 1),
          "n(n + 1)(2n + 1)/6": lambda n: n * (n + 1) * (2 * n + 1) // 6, "2ⁿ⁺¹ − 1": lambda n: 2 ** (n + 1) - 1,
          "2ⁿ − 1": lambda n: 2 ** n - 1, "(n(n + 1)/2)²": lambda n: (n * (n + 1) // 2) ** 2, "n² + 1": lambda n: n * n + 1}


@gen("B5_formel", 2)
def _(r):
    faelle = [("Σᵢ₌₁ⁿ (2i − 1)", lambda n: sum(2 * i - 1 for i in range(1, n + 1))),
              ("Σᵢ₌₁ⁿ i", lambda n: sum(range(1, n + 1))), ("Σᵢ₌₁ⁿ 2i", lambda n: sum(2 * i for i in range(1, n + 1))),
              ("Σᵢ₌₀ⁿ 2ⁱ", lambda n: sum(2 ** i for i in range(n + 1)))]
    s, f = r.choice(faelle)
    passt = lambda k: all(SUMMEN[k](n) == f(n) for n in range(1, 12))
    richtig = [k for k in SUMMEN if passt(k)]
    assert len(richtig) == 1
    falsch = [k for k in SUMMEN if not passt(k)]
    r.shuffle(falsch)
    return mc(f"Welche geschlossene Form gilt für  {s}  (n ≥ 1)?", richtig[0], falsch, r,
              "Für n = 1, 2, 3 einsetzen und vergleichen; bewiesen wird es per vollständiger Induktion.",
              pruef=passt,
              daten={"summe": s}, opt={k: k for k in SUMMEN})



INDUKTIONSBEWEISE = [  # (Behauptung, Beweis, korrekt?, Erklärung)
    ("Für alle n ≥ 1 gilt  1 + 2 + … + n = n(n + 1)/2.",
     "Anfang n = 1: 1 = 1·2/2. ✓\nSchritt: Es gelte die Formel für n. Dann ist 1 + … + n + (n + 1) = n(n + 1)/2 + (n + 1) = (n + 1)(n + 2)/2.",
     True, "Anfang und Schritt stimmen, die Induktionshypothese wird richtig benutzt."),
    ("Für alle n ≥ 1 gilt  1 + 3 + … + (2n − 1) = n².",
     "Anfang n = 1: 1 = 1². ✓\nSchritt: 1 + … + (2n − 1) + (2n + 1) = n² + 2n + 1 = (n + 1)².",
     True, "Korrekt: Induktionshypothese n² eingesetzt, dann binomische Formel."),
    ("Für alle n ≥ 0 gilt  2ⁿ ≥ n + 1.",
     "Anfang n = 0: 1 ≥ 1. ✓\nSchritt: 2ⁿ⁺¹ = 2 · 2ⁿ ≥ 2(n + 1) = 2n + 2 ≥ n + 2.",
     True, "Korrekt: Induktionshypothese benutzt und 2n + 2 ≥ n + 2 abgeschätzt."),
    ("Für alle n ≥ 1 gilt  n = n + 1.",
     "Schritt: Es gelte n = n + 1. Addiert man auf beiden Seiten 1, erhält man n + 1 = n + 2.",
     False, "Die Induktionsbasis fehlt – und sie ist falsch (1 ≠ 2). Ohne Anfang beweist der Schritt nichts."),
    ("Für alle n ≥ 1 ist  n² + n  ungerade.",
     "Schritt: Ist n² + n ungerade, dann ist (n + 1)² + (n + 1) = (n² + n) + 2n + 2 ungerade + gerade, also ungerade.",
     False, "Der Schritt stimmt, aber der Anfang fehlt: n = 1 liefert 2, das ist gerade. Die Aussage ist falsch."),
    ("Alle Pferde haben dieselbe Farbe.",
     "Anfang: Ein Pferd hat dieselbe Farbe wie es selbst. ✓\nSchritt: Bei n + 1 Pferden haben die ersten n und die letzten n jeweils dieselbe Farbe; die Gruppen überlappen sich, also alle.",
     False, "Für n = 1 (zwei Pferde) überlappen sich die beiden Gruppen gar nicht – der Schritt von 1 auf 2 scheitert."),
    ("Für alle n ≥ 1 gilt  1 + 2 + … + n = n(n + 1)/2.",
     "Anfang n = 1: 1 = 1. ✓\nSchritt: Wir nehmen an, die Formel gilt für n + 1. Dann gilt sie auch für n.",
     False, "Falsche Richtung: Im Schritt muss man aus A(n) die Aussage A(n + 1) folgern, nicht umgekehrt."),
    ("Für alle n ≥ 1 gilt  2ⁿ > n².",
     "Anfang n = 1: 2 > 1. ✓\nSchritt: 2ⁿ⁺¹ = 2 · 2ⁿ > 2n² ≥ (n + 1)².",
     False, "2n² ≥ (n + 1)² gilt erst ab n = 3 – und die Aussage ist für n = 2, 3, 4 falsch (4 > 4? nein)."),
    ("Für alle n ≥ 1 ist  n³ − n  durch 3 teilbar.",
     "Anfang n = 1: 0 ist durch 3 teilbar. ✓\nSchritt: (n + 1)³ − (n + 1) = (n³ − n) + 3(n² + n). Beide Summanden sind durch 3 teilbar.",
     True, "Korrekt: n³ − n nach Induktionshypothese, 3(n² + n) offensichtlich durch 3 teilbar."),
]


@gen("B5_beweis", 2)
def _(r):
    b, beweis, ok, e = r.choice(INDUKTIONSBEWEISE)
    return wf(f"Behauptung: {b}\n{beweis}\nAussage: Dieser Induktionsbeweis ist korrekt.", ok, e)

@gen("B5_schritt", 1)
def _(r):
    faelle = [("Was zeigt man im Induktionsschritt?", "A(n) → A(n + 1) für alle n ≥ n₀",
               ["A(n₀)", "A(n + 1) → A(n)", "A(n) für ein n"]),
              ("Was zeigt man in der Induktionsbasis?", "A(n₀)", ["A(n) → A(n + 1)", "A(n) für alle n", "A(n + 1)"]),
              ("Was ist die Induktionshypothese?", "A(n) gilt für ein festes n ≥ n₀",
               ["A(n) gilt für alle n", "A(n + 1) gilt", "A(n₀) ist falsch"])]
    f, rt, fa = r.choice(faelle)
    return mc(f, rt, fa, r, "Anfang: A(n₀). Schritt: Unter der Induktionshypothese A(n) zeigt man A(n + 1).")


@gen("B5_wert", 1)
def _(r):
    n = r.randint(3, 6)
    s, f, e = r.choice([("Σᵢ₌₁ⁿ (2i − 1)", lambda n: n * n, "n²"), ("Σᵢ₌₁ⁿ i", lambda n: n * (n + 1) // 2, "n(n + 1)/2"),
                        ("Σᵢ₌₀ⁿ 2ⁱ", lambda n: 2 ** (n + 1) - 1, "2ⁿ⁺¹ − 1")])
    return zahl(f"Bestimme  {s}  für n = {n}.", f(n), f"Formel {e} mit n = {n}.",
              daten={"summe": s, "n": n})


INDUKTIONS_BEWEISE = [   # wie im Skript: Die Induktionshypothese steht im Induktionsschritt
    ("Σᵢ₌₁ⁿ i = n(n+1)/2 für alle n ≥ 1", [
        "IB (n = 1): links 1, rechts 1·2/2 = 1. ✓",
        "IS (n → n+1): Sei n ≥ 1. IH: Es gelte Σᵢ₌₁ⁿ i = n(n+1)/2.",
        "Σᵢ₌₁ⁿ⁺¹ i = Σᵢ₌₁ⁿ i + (n+1) =ᴵᴴ n(n+1)/2 + (n+1)",
        "= (n+1)(n+2)/2 – das ist die Formel für n+1.",
        "Also gilt die Formel für alle n ≥ 1."]),
    ("Σᵢ₌₁ⁿ (2i−1) = n² für alle n ≥ 1", [
        "IB (n = 1): links 1, rechts 1² = 1. ✓",
        "IS (n → n+1): Sei n ≥ 1. IH: Es gelte Σᵢ₌₁ⁿ (2i−1) = n².",
        "Σᵢ₌₁ⁿ⁺¹ (2i−1) = Σᵢ₌₁ⁿ (2i−1) + (2n+1) =ᴵᴴ n² + 2n + 1",
        "= (n+1)² – das ist die Aussage für n+1.",
        "Also gilt die Aussage für alle n ≥ 1."]),
    ("2ⁿ > n für alle n ≥ 1", [
        "IB (n = 1): 2¹ = 2 > 1. ✓",
        "IS (n → n+1): Sei n ≥ 1. IH: Es gelte 2ⁿ > n.",
        "Dann ist 2ⁿ⁺¹ = 2 · 2ⁿ >ᴵᴴ 2n",
        "und 2n ≥ n + 1 wegen n ≥ 1, also 2ⁿ⁺¹ > n + 1.",
        "Also gilt 2ⁿ > n für alle n ≥ 1."]),
    ("n² + n ist gerade für alle n ≥ 0", [
        "IB (n = 0): 0² + 0 = 0 ist gerade. ✓",
        "IS (n → n+1): Sei n ≥ 0. IH: n² + n ist gerade.",
        "Dann ist (n+1)² + (n+1) = (n² + n) + 2(n + 1).",
        "Nach IH ist n² + n gerade, 2(n+1) ist gerade – die Summe also auch.",
        "Also ist n² + n gerade für alle n ≥ 0."]),
]

ANDERE_BEWEISE = [
    ("Direkter Beweis: Die Summe zweier gerader Zahlen ist gerade.", [
        "Seien a und b gerade.",
        "Dann gibt es k, m ∈ ℤ mit a = 2k und b = 2m.",
        "Also a + b = 2k + 2m = 2(k + m).",
        "Da k + m ∈ ℤ, ist a + b gerade. ∎"]),
    ("Kontraposition: Ist n² ungerade, so ist n ungerade.", [
        "Wir zeigen die Kontraposition: Ist n gerade, so ist n² gerade.",
        "Sei n gerade, also n = 2k für ein k ∈ ℤ.",
        "Dann n² = 4k² = 2 · (2k²).",
        "Also ist n² gerade – damit gilt die Aussage. ∎"]),
    ("Widerspruch: Es gibt keine größte natürliche Zahl.", [
        "Angenommen, es gibt eine größte natürliche Zahl N.",
        "Dann ist auch N + 1 eine natürliche Zahl.",
        "Es gilt N + 1 > N.",
        "Widerspruch zur Annahme, dass N die größte ist. ∎"]),
    ("Fallunterscheidung: n² + n ist für jedes n ∈ ℤ gerade.", [
        "Es gilt n² + n = n(n + 1).",
        "Fall 1: n gerade – dann ist der Faktor n gerade.",
        "Fall 2: n ungerade – dann ist n + 1 gerade.",
        "In beiden Fällen ist das Produkt gerade. ∎"]),
]


def _ordnen(titel, schritte, r, art):
    return {"typ": "ordnen", "schritte": list(schritte), "loesung": list(range(len(schritte))),
            "frage": f"{art}: {titel}\nTippe die Schritte in der richtigen Reihenfolge an.",
            "erklaerung": "Annahme → umformen → Folgerung."}


@gen("B5_ordnen", 1)
def b5_ordnen(r):
    titel, schritte = r.choice(INDUKTIONS_BEWEISE)
    a = _ordnen(titel, schritte, r, "Induktionsbeweis")
    a["erklaerung"] = "IB, dann der IS: erst die IH hinschreiben, dann A(n + 1) mit der IH zeigen. Zum Schluss: gilt für alle n."
    return a


@gen("B2_ordnen", 1)
def b2_ordnen(r):
    titel, schritte = r.choice(ANDERE_BEWEISE)
    return _ordnen(titel, schritte, r, "Beweis")


@gen("B6_rekursion", 1)
def _(r):
    a0 = r.randint(0, 3)
    p, q = r.randint(1, 2), r.randint(-1, 3)
    k = r.randint(2, 3)
    a = a0
    for _ in range(k):
        a = p * a + q
    qs = f" + {q}" if q > 0 else (f" − {-q}" if q < 0 else "")
    faktor = "" if p == 1 else f"{p}·"
    return zahl(f"a₀ = {a0},  aₙ₊₁ = {faktor}aₙ{qs}.  Bestimme  a{'₀₁₂₃₄₅₆₇₈₉'[k]} .", a, "Schritt für Schritt einsetzen.",
              daten={"a0": a0, "p": p, "q": q, "k": k})


@gen("B6_fib", 2)
def _(r):
    a, b = r.randint(0, 2), r.randint(1, 3)
    k = r.randint(3, 4)                                  # wenige Schritte: Prinzip statt Rechenarbeit
    x, y = a, b
    for _ in range(k - 1):
        x, y = y, x + y
    return zahl(f"f₀ = {a}, f₁ = {b}, fₙ₊₂ = fₙ₊₁ + fₙ.  Bestimme  f{'₀₁₂₃₄₅₆₇₈₉'[k]} .", y, "Folge der Reihe nach berechnen.",
              daten={"a": a, "b": b, "k": k})


# ---------------------------------------------------------------- Algebra
def istprim(n):
    return n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))


OPERATIONEN = [("(a + b) mod {n}", lambda a, b, n: (a + b) % n), ("(a · b) mod {n}", lambda a, b, n: a * b % n),
               ("(a − b) mod {n}", lambda a, b, n: (a - b) % n), ("max(a, b)", lambda a, b, n: max(a, b)),
               ("(a + b + 1) mod {n}", lambda a, b, n: (a + b + 1) % n), ("(2a + b) mod {n}", lambda a, b, n: (2 * a + b) % n)]


@gen("A1_eigenschaft", 2)
def _(r):
    n = r.randint(3, 6)
    s, op = r.choice(OPERATIONEN)
    M = range(n)
    e = r.choice(["kommutativ", "assoziativ"])
    w = (all(op(a, b, n) == op(b, a, n) for a in M for b in M) if e == "kommutativ" else
         all(op(op(a, b, n), c, n) == op(a, op(b, c, n), n) for a in M for b in M for c in M))
    return wf(f"Auf M = {{0, …, {n - 1}}} sei  a ∘ b = {s.format(n=n)}.\nIst ∘ {e}?", w,
              "Kommutativ: a ∘ b = b ∘ a. Assoziativ: (a ∘ b) ∘ c = a ∘ (b ∘ c) für alle a, b, c.",
              daten={"op": s, "n": n, "eigenschaft": e})


@gen("A1_neutral", 2)
def _(r):
    n = r.randint(4, 9)
    k = r.randint(1, n - 1)
    s, e, op = r.choice([(f"(a + b + {k}) mod {n}", (-k) % n, "plus_k"), (f"(a · b) mod {n}", 1, "mal"), ("max(a, b)", 0, "max"),
                         (f"min(a, b)", n - 1, "min")])
    return zahl(f"Auf {{0, …, {n - 1}}} sei  a ∘ b = {s}.  Welches Element ist neutral?", e,
                "Neutral ist e mit a ∘ e = e ∘ a = a für alle a.",
              daten={"op": op, "n": n, "k": k})


def ordnung_add(a, n):
    return n // math.gcd(a, n)


@gen("A2_inverses", 1)
def _(r):
    if r.random() < 0.5:
        n = r.randint(5, 15)
        a = r.randint(1, n - 1)
        return zahl(f"Was ist das Inverse von {a} in (ℤ_{n}, +)?", (-a) % n, f"{a} + {(-a) % n} ≡ 0 (mod {n}).",
                  daten={"art": "+", "n": n, "a": a})
    p = r.choice([5, 7, 11, 13])
    a = r.randint(2, p - 1)
    inv = pow(a, -1, p)
    return zahl(f"Was ist das Inverse von {a} in (ℤ_{p} \\ {{0}}, ·)?", inv, f"{a} · {inv} = {a * inv} ≡ 1 (mod {p}).",
              daten={"art": "·", "n": p, "a": a})


@gen("A2_ordnung", 2)
def _(r):
    if r.random() < 0.5:
        n = r.randint(6, 20)
        a = r.randint(1, n - 1)
        return zahl(f"Welche Ordnung hat {a} in (ℤ_{n}, +)?", ordnung_add(a, n), f"n / ggT(a, n) = {n} / {math.gcd(a, n)}.",
                  daten={"art": "+", "n": n, "a": a})
    p = r.choice([5, 7, 11, 13])
    a = r.randint(2, p - 1)
    k = 1
    while pow(a, k, p) != 1:
        k += 1
    return zahl(f"Welche Ordnung hat {a} in (ℤ_{p} \\ {{0}}, ·)?", k, f"Kleinstes k mit {a}^k ≡ 1 (mod {p}).",
              daten={"art": "·", "n": p, "a": a})


@gen("A2_gruppe", 2)
def _(r):
    n = r.randint(2, 15)
    art = r.choice(["(ℤ_{n}, +)", "(ℤ_{n} \\ {{0}}, ·)", "(ℤ_{n}, ·)"])
    w = {"(ℤ_{n}, +)": True, "(ℤ_{n} \\ {{0}}, ·)": istprim(n), "(ℤ_{n}, ·)": n == 1}[art]
    return wf(f"Ist {art.format(n=n)} eine Gruppe?", w,
              "(ℤ_n, +) immer; (ℤ_n \\ {0}, ·) genau für Primzahlen n; (ℤ_n, ·) nie (0 hat kein Inverses).",
              daten={"art": {"(ℤ_{n}, +)": "+", "(ℤ_{n} \\ {{0}}, ·)": "· ohne 0", "(ℤ_{n}, ·)": "·"}[art], "n": n})


@gen("A3_koerper", 1)
def _(r):
    n = r.randint(2, 21)
    return wf(f"Ist ℤ_{n} ein Körper?", istprim(n), "ℤ_n ist genau dann ein Körper, wenn n eine Primzahl ist.",
              daten={"n": n})


@gen("A3_gleichung", 2)
def _(r):
    p = r.choice([5, 7, 11, 13])
    a = r.randint(2, p - 1)
    b, c = r.randint(0, p - 1), r.randint(0, p - 1)
    x = (c - b) * pow(a, -1, p) % p
    return zahl(f"Löse in ℤ_{p}:  {a}·x + {b} = {c}  (x ∈ {{0, …, {p - 1}}}).", x,
                f"x = ({c} − {b}) · {a}⁻¹ mod {p} = {x}.",
              daten={"p": p, "a": a, "b": b, "c": c})


@gen("A4_ggt", 1)
def _(r):
    g = r.randint(2, 12)
    a, b = g * r.randint(2, 15), g * r.randint(2, 15)
    return zahl(f"Bestimme  ggT({a}, {b}) .", math.gcd(a, b), "Euklidischer Algorithmus.",
              daten={"a": a, "b": b})


@gen("A4_potenz", 1)
def _(r):
    n = r.choice([5, 7, 10, 11])
    a, k = r.randint(2, 4), r.randint(2, 4)              # klein: im Kopf, Schritt für Schritt mod n
    w, schritte = 1, []
    for _ in range(k):
        w = w * a % n
        schritte.append(str(w))
    return zahl(f"Bestimme  {a}^{k} mod {n} .", pow(a, k, n),
                f"Potenzen von {a} mod {n} der Reihe nach: {', '.join(schritte)}.",
              daten={"a": a, "k": k, "n": n})


# ---------------------------------------------------------------- Selbstprüfung

# ---------------------------------------------------------------- Algebra: Gruppenaxiome (Klausurschwerpunkt)
AXIOME = ["Abgeschlossenheit", "Assoziativität", "Neutrales Element", "Inverse Elemente"]
# (Struktur, ist Gruppe, verletztes Axiom oder None, Begründung)
STRUKTUREN = [
    ("(ℤ, +)", True, None, "Neutral 0, Inverses −a."),
    ("(ℚ \\ {0}, ·)", True, None, "Neutral 1, Inverses 1/a."),
    ("(ℝ \\ {0}, ·)", True, None, "Neutral 1, Inverses 1/a."),
    ("({1, −1}, ·)", True, None, "Neutral 1, jedes Element ist zu sich selbst invers."),
    ("(ℤ₅, + mod 5)", True, None, "Neutral 0, Inverses 5 − a."),
    ("(ℕ₀, +)", False, "Inverse Elemente", "Neutral ist 0, aber z. B. 1 hat kein Inverses in ℕ₀ (−1 ∉ ℕ₀)."),
    ("(ℤ, ·)", False, "Inverse Elemente", "Neutral ist 1, aber z. B. 2 hat kein Inverses in ℤ (1/2 ∉ ℤ)."),
    ("(ℚ, ·)", False, "Inverse Elemente", "Neutral ist 1, aber 0 hat kein Inverses."),
    ("(ℕ₀, ·)", False, "Inverse Elemente", "Neutral ist 1, aber 0 (und z. B. 2) haben kein Inverses."),
    ("(P(ℕ), ∪)", False, "Inverse Elemente", "Neutral ist ∅, aber zu {1} gibt es kein N mit {1} ∪ N = ∅."),
    ("(P(ℕ), ∩)", False, "Inverse Elemente", "Neutral ist ℕ, aber zu ∅ gibt es kein N mit ∅ ∩ N = ℕ."),
    ("(ℕ, max)  mit ℕ = {1, 2, …}", False, "Inverse Elemente", "Neutral ist 1, aber max(2, b) ≥ 2 ≠ 1: 2 hat kein Inverses."),
    ("({−1, 0, 1}, +)", False, "Abgeschlossenheit", "1 + 1 = 2 liegt nicht in der Menge."),
    ("({−2, −1, 0, 1, 2}, +)", False, "Abgeschlossenheit", "2 + 1 = 3 liegt nicht in der Menge."),
]


@gen("A2_ist_gruppe", 1)
def _(r):
    s, ok, _v, warum = r.choice(STRUKTUREN)
    return wf(f"Ist  {s}  eine Gruppe?", ok, warum,
              daten={"struktur": s})


@gen("A2_welche_gruppe", 2)
def _(r):
    g = r.choice([x for x in STRUKTUREN if x[1]])
    nicht = r.sample([x for x in STRUKTUREN if not x[1]], 3)
    ist = {x[0]: x[1] for x in STRUKTUREN}
    return mc("Welche der Strukturen ist eine Gruppe?", g[0], [x[0] for x in nicht], r,
              g[3] + " Die anderen: " + " ".join(x[3] for x in nicht[:1]), pruef=lambda o: ist[o],
              daten={}, opt={x[0]: x[0] for x in STRUKTUREN})


@gen("A2_axiom_verletzt", 2)
def _(r):
    s, _ok, v, warum = r.choice([x for x in STRUKTUREN if not x[1]])
    return mc(f"{s} ist keine Gruppe. Welches Gruppenaxiom ist verletzt?", v, [a for a in AXIOME if a != v], r, warum,
              pruef=lambda o: o == v,
              daten={"struktur": s}, opt={x: x for x in AXIOME})


@gen("A2_axiom_formel", 1)
def _(r):
    formeln = {"Abgeschlossenheit": "Für alle x, y ∈ G gilt x ∘ y ∈ G.",
               "Assoziativität": "Für alle x, y, z ∈ G gilt (x ∘ y) ∘ z = x ∘ (y ∘ z).",
               "Neutrales Element": "Es gibt e ∈ G, sodass für alle x ∈ G gilt x ∘ e = x = e ∘ x.",
               "Inverse Elemente": "Zu jedem x ∈ G gibt es y ∈ G mit x ∘ y = e = y ∘ x."}
    a = r.choice(AXIOME)
    return mc(f"Welche Formel beschreibt das Gruppenaxiom „{a}“?", formeln[a], [formeln[b] for b in AXIOME if b != a], r,
              formeln[a], pruef=lambda o: o == formeln[a])


@gen("A2_neutral_inverses", 2)
def _(r):
    c = r.choice([x for x in range(-6, 7) if x])
    vz = f"+ {c}" if c > 0 else f"− {-c}"
    a = r.choice([x for x in range(-5, 9) if x != -c])
    if r.random() < 0.5:
        return zahl(f"Auf ℤ sei  a ∗ b := a + b {vz}.  (ℤ, ∗) ist eine Gruppe.\nWelches Element ist neutral?", -c,
                    f"a ∗ e = a  ↔  a + e {vz} = a  ↔  e = {-c}.",
                  daten={"art": "neutral", "c": c})
    inv = -a - 2 * c
    return zahl(f"Auf ℤ sei  a ∗ b := a + b {vz}.  (ℤ, ∗) ist eine Gruppe mit neutralem Element e = {-c}.\n"
                f"Was ist das Inverse von {a}?", inv,
                f"{a} ∗ x = e  ↔  {a} + x {vz} = {-c}  ↔  x = {inv}.",
              daten={"art": "invers", "c": c, "a": a})


@gen("A2_zusammengesetzt", 3)
def _(r):
    if r.random() < 0.5:   # Blatt 10, Aufgabe 5: a ∗ b = a + b + ab auf ℝ \ {−1}
        a = r.choice([2, 3, 4, 5, 7, 9])
        inv = f"−{a}/{a + 1}"
        return mc(f"Auf H = ℝ \\ {{−1}} sei  a ∗ b := a + b + a·b  (neutrales Element e = 0).\n"
                  f"Was ist das Inverse von {a}?", inv, [f"−{a}", f"1/{a}", f"{a}/{a + 1}"], r,
                  f"{a} + x + {a}x = 0  ↔  x·{a + 1} = −{a}  ↔  x = {inv}.",
                  daten={"art": "a+b+ab", "a": a}, opt={f"−{a}/{a + 1}": (-a, a + 1), f"−{a}": (-a, 1), f"1/{a}": (1, a), f"{a}/{a + 1}": (a, a + 1)})
    a, b = r.choice([x for x in range(-6, 7) if x]), r.choice([2, 3, 4, 5, 7])
    if r.random() < 0.5:
        return mc("Auf M = ℝ × (ℝ \\ {0}) sei  (a, b) ∘ (c, d) := (a + c, b · d).\nWelches Element ist neutral?",
                  "(0, 1)", ["(0, 0)", "(1, 1)", "(1, 0)"], r, "Neutral bei + ist 0, bei · ist 1 – komponentenweise.",
                  daten={"art": "neutral"}, opt={f"({x}, {y})": ((x, 1), (y, 1)) for x in (0, 1) for y in (0, 1)})
    na = f"{-a}"
    return mc(f"Auf M = ℝ × (ℝ \\ {{0}}) sei  (a, b) ∘ (c, d) := (a + c, b · d).\nWas ist das Inverse von ({a}, {b})?",
              f"({na}, 1/{b})", [f"({na}, {-b})", f"(1/{a}, 1/{b})", f"({a}, 1/{b})"], r,
              "Komponentenweise: Inverses bzgl. + ist −a, bzgl. · ist 1/b.",
              daten={"art": "invers", "a": a, "b": b}, opt={f"({na}, 1/{b})": ((-a, 1), (1, b)), f"({na}, {-b})": ((-a, 1), (-b, 1)), f"(1/{a}, 1/{b})": ((1, a), (1, b)), f"({a}, 1/{b})": ((a, 1), (1, b))})


def _tafel_text(el, op):
    zeilen = ["|  ∗ | " + "  ".join(el)]
    for x in el:
        zeilen.append(f"|  {x} | " + "  ".join(op[(x, y)] for y in el))
    return "\n".join(zeilen)


def _tafel_neutral(el, op):
    es = [e for e in el if all(op[(e, x)] == x == op[(x, e)] for x in el)]
    return es[0] if es else None


@gen("A2_tafel", 3)
def _(r):
    """Verknüpfungstafel wie auf Blatt 10: zyklische Gruppe der Ordnung 3 oder 4 (umbenannt) oder gestörte Tafel."""
    n = r.choice([3, 4])
    el = r.sample(["p", "q", "r", "s", "x", "y", "z", "u"], n)
    op = {(el[i], el[j]): el[(i + j) % n] for i in range(n) for j in range(n)}
    e = el[0]
    art = r.choice(["neutral", "invers", "gruppe"])
    if art == "neutral":
        return mc("Die Verknüpfung ∗ auf G = {" + ", ".join(sorted(el)) + "} ist durch die Tafel gegeben:\n"
                  + _tafel_text(sorted(el), op) + "\nWelches Element ist neutral?", e, [x for x in el if x != e], r,
                  f"Zeile und Spalte von {e} wiederholen die Kopfzeile.", pruef=lambda o: o == _tafel_neutral(el, op),
                  daten={"art": art, "G": sorted(el), "op": op}, opt={x: x for x in el})
    if art == "invers":
        x = r.choice(el[1:])
        inv = next(y for y in el if op[(x, y)] == e)
        return mc("Die Verknüpfung ∗ auf G = {" + ", ".join(sorted(el)) + "} ist durch die Tafel gegeben "
                  f"(eine Gruppe mit neutralem Element {e}):\n" + _tafel_text(sorted(el), op)
                  + f"\nWas ist das Inverse von {x}?", inv, [y for y in el if y != inv], r,
                  f"{x} ∗ {inv} = {e}.", pruef=lambda o: op[(x, o)] == e,
                  daten={"art": art, "G": sorted(el), "op": op, "x": x, "e": e}, opt={x: x for x in el})
    if r.random() < 0.5:            # stören: ein Eintrag geändert -> kein Latin square mehr -> keine Gruppe
        a, b = r.choice(el), r.choice(el)
        op[(a, b)] = r.choice([y for y in el if y != op[(a, b)]])
    ok = _ist_gruppe_tafel(el, op)
    return wf("Die Verknüpfung ∗ auf G = {" + ", ".join(sorted(el)) + "} ist durch die Tafel gegeben:\n"
              + _tafel_text(sorted(el), op) + "\nIst (G, ∗) eine Gruppe?", ok,
              "Gruppe: neutrales Element, jedes Element hat ein Inverses, assoziativ. Eine Gruppentafel enthält "
              "in jeder Zeile und Spalte jedes Element genau einmal.",
              daten={"art": art, "G": sorted(el), "op": op})


def _ist_gruppe_tafel(el, op):
    e = _tafel_neutral(el, op)
    if e is None:
        return False
    if not all(any(op[(x, y)] == e and op[(y, x)] == e for y in el) for x in el):
        return False
    return all(op[(op[(a, b)], c)] == op[(a, op[(b, c)])] for a in el for b in el for c in el)


# ---------------------------------------------------------------- Graphen
def _zufallsgraph(r, n, p=0.45, zusammen=True):
    while True:
        E = {(i, j) for i in range(1, n + 1) for j in range(i + 1, n + 1) if r.random() < p}
        if E and (not zusammen or _zusammenhaengend(n, E)):
            return E


def _zusammenhaengend(n, E):
    nb = {v: set() for v in range(1, n + 1)}
    for a, b in E:
        nb[a].add(b)
        nb[b].add(a)
    gesehen, stapel = {1}, [1]
    while stapel:
        v = stapel.pop()
        for w in nb[v] - gesehen:
            gesehen.add(w)
            stapel.append(w)
    return len(gesehen) == n


def _grad(E, v):
    return sum(v in k for k in E)


def mit_graph(n, E, a):
    a["graph"] = (n, sorted(E))                          # zum Zeichnen in der Aufgabe
    return a


def _kanten_text(n, E):
    return f"V = {{1, …, {n}}},  E = {{" + ", ".join(f"{{{a}, {b}}}" for a, b in sorted(E)) + "}"


def _bipartit(n, E):
    farbe = {}
    nb = {v: set() for v in range(1, n + 1)}
    for a, b in E:
        nb[a].add(b)
        nb[b].add(a)
    for s in range(1, n + 1):
        if s in farbe:
            continue
        farbe[s] = 0
        stapel = [s]
        while stapel:
            v = stapel.pop()
            for w in nb[v]:
                if w not in farbe:
                    farbe[w] = 1 - farbe[v]
                    stapel.append(w)
                elif farbe[w] == farbe[v]:
                    return False
    return True


@gen("G1_ungerade", 1)
def _(r):
    """Klausurstil: einen Knoten mit ungeradem Grad angeben (gibt es immer in gerader Anzahl)."""
    while True:
        n = r.randint(4, 7)
        E = _zufallsgraph(r, n)
        ok = [v for v in range(1, n + 1) if _grad(E, v) % 2]
        if ok:
            break
    return mit_graph(n, E, {"typ": "zahl", "loesung": ok[0], "gueltig": ok,
                            "frage": f"Graph G mit  {_kanten_text(n, E)}.\nGib einen Knoten mit ungeradem Grad an.",
                            "erklaerung": "Ungeraden Grad haben: " + ", ".join(f"{v} (Grad {_grad(E, v)})" for v in ok)
                                          + ". Es sind immer gerade viele (Handschlaglemma)."})


@gen("G1_grad", 1)
def _(r):
    n = r.randint(4, 7)
    E = _zufallsgraph(r, n)
    v = r.randint(1, n)
    return mit_graph(n, E, zahl(f"Graph G mit  {_kanten_text(n, E)}.\nWelchen Grad hat Knoten {v}?", _grad(E, v),
                f"deg({v}) = Anzahl der Kanten an {v}.",
               daten={"v": v}))



@gen("G1_zeichnung", 1)
def _(r):
    """G = (V, E) als Tupel gegeben – welche der 4 Zeichnungen passt? (gerichtet oder ungerichtet)"""
    n = r.randint(4, 5)
    gerichtet = r.random() < 0.5
    while True:
        E = set(_zufallsgraph(r, n, 0.5))
        if 3 <= len(E) <= min(7, n * (n - 1) // 2 - 2):    # Platz für „falsche“ Kanten
            break
    if gerichtet:
        E = {(v, w) if r.random() < 0.5 else (w, v) for v, w in E}
    alle = [(v, w) for v in range(1, n + 1) for w in range(1, n + 1) if v < w or (gerichtet and v != w)]
    kandidaten = []
    if gerichtet:
        kandidaten.append(("ungerichtet", frozenset(tuple(sorted(k)) for k in E), False))
        k = r.choice(sorted(E))
        kandidaten.append(("umgedreht", frozenset(E - {k} | {(k[1], k[0])}), True))
    else:
        kandidaten.append(("gerichtet", frozenset(E), True))
    for _ in range(40):                                  # eine Kante weg, eine andere dazu
        weg = r.choice(sorted(E))
        neu = r.choice([k for k in alle if k not in E and (k[1], k[0]) not in E])
        kandidaten.append(("getauscht", frozenset(E - {weg} | {neu}), gerichtet))
    richtig = (frozenset(E), gerichtet)
    falsch = []
    for _, F, g in kandidaten:
        if (F, g) != richtig and (F, g) not in falsch:
            falsch.append((F, g))
    falsch = falsch[:3]
    ids = {f"g{i}": x for i, x in enumerate([richtig] + falsch)}
    if gerichtet:
        et = "{" + ", ".join(f"({v}, {w})" for v, w in sorted(E)) + "}"
        art = "Gerichteter"
    else:
        et = "{" + ", ".join(f"{{{v}, {w}}}" for v, w in sorted(E)) + "}"
        art = "Ungerichteter"
    a = mc(f"{art} Graph  G = (V, E):   V = {{1, …, {n}}},   E = {et}  \nWelche Zeichnung zeigt G?", "g0",
           [k for k in ids if k != "g0"], r,
           ("Gerichtet: Kanten sind Paare (v, w) und werden als Pfeil v → w gezeichnet." if gerichtet else
            "Ungerichtet: Kanten sind Mengen {v, w} und werden als Linie ohne Pfeil gezeichnet.")
           + " Jede Kante aus E muss vorkommen – und keine weitere.")
    a["daten"] = {"n": n, "E": sorted(E), "gerichtet": gerichtet}
    a["graphen"] = [(n, sorted(ids[o][0]), ids[o][1]) for o in a["optionen"]]
    a["optionen"] = [f"Zeichnung {i + 1}" for i in range(len(a["optionen"]))]
    return a

# ---------------------------------------------------------------- Graph als (V, E) aus der Zeichnung (Klausur!)
def _kanten(E):
    return "{" + ", ".join(f"{{{v}, {w}}}" for v, w in sorted(E)) + "}"


@gen("G4_kantenmenge", 1)
def _(r):
    n = r.randint(4, 5)
    while True:
        E = _zufallsgraph(r, n, 0.5)
        if 3 <= len(E) <= 7 and len(E) < n * (n - 1) // 2:
            break
    alle = [(v, w) for v in range(1, n + 1) for w in range(v + 1, n + 1)]
    rest = [k for k in alle if k not in E]
    falsch = [frozenset(E - {r.choice(sorted(E))}), frozenset(E | {r.choice(rest)}),
              frozenset(E - {r.choice(sorted(E))} | {r.choice(rest)})]
    a = mc("Welche Kantenmenge E hat der gezeichnete Graph G = (V, E)?", _kanten(E), [_kanten(F) for F in falsch], r,
           f"Jede Linie ist eine Kante {{v, w}}: genau {len(E)} Stück – alle aufschreiben, keine doppelt.",
           pruef=lambda o: o == _kanten(E),
           opt={_kanten(F): sorted(F) for F in falsch + [E]})
    a["graph"] = (n, sorted(E))
    return a


@gen("G4_kante_drin", 1)
def _(r):
    n = r.randint(4, 6)
    E = _zufallsgraph(r, n, 0.45)
    v, w = r.sample(range(1, n + 1), 2)
    k = (min(v, w), max(v, w))
    a = wf(f"Gilt für den gezeichneten Graphen  {{{k[0]}, {k[1]}}} ∈ E ?", k in E,
           f"Ist {k[0]} direkt mit {k[1]} durch eine Linie verbunden? " + ("Ja." if k in E else "Nein."),
           daten={"kante": k})
    a["graph"] = (n, sorted(E))
    return a


@gen("G4_vollstaendig", 1)
def _(r):
    n = r.randint(3, 8)
    if r.random() < 0.5:
        return zahl(f"K_{n} ist der vollständige Graph mit {n} Knoten (jeder mit jedem verbunden).\n"
                    f"Wie viele Kanten hat K_{n}?", n * (n - 1) // 2,
                    f"Jeder Knoten hat Grad {n - 1}; Gradsumme {n}·{n - 1} = 2·|E|, also |E| = {n * (n - 1) // 2}.",
                  daten={"art": "kanten", "n": n})
    return zahl(f"K_{n} ist der vollständige Graph mit {n} Knoten (jeder mit jedem verbunden).\n"
                f"Welchen Grad hat jeder Knoten in K_{n}?", n - 1, f"Jeder Knoten ist mit den {n - 1} anderen verbunden.",
              daten={"art": "grad", "n": n})


@gen("G4_kreis", 1)
def _(r):
    n = r.randint(3, 9)
    frage = r.choice(["kanten", "grad", "euler", "bipartit"])
    erk = f"Cₙ ist der Kreis mit n Knoten: 1 – 2 – … – n – 1.  "
    if frage == "kanten":
        return zahl(f"C_{n} ist der Kreisgraph mit {n} Knoten.\nWie viele Kanten hat C_{n}?", n, erk + f"C_{n} hat {n} Kanten.",
                  daten={"art": frage, "n": n})
    if frage == "grad":
        return zahl(f"C_{n} ist der Kreisgraph mit {n} Knoten.\nWelchen Grad hat jeder Knoten?", 2, erk + "Jeder Knoten hat zwei Nachbarn.",
                  daten={"art": frage, "n": n})
    if frage == "euler":
        return wf(f"C_{n} ist der Kreisgraph mit {n} Knoten.\nBesitzt C_{n} eine Eulertour?", True,
                  erk + "Zusammenhängend und alle Grade gerade (2) – also ja.",
                  daten={"art": frage, "n": n})
    return wf(f"C_{n} ist der Kreisgraph mit {n} Knoten.\nIst C_{n} bipartit?", n % 2 == 0,
              erk + ("Gerade Länge: abwechselnd färben klappt." if n % 2 == 0 else "Ungerade Länge: abwechselnd färben geht nicht auf."),
              daten={"art": frage, "n": n})


@gen("G4_gradfolge", 2)
def _(r):
    n = r.randint(4, 7)
    E = _zufallsgraph(r, n, 0.5)
    gr = sorted((sum(1 for k in E if v in k) for v in range(1, n + 1)), reverse=True)
    return zahl(f"Ein Graph hat die Knotengrade  {', '.join(map(str, gr))}.\nWie viele Kanten hat er?", len(E),
                f"Gradsumme = 2·|E|:  {sum(gr)} = 2·{len(E)}.",
              daten={"grade": gr, "n": n, "E": sorted(E)})


# ---------------------------------------------------------------- ℤₙ*, modulo rechnen (Klausur: Gruppen, modulo, Körper-Begriff)
def _phi(n):
    return sum(1 for x in range(1, n) if math.gcd(x, n) == 1)


@gen("A6_zn_stern", 1)
def _(r):
    n = r.choice([6, 8, 9, 10, 12, 14, 15])
    E = [x for x in range(1, n) if math.gcd(x, n) == 1]
    mg = lambda m: "{" + ", ".join(map(str, m)) + "}"
    falsch = [mg(range(1, n)), mg([x for x in range(1, n) if n % x]), mg([x for x in E if x != E[-1]]),
              mg([x for x in range(1, n) if x % 2])]
    return mc(f"ℤ_{n}* = {{x ∈ ℤ_{n} | x und {n} sind teilerfremd}}.\nWelche Menge ist ℤ_{n}*?", mg(E), falsch, r,
              f"Alle x mit ggT(x, {n}) = 1: {mg(E)}.", pruef=lambda o: o == mg(E),
              daten={"n": n}, opt={mg(m): list(m) for m in [E, range(1, n), [x for x in range(1, n) if n % x], E[:-1], range(1, n, 2)]})


@gen("A6_inverses_mult", 2)
def _(r):
    n = r.choice([7, 9, 10, 11, 13])
    x = r.choice([x for x in range(2, n) if math.gcd(x, n) == 1])
    y = pow(x, -1, n)
    return zahl(f"Bestimme das multiplikative Inverse von {x} in ℤ_{n}*   (also y mit {x} · y ≡ 1 mod {n}).", y,
                f"{x} · {y} = {x * y} = {x * y // n} · {n} + 1.  (Systematisch: erweiterter Euklid.)",
              daten={"n": n, "x": x})


@gen("A7_koerper_begriff", 1)
def _(r):
    faelle = [
        ("Was gilt in einem Körper (K, +, ·)?", "(K, +) und (K \\ {0}, ·) sind abelsche Gruppen, und es gilt das Distributivgesetz",
         ["(K, +) ist eine Gruppe, mehr nicht", "(K, ·) ist eine Gruppe (auch mit 0)", "K ist endlich und hat Primzahl-viele Elemente"]),
        ("Für welche n ist ℤₙ (mit + und · modulo n) ein Körper?", "genau dann, wenn n eine Primzahl ist",
         ["für alle n ≥ 2", "genau dann, wenn n gerade ist", "für kein n"]),
        ("Welche Struktur ist ein Körper?", "(ℝ, +, ·)", ["(ℤ, +, ·)", "(ℕ, +, ·)", "(ℤ₆, +, ·)"]),
        ("Warum ist (ℤ, +, ·) kein Körper?", "2 hat in ℤ kein multiplikatives Inverses",
         ["(ℤ, +) ist keine Gruppe", "0 hat kein additives Inverses", "die Multiplikation ist nicht kommutativ"]),
    ]
    f, rt, fa = r.choice(faelle)
    return mc(f, rt, fa, r, "Körper: + und · mit allen Gruppen-Eigenschaften (ohne 0 bei ·) und Distributivgesetz.  "
                            "ℤₚ ist genau für Primzahlen p ein Körper.")


@gen("G1_teilerfremd", 2)
def _(r):
    lo = r.randint(2, 5)
    V = list(range(lo, lo + r.randint(4, 5)))
    rel, test = r.choice([("teilerfremd sind (ggT = 1)", lambda a, b: math.gcd(a, b) == 1),
                          ("einen gemeinsamen Teiler > 1 haben", lambda a, b: math.gcd(a, b) > 1)])
    m = sum(1 for a, b in itertools.combinations(V, 2) if test(a, b))
    return zahl(f"Graph mit V = {menge(V)}: Kante zwischen u ≠ v genau dann, wenn u und v {rel}.\n"
                "Wie viele Kanten hat der Graph?", m, "Alle Paare durchgehen und ggT prüfen.",
              daten={"V": V, "gemeinsam": rel.startswith("einen")})


@gen("G2_euler", 2)
def _(r):
    while True:
        n = r.randint(4, 7)
        E = _zufallsgraph(r, n, 0.55)
        ungerade = sum(_grad(E, v) % 2 for v in range(1, n + 1))
        richtig = {0: "Eulertour", 2: "offenen Eulerweg, aber keine Eulertour"}.get(ungerade, "weder noch")
        if r.random() < 0.4 or richtig != "weder noch":
            break
    gr = ", ".join(f"deg({v}) = {_grad(E, v)}" for v in range(1, n + 1))
    return mit_graph(n, E, mc(f"Der zusammenhängende Graph G mit  {_kanten_text(n, E)}  hat …", richtig,
              ["Eulertour", "offenen Eulerweg, aber keine Eulertour", "weder noch"], r,
              f"{gr}. Eulertour ↔ alle Grade gerade; offener Eulerweg ↔ genau zwei ungerade Grade.",
              pruef=lambda o: o == richtig,
               daten={}, opt={"Eulertour": "tour", "offenen Eulerweg, aber keine Eulertour": "offen", "weder noch": "nichts"}))


@gen("G2_bipartit", 2)
def _(r):
    n = r.randint(4, 7)
    E = _zufallsgraph(r, n, r.choice([0.3, 0.45]))
    b = _bipartit(n, E)
    return mit_graph(n, E, wf(f"Graph G mit  {_kanten_text(n, E)}.\nIst G bipartit?", b,
              "Bipartit ↔ Knoten lassen sich mit 2 Farben färben, sodass jede Kante zwei Farben verbindet "
              "↔ kein Kreis ungerader Länge.",
               daten={}))


@gen("G3_baum", 1)
def _(r):
    if r.random() < 0.4:
        n = r.randint(5, 20)
        return zahl(f"Wie viele Kanten hat ein Baum mit {n} Knoten?", n - 1, "Ein Baum mit n Knoten hat n − 1 Kanten.",
                  daten={"art": "anzahl", "n": n})
    n = r.randint(5, 7)
    if r.random() < 0.5:      # zufälliger Baum
        E = {(min(v, w), max(v, w)) for v in range(2, n + 1) for w in [r.randint(1, v - 1)]}
    else:
        E = _zufallsgraph(r, n, 0.4)
    baum = _zusammenhaengend(n, E) and len(E) == n - 1
    return mit_graph(n, E, wf(f"Graph G mit  {_kanten_text(n, E)}.\nIst G ein Baum?", baum,
              f"Baum ↔ zusammenhängend und |E| = |V| − 1 (hier |E| = {len(E)}, |V| = {n}).",
               daten={"art": "ist_baum"}))


@gen("G3_planar", 2)
def _(r):
    art = r.choice(["euler", "kn", "kmn"])
    if art == "euler":
        n = r.randint(4, 12)
        m = r.randint(n, 3 * n - 6)
        return zahl(f"Ein zusammenhängender planarer Graph hat {n} Knoten und {m} Kanten.\n"
                    "In wie viele Gebiete (inkl. Außengebiet) zerlegt er die Ebene?", m - n + 2,
                    f"Eulersche Polyederformel: g = m − n + 2 = {m} − {n} + 2.",
                  daten={"art": "polyeder", "n": n, "m": m})
    if art == "kn":
        if r.random() < 0.3:
            g = r.choice(["K_5", "K_3,3"])
            return wf(f"Ist der Graph {g} planar?", False,
                      "Satz aus der Vorlesung: K_5 und K_3,3 sind nicht planar.",
                      daten={"art": "nicht_planar", "graph": g})
        n = r.randint(3, 7)
        return zahl(f"Der vollständige Graph K_{n} hat {n} Knoten, jeder ist mit jedem verbunden.\n"
                    f"Wie viele Kanten hat K_{n}?", n * (n - 1) // 2,
                    f"K_n hat n · (n − 1) / 2 Kanten: {n} · {n - 1} / 2 = {n * (n - 1) // 2}.",
                  daten={"art": "kn", "n": n})
    a, b = r.randint(1, 4), r.randint(2, 4)
    return zahl(f"Der vollständig bipartite Graph K_{a},{b}: {a} Knoten links, {b} rechts, "
                "jeder linke mit jedem rechten verbunden.\nWie viele Kanten hat er?", a * b,
                f"Jeder der {a} linken Knoten hat {b} Kanten: {a} · {b} = {a * b}.",
              daten={"art": "kmn", "a": a, "b": b})


MODELLE = [("Personen, die sich kennen, sollen auf zwei verschiedene Tanzflächen verteilt werden.", "bipartit"),
           ("Ein Postbote will jede Straße genau einmal entlanggehen und wieder am Start ankommen.", "Eulertour"),
           ("Eine Rundreise soll jede Stadt genau einmal besuchen und zum Start zurückkehren.", "Hamiltonkreis"),
           ("Leitungen auf einer Platine sollen sich nicht kreuzen.", "planar"),
           ("Ein Funknetz soll alle Stationen verbinden, ohne überflüssige Verbindungen (keine Kreise).", "Baum")]


@gen("G3_modell", 1)
def _(r):
    text_, richtig = r.choice(MODELLE)
    return mc(f"{text_}\nWelche Grapheneigenschaft modelliert das?", richtig,
              [m[1] for m in MODELLE if m[1] != richtig], r, f"Gesucht ist: {richtig}.", pruef=lambda o: o == richtig)


# ---------------------------------------------------------------- Logik: Sätze ↔ Formeln (Klausur Aufgabe 1)
# Atom: Buchstabe, dann je (Hauptsatz, Nebensatz mit Verb am Ende, Verb vorn) positiv und verneint
THEMEN_SAETZE = [
    {"A": (("Anna hat Appetit", "Anna Appetit hat", "hat Anna Appetit"),
           ("Anna hat keinen Appetit", "Anna keinen Appetit hat", "hat Anna keinen Appetit")),
     "B": (("Ben backt Brot", "Ben Brot backt", "backt Ben Brot"),
           ("Ben backt kein Brot", "Ben kein Brot backt", "backt Ben kein Brot")),
     "C": (("Carla geht ins Café", "Carla ins Café geht", "geht Carla ins Café"),
           ("Carla geht nicht ins Café", "Carla nicht ins Café geht", "geht Carla nicht ins Café"))},
    {"D": (("Draußen ist es dunkel", "es draußen dunkel ist", "ist es draußen dunkel"),
           ("Draußen ist es hell", "es draußen hell ist", "ist es draußen hell")),
     "H": (("Die Heizung ist warm", "die Heizung warm ist", "ist die Heizung warm"),
           ("Die Heizung ist kalt", "die Heizung kalt ist", "ist die Heizung kalt")),
     "R": (("Das Radio ist an", "das Radio an ist", "ist das Radio an"),
           ("Das Radio ist aus", "das Radio aus ist", "ist das Radio aus")),
     "Z": (("Das Zimmer ist sauber", "das Zimmer sauber ist", "ist das Zimmer sauber"),
           ("Das Zimmer ist schmutzig", "das Zimmer schmutzig ist", "ist das Zimmer schmutzig"))},
    {"D": (("Diana ist durstig", "Diana durstig ist", "ist Diana durstig"),
           ("Diana ist nicht durstig", "Diana nicht durstig ist", "ist Diana nicht durstig")),
     "M": (("Max mixt ein Getränk", "Max ein Getränk mixt", "mixt Max ein Getränk"),
           ("Max mixt kein Getränk", "Max kein Getränk mixt", "mixt Max kein Getränk")),
     "P": (("Paula kocht Pasta", "Paula Pasta kocht", "kocht Paula Pasta"),
           ("Paula kocht keine Pasta", "Paula keine Pasta kocht", "kocht Paula keine Pasta")),
     "S": (("Sam schläft", "Sam schläft", "schläft Sam"),
           ("Sam ist wach", "Sam wach ist", "ist Sam wach"))},
]


def _klein(s):
    return s[0].lower() + s[1:] if s.split()[0] in ("Draußen", "Die", "Das", "Es") else s


def _satz_formel(r, thema, stufe):
    """Zufälliger Satz im Klausurstil und seine Formel."""
    vs = r.sample(sorted(thema), 3 if stufe >= 3 else 2)

    def lit(v, neg=None):
        neg = r.random() < 0.35 if neg is None else neg
        h, n, d = thema[v][1 if neg else 0]
        return (("not", ("var", v)) if neg else ("var", v)), h, n, d
    if stufe < 3:
        art = r.choice(["wenn", "falls", "und", "oder", "gdw", "weder"])
        (f1, h1, n1, d1), (f2, h2, n2, d2) = lit(vs[0], False if art == "weder" else None), \
            lit(vs[1], False if art == "weder" else None)
        return {"wenn": (f"Wenn {n1}, dann {d2}.", ("imp", f1, f2)),
                "falls": (f"{h2}, falls {n1}.", ("imp", f1, f2)),
                "und": (f"{h1} und {_klein(h2)}.", ("and", f1, f2)),
                "oder": (f"{h1} oder {_klein(h2)}.", ("or", f1, f2)),
                "gdw": (f"{h1} genau dann, wenn {n2}.", ("eq", f1, f2)),
                "weder": (f"Weder {d1} noch {d2}.", ("and", ("not", f1), ("not", f2)))}[art]
    art = r.choice(["wenn_und", "falls_weder", "und_gdw", "wenn_oder"])
    (f1, h1, n1, d1), (f2, h2, n2, d2), (f3, h3, n3, d3) = [lit(v, False if art == "falls_weder" and i < 2 else None)
                                                            for i, v in enumerate(vs)]
    return {"wenn_und": (f"Wenn {n1} und {n2}, dann {d3}.", ("imp", ("and", f1, f2), f3)),
            "wenn_oder": (f"Wenn {n1} oder {n2}, dann {d3}.", ("imp", ("or", f1, f2), f3)),
            "falls_weder": (f"{h3}, falls weder {n1} noch {n2}.", ("imp", ("and", ("not", f1), ("not", f2)), f3)),
            "und_gdw": (f"{h1} und {_klein(h2)} genau dann, wenn {n3}.", ("eq", ("and", f1, f2), f3))}[art]


def _verdreht(f, r):
    """Typische Fehlübersetzungen: Richtung, Junktor, Negation."""
    o = f[0]
    out = []
    if o in ("and", "or", "imp", "eq"):
        a, b = f[1], f[2]
        if o == "imp":
            out += [("imp", b, a), ("and", a, b), ("or", a, b)]
        if o == "and":
            out += [("or", a, b), ("imp", a, b)]
        if o == "or":
            out += [("and", a, b), ("eq", a, b)]
        if o == "eq":
            out += [("imp", a, b), ("and", a, b)]
        out += [(o, _neg(a), b), (o, a, _neg(b))]
        out += [(o, x, b) for x in _verdreht(a, r)[:2]] + [(o, a, x) for x in _verdreht(b, r)[:2]]
    elif o == "not":
        out.append(f[1])
    return out


def _neg(f):
    return f[1] if f[0] == "not" else ("not", f)


def _legende(thema, f):
    vs = sorted(variablen(f))
    return "\n".join(f"{v} = {thema[v][0][0]}." for v in vs)


@gen("L1_satz_formel", 2)
def _(r):
    thema = r.choice(THEMEN_SAETZE)
    stufe = r.choice([2, 2, 3])
    satz, f = _satz_formel(r, thema, stufe)
    falsche = []
    for g in _verdreht(f, r):
        if not aequivalent(g, f) and all(not aequivalent(g, x) for x in falsche):
            falsche.append(g)
    r.shuffle(falsche)
    a = mc(f"{_legende(thema, f)}\nWelche Formel passt zu: „{satz}“", text(f), [text(g) for g in falsche[:3]], r,
           "„Wenn X, dann Y“ und „Y, falls X“: X → Y.  „Weder X noch Y“: ¬X ∧ ¬Y.  „genau dann, wenn“: ↔.",
           pruef=lambda o: o == text(f), daten={"formel": f}, opt={text(g): g for g in [f] + falsche})
    a["stufe"] = stufe
    return a


@gen("L1_formel_satz", 2)
def _(r):
    thema = r.choice(THEMEN_SAETZE)
    stufe = r.choice([2, 2, 3])
    paare = []
    for versuch in range(400):                           # mindestens 3 Sätze (sonst neue Ausgangsformel)
        if versuch % 80 == 79 and len(paare) < 3:
            paare = []
        satz, g = _satz_formel(r, thema, stufe)
        if not paare or (variablen(g) == variablen(paare[0][1]) and all(not aequivalent(g, x) for _, x in paare)):
            paare.append((satz, g))
        if len(paare) == 4:
            break
    satz, f = paare[0]
    alle = {s_: g for s_, g in paare}
    a = mc(f"{_legende(thema, f)}\nWelcher Satz passt zur Formel  {text(f)} ?", satz, [s_ for s_, _ in paare[1:]], r,
           "Junktor für Junktor übersetzen: → „wenn … dann“, ∧ „und“, ∨ „oder“, ↔ „genau dann, wenn“, ¬ verneinen.",
           pruef=lambda o: aequivalent(alle[o], f), daten={"formel": f}, opt=alle)
    a["stufe"] = stufe
    return a


AUSSAGEN = [
    ("München ist eine Stadt in Bayern.", True, "Eine Aussage: Sie ist entweder wahr oder falsch (hier wahr)."),
    ("Die Zahl 15 ist eine Primzahl.", True, "Eine (falsche) Aussage – auch falsche Aussagen sind Aussagen."),
    ("Die Gleichung 1 + 3 = 4 ist falsch.", True, "Eine Aussage (sie ist falsch, denn 1 + 3 = 4 stimmt)."),
    ("Nach dem Wintersemester kommt das Sommersemester.", True, "Eine wahre Aussage."),
    ("Europa ist ein Land und kein Kontinent.", True, "Eine (falsche) Aussage."),
    ("Dieser Satz ist keine Frage.", True, "Eine wahre Aussage über sich selbst."),
    ("Jede gerade Zahl größer als 2 ist die Summe zweier Primzahlen.", True,
     "Eine Aussage – auch wenn niemand weiß, ob sie wahr ist (Goldbach-Vermutung)."),
    ("Hat es gestern geregnet?", False, "Eine Frage ist keine Aussage."),
    ("Wie spät ist es?", False, "Eine Frage ist keine Aussage."),
    ("Gib mir das Buch zurück!", False, "Eine Aufforderung ist keine Aussage."),
    ("Dieser Satz ist falsch.", False, "Keine Aussage: Wäre er wahr, wäre er falsch – und umgekehrt."),
    ("x + 1 = 5", False, "Keine Aussage, solange x nicht festgelegt ist (eine Aussageform)."),
    ("Warum ist die Banane krumm?", False, "Eine Frage ist keine Aussage."),
    ("Mach die Tür zu!", False, "Eine Aufforderung ist keine Aussage."),
]


@gen("L0_aussage", 1)
def _(r):
    satz, ja, warum = r.choice(AUSSAGEN)
    return wf(f"Ist das eine Aussage (also entweder wahr oder falsch)?\n„{satz}“", ja, warum)


# ---------------------------------------------------------------- Logik: Begriffe (Wissensfragen)
BEGRIFFE_LOGIK = [
    ("Eine Tautologie ist eine Formel, die …", "für jede Belegung wahr ist"),
    ("Ein Widerspruch (unerfüllbare Formel) ist eine Formel, die …", "für keine Belegung wahr ist"),
    ("Eine erfüllbare Formel ist eine Formel, die …", "für mindestens eine Belegung wahr ist"),
    ("Eine widerlegbare Formel ist eine Formel, die …", "für mindestens eine Belegung falsch ist"),
    ("Zwei Formeln F und G sind logisch äquivalent, wenn …", "sie für jede Belegung denselben Wahrheitswert haben"),
    ("Eine Aussage ist ein Satz, der …", "entweder wahr oder falsch ist"),
    ("Eine Belegung ist eine Abbildung, die …", "jeder Variablen einen Wahrheitswert w oder f zuordnet"),
    ("Eine Junktormenge ist funktional vollständig, wenn …", "sich jede Boolesche Funktion damit ausdrücken lässt"),
]


@gen("L0_begriff", 1)
def _(r):
    i = r.randrange(len(BEGRIFFE_LOGIK))
    frage, richtig = BEGRIFFE_LOGIK[i]
    falsche = [b for j, (_, b) in enumerate(BEGRIFFE_LOGIK) if j != i and j < 4] if i < 4 else \
        [b for j, (_, b) in enumerate(BEGRIFFE_LOGIK) if j != i]
    return mc(frage, richtig, r.sample(falsche, 3), r, f"Definition: {frage[:-2]} {richtig}.")


# ---------------------------------------------------------------- Siebformel: einsetzen und umstellen
SIEB3 = "|A ∪ B ∪ C| = |A| + |B| + |C| − |A ∩ B| − |A ∩ C| − |B ∩ C| + |A ∩ B ∩ C|"


def _drei_mengen(r, art):
    """Elementzahlen der sieben Venn-Flächen → Mächtigkeiten; die Angaben passen also immer zusammen."""
    g = r.randint(0 if art == "paare" else 1, 3)         # in allen dreien
    if art == "alle":
        x = y = z = r.randint(1, 3)
        na = nb = nc = r.randint(1, 5)
    else:
        x, y, z = [r.randint(1, 3)] * 3 if art in ("paare", "paar_gesucht") else (r.randint(0, 4) for _ in range(3))
        na, nb, nc = (r.randint(1, 6) for _ in range(3))
    return {"A": na + x + y + g, "B": nb + x + z + g, "C": nc + y + z + g, "AB": x + g, "AC": y + g, "BC": z + g, "ABC": g,
            "U": na + nb + nc + x + y + z + g}


def _zweier(d):
    if d["AB"] == d["AC"] == d["BC"]:
        return f"|A ∩ B| = |A ∩ C| = |B ∩ C| = {d['AB']}"
    return f"|A ∩ B| = {d['AB']},  |A ∩ C| = {d['AC']},  |B ∩ C| = {d['BC']}"


def _einser(d):
    return f"|A| = |B| = |C| = {d['A']}" if d["A"] == d["B"] == d["C"] else f"|A| = {d['A']},  |B| = {d['B']},  |C| = {d['C']}"


@gen("M5_sieb_einsetzen", 1)
def _(r):
    art = r.choice(["frei", "paare", "alle"])
    d = _drei_mengen(r, art)
    return zahl(f"Es gilt  {_einser(d)},\ndazu  {_zweier(d)}  und  |A ∩ B ∩ C| = {d['ABC']}.\nBestimme  |A ∪ B ∪ C| .", d["U"],
                f"Alles in die Siebformel einsetzen: {d['A']} + {d['B']} + {d['C']} − {d['AB']} − {d['AC']} − {d['BC']} + {d['ABC']} = {d['U']}.",
                daten={"art": art, "gesucht": "U", **d})


@gen("M5_sieb_umstellen", 2)
def _(r):
    art = r.choice(["schnitt2", "menge2", "dreier_gesucht", "paar_gesucht", "menge3"])
    if art in ("schnitt2", "menge2"):
        c = r.randint(1, 6)
        a, b = c + r.randint(1, 8), c + r.randint(1, 8)
        u = a + b - c
        d = {"art": art, "A": a, "B": b, "AB": c, "U": u}
        if art == "schnitt2":
            return zahl(f"Es gilt  |A| = {a},  |B| = {b}  und  |A ∪ B| = {u}. Bestimme  |A ∩ B| .", c,
                        f"Siebformel umstellen: |A ∩ B| = |A| + |B| − |A ∪ B| = {a} + {b} − {u} = {c}.", daten={**d, "gesucht": "AB"})
        return zahl(f"Es gilt  |A| = {a},  |A ∩ B| = {c}  und  |A ∪ B| = {u}. Bestimme  |B| .", b,
                    f"Siebformel umstellen: |B| = |A ∪ B| − |A| + |A ∩ B| = {u} − {a} + {c} = {b}.", daten={**d, "gesucht": "B"})
    d = _drei_mengen(r, art)
    s1, s2 = d["A"] + d["B"] + d["C"], d["AB"] + d["AC"] + d["BC"]
    if art == "dreier_gesucht":
        return zahl(f"Es gilt  {_einser(d)},\ndazu  {_zweier(d)}  und  |A ∪ B ∪ C| = {d['U']}.\nBestimme  |A ∩ B ∩ C| .", d["ABC"],
                    f"Einsetzen: {d['U']} = {s1} − {s2} + |A ∩ B ∩ C|. Umstellen: |A ∩ B ∩ C| = {d['U']} − {s1} + {s2} = {d['ABC']}.",
                    daten={"art": art, "gesucht": "ABC", **d})
    if art == "menge3":
        return zahl(f"Es gilt  |A| = {d['A']},  |B| = {d['B']},  {_zweier(d)},\ndazu  |A ∩ B ∩ C| = {d['ABC']}  und  |A ∪ B ∪ C| = {d['U']}.\n"
                    "Bestimme  |C| .", d["C"],
                    f"Einsetzen: {d['U']} = {d['A']} + {d['B']} + |C| − {s2} + {d['ABC']}. Nach |C| auflösen: |C| = {d['C']}.",
                    daten={"art": art, "gesucht": "C", **d})
    return zahl(f"Es gilt  {_einser(d)},\ndazu  |A ∩ B ∩ C| = {d['ABC']}  und  |A ∪ B ∪ C| = {d['U']}.\n"
                "Außerdem sind  |A ∩ B|,  |A ∩ C|  und  |B ∩ C|  gleich groß. Bestimme  |A ∩ B| .", d["AB"],
                f"Sei x = |A ∩ B|. Einsetzen: {d['U']} = {s1} − 3x + {d['ABC']}. Also 3x = {s2} und x = {d['AB']}.",
                daten={"art": art, "gesucht": "AB", **d})


# ---------------------------------------------------------------- Lücken aus dem Skript
@gen("M1_intervall", 1)
def _(r):
    a = r.randint(-3, 3)
    b = a + r.randint(2, 6)
    links, rechts = r.choice("[("), r.choice("])")
    iv = f"{links}{a}, {b}{rechts}"
    if r.random() < 0.6:
        x = r.choice([a, b, a, b, a + 1, b + 1, a - 1])
        drin = (a <= x if links == "[" else a < x) and (x <= b if rechts == "]" else x < b)
        return wf(f"Gilt  {x} ∈ {iv} ?   (Intervall in ℝ)", drin,
                  f"{iv} = {{x ∈ ℝ | {a} {'≤' if links == '[' else '<'} x {'≤' if rechts == ']' else '<'} {b}}}. "
                  "Eckige Klammer: Rand gehört dazu. Runde Klammer: Rand gehört nicht dazu.",
                  daten={"art": "element", "links": links, "rechts": rechts, "a": a, "b": b, "x": x, "iv": iv})
    n = sum(1 for x in range(a, b + 1) if (x > a or links == "[") and (x < b or rechts == "]"))
    return zahl(f"Wie viele ganze Zahlen liegen im Intervall  {iv} ?", n,
                f"Von {a} bis {b} sind es {b - a + 1} ganze Zahlen. Bei runder Klammer zählt der Rand nicht mit: {n}.",
                daten={"art": "anzahl", "links": links, "rechts": rechts, "a": a, "b": b, "iv": iv})


DISJUNKT = [("A \\ B", "B", True), ("A \\ B", "A ∩ B", True), ("A \\ B", "B \\ A", True), ("A ∩ B", "B \\ A", True),
            ("A ∪ B", "A ∩ B", False), ("A \\ B", "A", False), ("A ∪ B", "B \\ A", False), ("A ∩ B", "B", False)]


@gen("M2_disjunkt", 1)
def _(r):
    if r.random() < 0.4:
        x, y, ja = r.choice(DISJUNKT)
        return wf(f"Sind  {x}  und  {y}  für alle Mengen A und B disjunkt?", ja,
                  "Disjunkt heißt: kein gemeinsames Element. " + (f"Ein Element von {x} liegt nie in {y}." if ja else
                  "Gegenbeispiel: " + ("A = {1}, B = ∅" if (x, y) == ("A \\ B", "A") else "A = ∅, B = {1}" if (x, y) == ("A ∪ B", "B \\ A") else "A = B = {1}")
                  + ". Dann liegt 1 in beiden."), daten={"art": "allgemein", "x": x, "y": y})
    A = set(r.sample(range(1, 10), r.randint(2, 4)))
    B = set(r.sample(sorted(set(range(1, 10)) - A), r.randint(2, 4)))
    if r.random() < 0.5:
        B.add(r.choice(sorted(A)))
    return wf(f"A = {menge(A)},  B = {menge(B)}. Sind A und B disjunkt?", not A & B,
              f"Disjunkt heißt A ∩ B = ∅. Hier ist A ∩ B = {menge(A & B)}.", daten={"art": "konkret", "A": sorted(A), "B": sorted(B)})


M4_SITUATIONEN = [
    ("Ein Menü besteht aus einer von {0} Vorspeisen, einem von {1} Hauptgerichten und einem von {2} Desserts.", "Wie viele Menüs gibt es?"),
    ("Ein Droide hat einen von {0} Köpfen, einen von {1} Körpern und eine von {2} Antennen.", "Wie viele Droiden lassen sich bauen?"),
    ("Ein Outfit: eine von {0} Hosen und eins von {1} Shirts.", "Wie viele Outfits gibt es?"),
    ("Ein Code besteht aus einem von {0} Buchstaben und danach einer von {1} Ziffern.", "Wie viele Codes gibt es?"),
    ("Von A nach B führen {0} Wege, von B nach C {1} Wege.", "Wie viele Wege gibt es von A über B nach C?"),
    ("Ein Eisbecher: eine von {0} Sorten, eine von {1} Soßen und eins von {2} Toppings.", "Wie viele Eisbecher gibt es?")]


@gen("M4_alltag", 1)
def _(r):
    if r.random() < 0.3:
        n = r.randint(2, 7)
        return zahl(f"Wie viele binäre {n}-Tupel gibt es, also Tupel (b₁, …, b{str(n).translate(_TIEF)}) mit Einträgen aus {{0, 1}}?", 2 ** n,
                    f"Produktformel: |{{0, 1}}| · … · |{{0, 1}}| mit {n} Faktoren, also 2 hoch {n} = {2 ** n}.", daten={"zahlen": [2] * n, "n": n})
    satz, frage = r.choice(M4_SITUATIONEN)
    z = [r.randint(2, 6) for _ in range(3 if "{2}" in satz else 2)]
    return zahl(satz.format(*z) + "\n" + frage, math.prod(z),
                f"Produktformel: Die Wahlen sind unabhängig, also {' · '.join(map(str, z))} = {math.prod(z)}.", daten={"zahlen": z})


def _abschluss(R):
    S = set(R)
    while True:
        neu = {(a, d) for a, b in S for c, d in S if b == c} - S
        if not neu:
            return S
        S |= neu


@gen("R1_abschluss", 2)
def _(r):
    while True:
        R = set(r.sample([(a, b) for a in range(1, 5) for b in range(1, 5) if a != b], r.randint(2, 4)))
        S = _abschluss(R)
        if len(R) < len(S) <= 8:
            break
    rt = "{" + ", ".join(f"({a}, {b})" for a, b in sorted(R)) + "}"
    neu = ", ".join(f"({a}, {b})" for a, b in sorted(S - R))
    kopf = f"Auf M = {{1, 2, 3, 4}} sei  R = {rt}.\nR⁺ ist der transitive Abschluss von R. "
    erkl = f"Solange (a, b) und (b, c) drin sind, aber (a, c) fehlt: (a, c) ergänzen. Neu dazu: {neu}."
    d = {"R": sorted(R), "S": sorted(S)}
    if r.random() < 0.5:
        return zahl(kopf + "Wie viele Paare enthält R⁺?", len(S), erkl + f" Zusammen {len(S)} Paare.", daten={**d, "art": "anzahl"})
    fehlt = [(a, b) for a in range(1, 5) for b in range(1, 5) if (a, b) not in S]
    p = r.choice(sorted(S - R)) if r.random() < 0.5 else r.choice(fehlt)
    return wf(kopf + f"Gilt  ({p[0]}, {p[1]}) ∈ R⁺ ?", p in S, erkl, daten={**d, "art": "element", "p": p})


@gen("R2_umkehrfunktion", 2)
def _(r):
    a, b = r.randint(2, 6), r.choice([-5, -4, -3, -2, -1, 1, 2, 3, 4, 5])
    plus = lambda x: f"+ {x}" if x > 0 else f"− {-x}"
    f = f"f: ℝ → ℝ,  f(x) = {a}x {plus(b)}"
    weg = f"y = {a}x {plus(b)} nach x auflösen: x = (y {plus(-b)}) / {a}"
    if r.random() < 0.5:
        x = r.randint(-3, 6)
        y = a * x + b
        return zahl(f"Die Funktion  {f}  ist bijektiv. Bestimme  f⁻¹({y}) .", x, f"{weg}. Also f⁻¹({y}) = {x}. Probe: f({x}) = {y}.",
                    daten={"art": "wert", "a": a, "b": b, "y": y})
    t = {f"f⁻¹(x) = (x {plus(-b)}) / {a}": f"(x - ({b})) / {a}", f"f⁻¹(x) = (x {plus(b)}) / {a}": f"(x + ({b})) / {a}",
         f"f⁻¹(x) = {a}x {plus(-b)}": f"{a} * x - ({b})", f"f⁻¹(x) = x / {a} {plus(-b)}": f"x / {a} - ({b})"}
    texte = list(t)
    return mc(f"Was ist die Umkehrfunktion von  {f} ?", texte[0], texte[1:], r, weg + ". Dann x und y vertauschen.",
              daten={"art": "formel", "a": a, "b": b}, opt=t)


KISTEN = [("{n} Studis verteilen sich auf {k} Tutorien.", "in einem Tutorium"), ("{n} Bücher stehen in {k} Regalfächern.", "in einem Fach"),
          ("{n} Pakete liegen in {k} Wagen.", "in einem Wagen"), ("{n} Gäste sitzen an {k} Tischen.", "an einem Tisch"),
          ("{n} Droiden laden an {k} Ladestationen.", "an einer Station")]


@gen("B4_kisten", 1)
def _(r):
    k = r.randint(2, 6)
    if r.random() < 0.5:
        n = r.randint(k + 1, 4 * k)
        w = -(-n // k)
        satz, wo = r.choice(KISTEN)
        return zahl(satz.format(n=n, k=k) + f"\nWie viele sind dann auf jeden Fall irgendwo gemeinsam {wo}?  Gib die größte sichere Zahl an.", w,
                    f"Schubfachprinzip: Wären überall höchstens {w - 1}, dann wären es höchstens {k} · {w - 1} = {k * (w - 1)} < {n}. Also mindestens {w}.",
                    daten={"art": "fach", "n": n, "k": k})
    m = r.randint(2, 4)
    n = k * (m - 1) + 1
    was = r.choice(["Gummibärchen", "Murmeln", "Luftballons"])
    return zahl(f"In einer Kiste liegen sehr viele {was} in {k} Farben. Du ziehst, ohne hinzusehen.\nWie viele musst du mindestens ziehen, "
                f"damit sicher {m} dieselbe Farbe haben?", n,
                f"Im schlechtesten Fall hast du von jeder der {k} Farben erst {m - 1}: {k} · {m - 1} = {k * (m - 1)}. Eins mehr: {n}.",
                daten={"art": "ziehen", "n": n, "k": k, "m": m})


STARTWERTE = [("2ⁿ > n²", lambda n: 2 ** n > n * n, "2 ^ n > n ^ 2"), ("2ⁿ ≥ n²", lambda n: 2 ** n >= n * n, "2 ^ n ≥ n ^ 2"),
              ("2ⁿ > 2n + 1", lambda n: 2 ** n > 2 * n + 1, "2 ^ n > 2 * n + 1"), ("n² > 2n + 1", lambda n: n * n > 2 * n + 1, "n ^ 2 > 2 * n + 1"),
              ("n! > 2ⁿ", lambda n: math.factorial(n) > 2 ** n, "n.factorial > 2 ^ n"),
              ("n! > n²", lambda n: math.factorial(n) > n * n, "n.factorial > n ^ 2")] + [
              (f"2ⁿ > {k}n", lambda n, k=k: 2 ** n > k * n, f"2 ^ n > {k} * n") for k in (3, 4, 5, 6, 10)] + [
              (f"n² ≥ n + {k}", lambda n, k=k: n * n >= n + k, f"n ^ 2 ≥ n + {k}") for k in (2, 5, 6, 10, 12)]


@gen("B5_startwert", 2)
def _(r):
    t, f, lean = r.choice(STARTWERTE)
    w = max([0] + [n for n in range(1, 31) if not f(n)]) + 1
    return zahl(f"Die Aussage  {t}  soll mit vollständiger Induktion für alle natürlichen Zahlen n ≥ n₀ gezeigt werden.\n"
                "Welches ist der kleinste Startwert n₀, für den das klappt?", w,
                f"Kleine Werte einsetzen: Für n = {w - 1} ist die Aussage falsch, ab n = {w} stimmt sie. Die Induktionsbasis ist also n = {w}.",
                daten={"text": t, "lean": lean})


@gen("G4_adjazenz", 1)
def _(r):
    n = r.randint(3, 5)
    E = _zufallsgraph(r, n, 0.5, False)
    M = [[int((min(i, j), max(i, j)) in E) for j in range(1, n + 1)] for i in range(1, n + 1)]
    zeilen = ["|    " + " ".join(str(j) for j in range(1, n + 1))] + [f"|  {i} " + " ".join(map(str, z)) for i, z in enumerate(M, 1)]
    kopf = f"Adjazenzmatrix eines ungerichteten Graphen mit V = {{1, …, {n}}}:\n" + "\n".join(zeilen) + "\n"
    art = r.choice(["grad", "kanten", "kante"])
    d = {"art": art, "M": M, "zeilen": zeilen}
    if art == "grad":
        i = r.randint(1, n)
        return zahl(kopf + f"Welchen Grad hat Knoten {i}?", sum(M[i - 1]), f"Zeile {i} aufsummieren: {' + '.join(map(str, M[i - 1]))} = {sum(M[i - 1])}.",
                    daten={**d, "i": i})
    if art == "kanten":
        return zahl(kopf + "Wie viele Kanten hat der Graph?", len(E),
                    f"In der Matrix stehen {2 * len(E)} Einsen. Jede Kante steht doppelt darin, also {2 * len(E)} / 2 = {len(E)}.", daten=d)
    i, j = sorted(r.sample(range(1, n + 1), 2))
    return wf(kopf + f"Gilt  {{{i}, {j}}} ∈ E ?", M[i - 1][j - 1], f"In Zeile {i}, Spalte {j} steht {M[i - 1][j - 1]}. 1 heißt Kante, 0 heißt keine Kante.",
              daten={**d, "i": i, "j": j})


@gen("G4_komplement", 2)
def _(r):
    n = r.randint(4, 6)
    E = _zufallsgraph(r, n, 0.45)
    alle = n * (n - 1) // 2
    return mit_graph(n, E, zahl(f"Graph G mit  {_kanten_text(n, E)}.\nWie viele Kanten hat der Komplementgraph von G?", alle - len(E),
                                f"Im Komplementgraphen sind genau die fehlenden Kanten. Möglich sind {n} · {n - 1} / 2 = {alle}, "
                                f"davon hat G schon {len(E)}: {alle} − {len(E)} = {alle - len(E)}.", daten={}))


def _farbenzahl(n, E):
    for k in range(1, n + 1):
        for f in itertools.product(range(k), repeat=n):
            if all(f[a - 1] != f[b - 1] for a, b in E):
                return k, f


@gen("G2_farben", 2)
def _(r):
    n = r.randint(4, 6)
    E = _zufallsgraph(r, n, r.choice([0.35, 0.5, 0.65]))
    k, f = _farbenzahl(n, E)
    klassen = ", ".join("{" + ", ".join(str(v + 1) for v in range(n) if f[v] == c) + "}" for c in range(k))
    grund = {1: "", 2: "Mit einer Farbe geht es nicht, denn es gibt eine Kante.", 3: "Zwei Farben reichen nicht, denn G ist nicht bipartit."}.get(
        k, f"Mit {k - 1} Farben findet man keine Färbung.")
    return mit_graph(n, E, zahl(f"Graph G mit  {_kanten_text(n, E)}.\nWie viele Farben braucht man mindestens, um die Knoten so zu färben, "
                                "dass benachbarte Knoten verschiedene Farben haben?", k,
                                f"{k} Farben reichen, gleich gefärbt sind z. B. {klassen}. {grund}", daten={}))


def _isomorph(n, E, F):
    for p in itertools.permutations(range(1, n + 1)):
        if {tuple(sorted((p[a - 1], p[b - 1]))) for a, b in E} == set(F):
            return p


@gen("G5_isomorph", 2)
def _(r):
    n = r.choice([4, 4, 5])
    ja = r.random() < 0.5
    grade = lambda X: sorted((_grad(X, v) for v in range(1, n + 1)), reverse=True)
    while True:
        E = _zufallsgraph(r, n, 0.5)
        if ja:
            q = list(range(1, n + 1))
            r.shuffle(q)
            F = {tuple(sorted((q[a - 1], q[b - 1]))) for a, b in E}
        else:
            F = _zufallsgraph(r, n, 0.5)
        if len(E) == len(F) and (ja and len(E) < n * (n - 1) // 2 or not ja and grade(E) != grade(F)):
            break
    b = "ABCDE"[:n]
    kt = "{" + ", ".join(f"{{{b[x - 1]}, {b[y - 1]}}}" for x, y in sorted(F)) + "}"
    if ja:
        p = _isomorph(n, E, F)
        erkl = "Umbenennen genügt: " + ", ".join(f"{i} ↦ {b[p[i - 1] - 1]}" for i in range(1, n + 1)) + "."
    else:
        erkl = (f"Isomorphe Graphen haben dieselben Grade. Hier: {', '.join(map(str, grade(E)))} bei G und {', '.join(map(str, grade(F)))} bei H.")
    a = mit_graph(n, E, wf(f"Graph G mit  {_kanten_text(n, E)}.\nGraph H mit  V = {{{', '.join(b)}}},  E = {kt}.\nSind G und H isomorph?", ja, erkl,
                           daten={"F": sorted(F), "text": kt}))
    a["graph2"] = (n, sorted(F), b)                      # beide Graphen werden gezeichnet
    return a


# ---------------------------------------------------------------- Logik: Wahrheitstabelle selbst ausfüllen
def teilformeln(f, out=None):
    """Nicht-atomare Teilformeln von innen nach außen (wie die Spalten einer Klausur-Wahrheitstabelle)."""
    out = [] if out is None else out
    if f[0] == "var":
        return out
    for t in f[1:]:
        teilformeln(t, out)
    if f not in out:
        out.append(f)
    return out


@gen("L1_tabelle", 2)
def _(r):
    vs = r.choice([["A", "B"], ["D", "E"], ["P", "Q"]])
    while True:
        f = zufallsformel(r, vs, 3)
        sp = teilformeln(f)
        if 2 <= len(sp) <= 4 and variablen(f) == sorted(vs):
            break
    zeilen = [{vs[0]: a, vs[1]: b} for a in (False, True) for b in (False, True)]
    return {"typ": "tabelle", "frage": f"Fülle die Wahrheitstabelle für  F := {text(f)}  aus.",
            "vars": vs, "zeilen": [[z[v] for v in vs] for z in zeilen],
            "spalten": [text(t) for t in sp], "werte": [[wert(t, z) for z in zeilen] for t in sp],
            "loesung": "ok", "daten": {"formel": f, "spalten": sp},
            "erklaerung": "Spalte für Spalte von innen nach außen: erst die kleinen Teilformeln, dann die großen."}


# ---------------------------------------------------------------- Logik: Wer war's? (Skript: Modelle suchen)
LEUTE = ["Kim", "Lea", "Ben", "Mia", "Elif", "Robin", "Alex", "Kofi", "Mei"]
FAELLE = [("LEMMA ist plötzlich bunt. Wer hat LEMMA angemalt?", "hat LEMMA angemalt"), ("LEMMA quietscht nicht mehr. Wer hat LEMMA geölt?", "hat LEMMA geölt"),
          ("Vor dem Hörsaal steht Kuchen. Wer hat ihn gebacken?", "hat den Kuchen gebacken"),
          ("Die Tafel ist voller Herzchen. Wer hat sie gemalt?", "hat die Herzchen gemalt"),
          ("LEMMA hat eine neue Mütze. Wer hat sie gestrickt?", "hat die Mütze gestrickt"),
          ("Überraschungsparty! Wer hat sie geplant?", "hat die Party geplant"), ("Auf dem Terminal stehen frische Blumen. Wer hat sie gebracht?", "hat die Blumen gebracht")]


def _stimmt(aussage, wer):
    """Aussage (Sprecher, Person, war_es) verträgt sich damit, dass es wer war: Wer es nicht war, sagt die Wahrheit."""
    sprecher, person, war_es = aussage
    return sprecher == wer or (person == wer) == war_es


def _fall(r):
    while True:
        drei = r.sample(LEUTE, 3)
        if len({x[0] for x in drei}) < 3:                # verschiedene Anfangsbuchstaben: werden zu Variablen
            continue
        aussagen = []
        for s in r.sample(range(3), 2):
            aussagen.append((s, r.choice([x for x in range(3) if x != s]), r.random() < 0.35))
        moeglich = [w for w in range(3) if all(_stimmt(a, w) for a in aussagen)]
        if len(moeglich) == 1:
            return drei, aussagen, moeglich[0]


def _sagt(drei, a):
    return f"{drei[a[0]]}: „{drei[a[1]]} war es{'' if a[2] else ' nicht'}.“"


def _widerlegt(drei, aussagen, w):
    """Warum war es w nicht? Nennt die Aussage, die dann gelogen wäre."""
    a = next(a for a in aussagen if not _stimmt(a, w))
    return f"Wäre es {drei[w]} gewesen, hätte {drei[a[0]]} gelogen. Das geht nicht."


@gen("L4_detektiv", 1)
def _(r):
    drei, aussagen, w = _fall(r)
    frage, _tat = r.choice(FAELLE)
    a = mc(frage + "\nGenau eine Person war es. Wer es nicht war, sagt immer die Wahrheit.\n" + "\n".join(_sagt(drei, x) for x in aussagen),
           drei[w], [x for x in drei if x != drei[w]], r,
           " ".join(_widerlegt(drei, aussagen, x) for x in range(3) if x != w) + f" Also war es {drei[w]}.",
           daten={"drei": drei, "aussagen": aussagen}, opt={x: i for i, x in enumerate(drei)})
    a["leute"] = [x.lower() for x in drei]
    return a


@gen("L4_detektiv_schritte", 2)
def _(r):
    """Wie L4_detektiv, aber geführt: erst übersetzen, dann eine Person verdächtigen, dann antworten."""
    drei, aussagen, w = _fall(r)
    frage, tat = r.choice(FAELLE)
    v = [x[0] for x in drei]
    s, p, war_es = aussagen[0]
    S, P = v[s], v[p]
    f = lambda a, b, n1=True, n2=not war_es: f"{'¬' if n1 else ''}{a} → {'¬' if n2 else ''}{b}"
    schritt1 = mc(f"Schritt 1: {', '.join(v[:2])} und {v[2]} heißen: {', '.join(drei[:2])} bzw. {drei[2]} {tat}.\nAls Formel: Wenn es {drei[s]} nicht war, "
                  f"dann stimmt, was {drei[s]} sagt:\n{_sagt(drei, aussagen[0])}",
                  f(S, P), [f(S, P, n2=war_es), f(S, P, n1=False)], r, f"{drei[s]} sagt nur dann sicher die Wahrheit, wenn {S} falsch ist: {f(S, P)}.")
    x = r.choice([i for i in range(3) if i != w])
    luege = [a for a in aussagen if not _stimmt(a, x)]
    richtig = "nein, " + " und ".join(drei[a[0]] for a in luege) + (" hätte gelogen" if len(luege) == 1 else " hätten gelogen")
    andere = ["ja, das passt zu allen Aussagen"] + [f"nein, {drei[i]} hätte gelogen" for i in range(3) if i != x and [a[0] for a in luege] != [i]]
    schritt2 = mc(f"Schritt 2: Angenommen, es war {drei[x]}. Passt das?\n" + "\n".join(_sagt(drei, a) for a in aussagen), richtig, andere, r,
                  _widerlegt(drei, aussagen, x))
    a = mc("Schritt 3: " + frage + "\nGenau eine Person war es. Wer es nicht war, sagt immer die Wahrheit.\n"
           + "\n".join(_sagt(drei, y) for y in aussagen) + f"\n{drei[x]} war es nicht. Wer war es?", drei[w], [y for y in drei if y != drei[w]], r,
           " ".join(_widerlegt(drei, aussagen, y) for y in range(3) if y != w) + f" Die einzige Belegung ist also {v[w]} = w, der Rest f.",
           daten={"drei": drei, "aussagen": aussagen}, opt={y: i for i, y in enumerate(drei)})
    a["leute"] = [y.lower() for y in drei]
    a["vorab"] = [schritt1, schritt2]
    return a


# ---------------------------------------------------------------- Logik: Schaltungen nachbauen (Skript: Schaltungsentwurf)
def schaltung_formel(plan, plaetze):
    """Plan mit belegten Plätzen → Formel. plan: ("ein", Platz, Variable) oder ("gatter", Platz, links, rechts);
    plaetze[i]: an Eingängen "" oder "not", an Gattern "and", "or" oder None (leer → None)."""
    if plan[0] == "ein":
        v = ("var", plan[2])
        return ("not", v) if plaetze[plan[1]] == "not" else v
    x, y = schaltung_formel(plan[2], plaetze), schaltung_formel(plan[3], plaetze)
    return (plaetze[plan[1]], x, y) if x and y and plaetze[plan[1]] else None


def _schaltung(r, plan, n_ein, n_gatter, nicht):
    soll = ["not" if i in r.sample(range(n_ein), nicht) else "" for i in range(n_ein)]
    while True:
        tore = [r.choice(["and", "or"]) for _ in range(n_gatter)]
        if n_gatter == 1 or len(set(tore)) > 1:
            break
    soll += tore
    f = schaltung_formel(plan, soll)
    return {"typ": "schaltung", "frage": f"Baue die Schaltung für  F := {text(f)} .", "plan": plan, "soll": soll, "vars": variablen(f), "formel": f,
            "loesung": "ok", "daten": {"formel": f},
            "erklaerung": "Das äußerste ∧ oder ∨ der Formel ist das letzte Gatter vor der Lampe. Ein ¬ direkt vor einer Variablen sitzt an ihrem Eingang."}


@gen("L4_gatter", 1)
def _(r):
    a, b = r.choice([("A", "B"), ("B", "C"), ("A", "C")])
    return _schaltung(r, ("gatter", 2, ("ein", 0, a), ("ein", 1, b)), 2, 1, r.choice([0, 1, 1, 2]))


@gen("L4_schaltung", 2)
def _(r):
    if r.random() < 0.6:
        innen = ("gatter", 3, ("ein", 0, "A"), ("ein", 1, "B"))
        return _schaltung(r, ("gatter", 4, innen, ("ein", 2, "C")), 3, 2, r.choice([0, 1, 1, 2]))
    x, y = r.choice([("A", "C"), ("B", "C")])
    return _schaltung(r, ("gatter", 6, ("gatter", 4, ("ein", 0, "A"), ("ein", 1, "B")), ("gatter", 5, ("ein", 2, x), ("ein", 3, y))), 4, 3, r.choice([0, 1, 1]))


if __name__ == "__main__":
    r = random.Random(1)
    for gid in GEN:
        for i in range(400):
            a = erzeuge(gid, r)
            assert a["typ"] in ("mc", "wf", "zahl", "tabelle", "belegung", "ordnen", "venn", "schaltung"), gid
            if a["typ"] == "mc":
                assert 2 <= len(a["optionen"]) <= 4 and len(set(a["optionen"])) == len(a["optionen"]), (gid, a)
                assert 0 <= a["loesung"] < len(a["optionen"])
    print(f"{len(GEN)} Generatoren, je 400 Aufgaben geprüft")
