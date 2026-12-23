"""Übersetzt Spielaufgaben in Lean-Sätze (benutzt von lean_pruefen.py).

PRUEFER[gid](a) liefert zu einer erzeugten Aufgabe Paare (Aussage, Beweis). Die Aussagen entstehen aus den Angaben
der Aufgabe (a["daten"], a["graph"], …), nur die Behauptung „das ist die Lösung“ kommt aus a["loesung"]. Stimmt sie
nicht, ist die Aussage falsch und Lean lehnt ab. Auswahlaufgaben: Die Lösung trifft zu UND jede andere Option nicht.
NICHT_GEPRUEFT nennt die übrigen Typen mit Grund. Jeder Typ aus aufgaben.GEN steht in genau einer der beiden Listen.
"""
import math
import re

import aufgaben as A

DEC = "by decide +kernel"
PRUEFER = {}
# Sätze mit allgemeiner Aussage (für alle Mengen, Zahlen, Prädikate, Graphen …), nicht nur ein ausgerechneter endlicher Fall
ALLGEMEIN = set("""B3_teiler B3_reste B4_schubfach B5_formel L3_vollstaendig L5_verteilen L5_negation M1_schreibweise M3_gesetz M3_logik
M4_potenz_produkt M5_sieb M5_sieb_alltag R2_beispiel R3_abzaehlbar R5_paar_eigenschaft R6_klasse A2_ist_gruppe A2_welche_gruppe
A2_axiom_verletzt A2_neutral_inverses G4_gradfolge""".split())
# Typen mit wenigen verschiedenen Aufgaben: Hier werden alle Varianten geprüft, nicht nur eine Stichprobe
WENIGE = set("""B1_kontraposition L3_anzahl L5_negation L1_zeilen M1_potenzmenge_klein L0_junktor_zeile L1_implikation B1_gegenbeispiel
R3_abzaehlbar B5_wert M5_potenzmenge A6_zn_stern M3_gesetz L2_tautologie_gesetz A2_axiom_verletzt L0_junktor G4_vollstaendig B6_fib
L4_folgerung L5_verteilen G1_teilerfremd R1_anzahl L2_vereinfachen A2_ist_gruppe M3_logik R6_klasse M1_schreibweise A3_koerper
R2_beispiel G4_kreis R1_klassen B4_schubfach A6_inverses_mult A2_gruppe A1_eigenschaft M5_sieb_zahlen R5_paar_eigenschaft A4_potenz
M1_beschreiben M5_binom B6_rekursion A1_neutral B3_teiler""".split())


class NichtPruefbar(Exception):
    """Einzelne Aufgabe eines geprüften Typs, die nicht formalisiert ist (wird in der Ausgabe ausgewiesen)."""


class Abweichung(Exception):
    """Die strukturierten Daten passen nicht zum angezeigten Text, oder eine Aussage ist hier unbekannt."""


NICHT_GEPRUEFT = {
    **{g: "Begriffsfrage: Name und umgangssprachliche Beschreibung" for g in
       ("L0_sprech", "M1_sprech", "R1_sprech", "B1_sprech", "G1_sprech", "A1_sprech")},
    "L0_aussage": "Sprachfrage: Ist ein deutscher Satz eine Aussage?",
    "L0_begriff": "Definitionsfrage in Worten",
    "L1_satz_formel": "Übersetzung deutscher Satz → Formel ist nicht formal (Zusatzprüfung: falsche Formeln sind nicht äquivalent)",
    "L1_formel_satz": "Übersetzung Formel → deutscher Satz ist nicht formal (Zusatzprüfung: falsche Sätze haben nicht äquivalente Formeln)",
    "B2_luecke": "Lücke in einem Beweistext",
    "B2_beweisart": "Frage nach dem Vorgehen einer Beweisart",
    "B5_beweis": "Bewertet wird ein Beweistext, nicht die Aussage (Zusatzprüfung: Wahrheit der Behauptungen)",
    "B5_schritt": "Begriffsfrage zum Aufbau der Induktion",
    "B5_ordnen": "Reihenfolge von Beweisschritten (Zusatzprüfung: Wahrheit der Behauptungen)",
    "B2_ordnen": "Reihenfolge von Beweisschritten",
    "A2_axiom_formel": "Definitionsfrage: Name und Wortlaut eines Axioms",
    "A7_koerper_begriff": "Begriffsfragen in Worten",
    "G3_modell": "Modellierung eines Alltagstextes",
}


def pruefer(*gids):
    def deko(f):
        for g in gids:
            assert g not in PRUEFER, g
            PRUEFER[g] = f
        return f
    return deko


# ---------------------------------------------------------------- Bausteine
def steht(a, *texte):
    """Die Daten, mit denen Lean rechnet, sind genau die, die im Spiel angezeigt werden."""
    for t in texte:
        if A.tiefstellen(t) not in a["frage"]:
            raise Abweichung(f"{a['gen']}: „{t}“ steht nicht in der Frage: {a['frage']}")


def menge(xs, typ="ℕ"):
    xs = list(xs)
    return f"({{{', '.join(map(str, xs))}}} : Finset {typ})" if xs else f"(∅ : Finset {typ})"


def paar(p):
    return f"({p[0]}, {p[1]})"


def paare(R, typ="ℕ × ℕ"):
    return menge([paar(p) for p in sorted(R)], f"({typ})")


def rel(R, typ="ℕ × ℕ"):
    return f"({paare(R, typ)} : Set ({typ}))"


def jede(a, P, ja=DEC, nein=DEC):
    """Auswahlaufgabe: P(Option) gilt für die Lösung und für keine andere Option. ja/nein: Beweis oder Funktion Option → Beweis."""
    out = []
    for i, o in enumerate(a["daten"]["opt"]):
        richtig = i == a["loesung"]
        b = ja if richtig else nein
        out.append((P(o) if richtig else f"¬ ({P(o)})", b(o) if callable(b) else b))
    return out


def wahr(a, P, ja=DEC, nein=DEC):
    return [(P, ja) if a["loesung"] else (f"¬ ({P})", nein)]


def ist(a, term, beweis=DEC):
    return [(f"{term} = {a['loesung']}", beweis)]


def eindeutig(a, bereich, P):
    """Die Lösung liegt im Bereich und ist dort das einzige y mit P(y)."""
    w = a["loesung"]
    return [(f"{w} ∈ {bereich} ∧ ∀ y ∈ {bereich}, ({P}) ↔ y = {w}", DEC)]


REL_LEAN = {"<": "<", "≤": "≤", ">": ">", "≥": "≥", "=": "=", "≠": "≠", "∧": "∧", "∨": "∨", "+": "+", "·": "*"}


def ausdruck(f, D=None, var=None):
    """Arithmetische Aussage (Tupel) in Lean; Quantoren laufen über die Menge D."""
    g = lambda x: ausdruck(x, D, var)
    if not isinstance(f, tuple):
        return (var or {}).get(f, str(f))
    o = f[0]
    if o in "∀∃":
        return f"({o} {f[1]} ∈ {D}, {g(f[2])})"
    if o == "¬":
        return f"(¬ {g(f[1])})"
    if o == "teilbar":
        return f"({f[2]} ∣ {g(f[1])})"
    if o == "teilt":
        return f"({g(f[1])} ∣ {g(f[2])})"
    if o == "quadrat":
        return f"(IsSquare {g(f[1])})"
    return f"({g(f[1])} {REL_LEAN[o]} {g(f[2])})"


# ---------------------------------------------------------------- Logik
KONSTR = {"and": ".und", "or": ".oder", "imp": ".impl", "eq": ".aequiv"}
B2 = {True: "true", False: "false"}


def fterm(f, vs):
    if f[0] == "var":
        return f"(.var {vs.index(f[1])})"
    if f[0] == "not":
        return f"(.neg {fterm(f[1], vs)})"
    return f"({KONSTR[f[0]]} {fterm(f[1], vs)} {fterm(f[2], vs)})"


def formel(f, vs):
    return f"({fterm(f, vs)} : Formel (Fin {len(vs)}))"


def bel(werte):
    return "![" + ", ".join(B2[bool(w)] for w in werte) + "]"


@pruefer("L1_auswerten", "L0_junktor", "L0_junktor_zeile", "L1_implikation", "L1_modelle")
def _(a):
    f, b = a["daten"]["formel"], a["daten"].get("belegung")
    vs = A.variablen(f)
    steht(a, A.text(f))
    if b is None:
        return ist(a, f"modelle {formel(f, vs)}")
    steht(a, *(f"{v} = {A.WF(b[v])}" if "Belegung" in a["frage"] else f"{v} ist {A.WF(b[v])}" for v in vs))
    return [(f"wert {bel(b[v] for v in vs)} {formel(f, vs)} = {B2[a['loesung']]}", DEC)]


@pruefer("L1_belegung")
def _(a):
    f, vs = a["daten"]["formel"], a["vars"]
    steht(a, A.text(f), "wahr ist" if a["daten"]["ziel"] else "falsch ist")
    g = menge([bel(z) for z in a["gueltig"]], f"(Fin {len(vs)} → Bool)")
    return [(f"∀ B : Fin {len(vs)} → Bool, wert B {formel(f, vs)} = {B2[a['daten']['ziel']]} ↔ B ∈ {g}", DEC),
            (f"({bel(a['loesung'])} : Fin {len(vs)} → Bool) ∈ {g}", DEC)]


@pruefer("L4_detektiv", "L4_detektiv_schritte")
def _(a):
    d = a["daten"]
    steht(a, *(A._sagt(d["drei"], x) for x in d["aussagen"]))
    hinweise = " ∧ ".join(f"(c ≠ {s} → c {'=' if war_es else '≠'} {p})" for s, p, war_es in d["aussagen"])
    return jede(a, lambda o: f"∀ c : Fin 3, ({hinweise}) ↔ c = {o}")


@pruefer("L4_gatter", "L4_schaltung")
def _(a):
    f, vs = a["daten"]["formel"], a["vars"]
    steht(a, A.text(f))
    return [(f"∀ B : Fin {len(vs)} → Bool, wert B {formel(f, vs)} = wert B {formel(A.schaltung_formel(a['plan'], a['soll']), vs)}", DEC)]


@pruefer("L1_tabelle")
def _(a):
    f, vs = a["daten"]["formel"], a["vars"]
    steht(a, A.text(f))
    if [A.text(t) for t in a["daten"]["spalten"]] != a["spalten"]:
        raise Abweichung(a["frage"])
    z = ", ".join(bel(b) for b in a["zeilen"])
    return [(f"([{z}] : List (Fin {len(vs)} → Bool)).map (fun B => wert B {formel(t, vs)}) = [{', '.join(B2[w] for w in sp)}]", DEC)
            for t, sp in zip(a["daten"]["spalten"], a["werte"])]


@pruefer("L0_quantor", "L5_quantoren")
def _(a):
    steht(a, f"D = {A.menge(a['daten']['D'])}")
    return wahr(a, ausdruck(a["daten"]["formel"], menge(a["daten"]["D"])))


@pruefer("L1_zeilen")
def _(a):
    n = a["daten"]["n"]
    return [(f"Fintype.card (Belegung (Fin {n})) = {a['loesung']}", f"(Fintype.card_fun).trans ({DEC})")]


@pruefer("L3_anzahl")
def _(a):
    n = a["daten"]["n"]
    steht(a, f"{n}-stellige")
    return [(f"Fintype.card ((Fin {n} → Bool) → Bool) = {a['loesung']}",
             f"(Fintype.card_fun).trans ((congrArg (_ ^ ·) Fintype.card_fun).trans ({DEC}))")]


@pruefer("L2_gesetze", "L2_vereinfachen", "L3_ausdruecken")
def _(a):
    f = a["daten"].get("formel") or a["daten"]["ziel"]
    steht(a, A.text(f))
    vs = A.variablen(f, *a["daten"]["opt"])
    out = jede(a, lambda o: f"Aequivalent {formel(f, vs)} {formel(o, vs)}")
    if "ziel" in a["daten"]:                             # „nur mit ¬ und dem anderen Junktor“
        nur = "nurNegOder" if f[0] == "and" else "nurNegUnd"
        out.append((f"{nur} {formel(a['daten']['opt'][a['loesung']], vs)}", f"by simp [{nur}]"))
    return out


@pruefer("L2_tautologie_gesetz")
def _(a):
    f, g = a["daten"]["links"], a["daten"]["rechts"]
    steht(a, f"{A.text(f)}  ≡  {A.text(g)}")
    vs = A.variablen(f, g)
    return wahr(a, f"Aequivalent {formel(f, vs)} {formel(g, vs)}")


@pruefer("L4_klasse")
def _(a):
    f = a["daten"]["formel"]
    steht(a, A.text(f))
    F = formel(f, A.variablen(f))
    if a["optionen"] != ["Tautologie", "erfüllbar, aber keine Tautologie", "unerfüllbar"]:
        raise Abweichung(f"L4_klasse: unbekannte Klassen {a['optionen']}")
    P = [f"Tautologie {F}", f"Erfuellbar {F} ∧ ¬ Tautologie {F}", f"¬ Erfuellbar {F}"]
    return jede(dict(a, daten={"opt": P}), lambda o: o)


@pruefer("L4_folgerung")
def _(a):
    f = a["daten"]["formel"]
    steht(a, A.text(f))
    return wahr(a, f"Tautologie {formel(f, A.variablen(f))}")


JUNKTOR = {"¬": ("U", "jNicht"), "∧": ("Z", "jUnd"), "∨": ("Z", "jOder"), "→": ("Z", "jImpl"), "↔": ("Z", "jAequiv"),
           "NAND": ("Z", "jNand"), "NOR": ("Z", "jNor"), "0": ("K", "false")}
VOLL_BEWEIS = {("¬", "∧"): "voll_nicht_und", ("¬", "∨"): "voll_nicht_oder", ("¬", "→"): "voll_nicht_impl", ("NAND",): "voll_nand",
               ("NOR",): "voll_nor", ("→", "0"): "voll_impl_falsch"}


@pruefer("L3_vollstaendig")
def _(a):
    steht(a, "ist funktional" if a["daten"]["gesucht"] else "ist NICHT funktional")

    def P(o):
        t = {"K": [], "U": [], "Z": []}
        for j in o:
            t[JUNKTOR[j][0]].append(JUNKTOR[j][1])
        s = "Vollstaendig " + " ".join("{" + ", ".join(t[k]) + "}" if t[k] else "∅" for k in "KUZ")
        return s if a["daten"]["gesucht"] else f"¬ ({s})"

    def voll(o):
        return VOLL_BEWEIS.get(tuple(o), DEC)

    def nicht(o):
        if set(o) == {"¬", "↔"}:
            return "nicht_voll_nicht_aequiv"
        return "nicht_voll_wahr (by simp) (by simp) (by simp [jNicht, jUnd, jOder, jImpl, jAequiv, jNand, jNor, semNeg, semUnd, semOder, semImpl, semAequiv])"
    if a["daten"]["gesucht"]:
        return jede(a, P, voll, nicht)
    return jede(a, P, nicht, lambda o: f"not_not_intro {voll(o)}")


def _verteilt(s, P, Q, ab=""):
    art, q, j = s
    if art == "innen":
        return f"({q} x{ab}, {P} {j} {Q})"
    return f"(({q} x{ab}, {P}) {j} ({q} x{ab}, {Q}))"


@pruefer("L5_verteilen")
def _(a):
    d = a["daten"]
    if "P" in d:                                         # P: gerade, Q: ungerade auf ℕ = {1, 2, …}
        steht(a, "P(x): x ist gerade,  Q(x): x ist ungerade", "ℕ")
        f1, f2 = "absurd (h 1 (by decide)) (by decide)", "absurd (h 2 (by decide)) (by decide)"
        ja = {("innen", "∀", "∨"): "fun x _ => em _",
              ("aussen", "∃", "∧"): "⟨⟨2, by decide, by decide⟩, ⟨1, by decide, by decide⟩⟩"}
        nein = {("aussen", "∀", "∨"): f"fun h => h.elim (fun h => {f1}) (fun h => {f2})",
                ("innen", "∃", "∧"): "fun ⟨_, _, h, k⟩ => k h",
                ("aussen", "∀", "∧"): "fun h => absurd (h.1 1 (by decide)) (by decide)",
                ("innen", "∀", "∧"): "fun h => absurd (h 1 (by decide)).1 (by decide)"}
        return jede(a, lambda o: _verteilt(o, "(2 ∣ x)", "(¬ 2 ∣ x)", " ≥ 1"), lambda o: ja.get(o, DEC), lambda o: nein.get(o, DEC))
    gilt = ("fun α P Q => by first | exact forall_and | exact forall_and.symm | exact exists_or | exact exists_or.symm")

    def satz(l, r_, ja):
        if ja:
            return (f"∀ (α : Type) (P Q : α → Prop), ({_verteilt(l, 'P x', 'Q x')} ↔ {_verteilt(r_, 'P x', 'Q x')})", gilt)
        p = [_verteilt(s, "(P x = true)", "(Q x = true)") for s in (l, r_)]
        return f"¬ ∀ P Q : Fin 2 → Bool, ({p[0]} ↔ {p[1]})", DEC
    if "links" in d:
        return [satz(d["links"], d["rechts"], a["loesung"])]
    return [satz(d["formel"], o, i == a["loesung"]) for i, o in enumerate(d["opt"])]


@pruefer("L5_negation")
def _(a):
    q1, q2 = a["daten"]["formel"]
    out = []
    for i, (a1, a2, neg) in enumerate(a["daten"]["opt"]):
        s = lambda P: f"(¬ ({q1} x, {q2} y, {P})) ↔ ({a1} x, {a2} y, {'¬ ' if neg else ''}{P})"
        out.append((f"∀ (α : Type) (P : α → α → Prop), ({s('P x y')})", "fun α P => by simp only [not_forall, not_exists]")
                   if i == a["loesung"] else (f"¬ ∀ P : Fin 2 → Fin 2 → Bool, ({s('(P x y = true)')})", DEC))
    return out


# ---------------------------------------------------------------- Mengen
OP_LEAN = {"∪": "∪", "∩": "∩", "\\": "\\"}


def mausdruck(b, namen, U):
    if isinstance(b, str):
        return namen[b]
    if b[0] == "komp":
        return f"({U} \\ {mausdruck(b[1], namen, U)})"
    return f"({mausdruck(b[1], namen, U)} {OP_LEAN[b[0]]} {mausdruck(b[2], namen, U)})"


@pruefer("M1_beschreiben")
def _(a):
    n = a["daten"]["n"]
    steht(a, f"{{1, …, {n}}}")
    return ist(a, f"((Finset.Icc 1 {n}).filter (fun x => {ausdruck(a['daten']['praedikat'])})).card")


@pruefer("M1_element")
def _(a):
    d = a["daten"]
    E = "ℕ ⊕ Finset ℕ"                                  # Elemente: Zahlen oder Mengen von Zahlen
    M, l = d["A"], d["A"] if d["links"] == "A" else d["links"]
    steht(a, f"A = {A.menge(M)}")
    if d["zeichen"] == "⊆":
        return wahr(a, f"{menge(l)} ⊆ {menge(M)}")
    x = f"(.inl {l} : {E})" if isinstance(l, int) else f"(.inr {menge(l)} : {E})"
    return wahr(a, f"{x} ∈ {menge([f'.inl {m}' for m in M], f'({E})')}")


HF = ["ℕ", "(ℕ ⊕ Finset ℕ)", "(ℕ ⊕ Finset (ℕ ⊕ Finset ℕ))"]


def _hf(m, stufe=2):
    """Verschachtelte Menge aus Zahlen und Mengen; Elemente sind entweder eine Zahl (.inl) oder eine Menge (.inr)."""
    if stufe == 0:
        return menge(m)
    return menge([f".inl {x}" if isinstance(x, int) else f".inr {_hf(x, stufe - 1)}" for x in m], HF[stufe])


@pruefer("M1_potenzmenge_klein")
def _(a):
    f = lambda m: f"{f(m[1])}.powerset" if isinstance(m, tuple) else _hf(m)
    return ist(a, f"{f(a['daten']['menge'])}.card", "by first | decide +kernel | simp [Finset.pair_comm]")


def _AB(a, namen="AB"):
    steht(a, *(f"{n} = {A.menge(a['daten'][n])}" for n in namen))
    return {n: menge(a["daten"][n]) for n in namen}


@pruefer("M2_operation")
def _(a):
    m = _AB(a)
    steht(a, f"A {a['daten']['op']} B")
    return jede(a, lambda o: f"{m['A']} {a['daten']['op']} {m['B']} = {menge(o)}")


@pruefer("M2_element")
def _(a):
    m = _AB(a)
    steht(a, f"A {a['daten']['op']} B")
    return [(f"{m['A']} {a['daten']['op']} {m['B']} = {menge(a['gueltig'])}", DEC), (f"{a['loesung']} ∈ {menge(a['gueltig'])}", DEC)]


@pruefer("M2_anzahl")
def _(a):
    namen = [n for n in "ABC" if f"{n} = {A.menge(a['daten'][n])}" in a["frage"]]
    return ist(a, f"{mausdruck(a['daten']['ausdruck'], _AB(a, namen), '(Finset.Icc 1 10)')}.card")


@pruefer("M2_venn_lesen", "M2_venn_klick")
def _(a):
    d, n = a["daten"], a["daten"]["n"]
    U = f"(Finset.range {2 ** n})"                       # ein Element je Fläche; Bit i sagt, ob es in der i-ten Menge liegt
    namen = {"ABC"[i]: f"({U}.filter (fun m => m.testBit {i}))" for i in range(n)}
    if a["typ"] == "venn":
        return [(f"{mausdruck(d['ausdruck'], namen, U)} = {menge(a['loesung'])}", DEC)]
    if (n, d["regionen"]) != tuple(a["venn"]):
        raise Abweichung(a["frage"])
    return jede(a, lambda o: f"{mausdruck(o, namen, U)} = {menge(a['venn'][1])}")


TEIL5 = [set(x for x in range(5) if m >> x & 1) for m in range(32)]
MENGEN_BEWEIS = ("by\n  intro α A B C U\n  first\n  | exact fun h => Set.inter_eq_left.mpr h\n"
                 "  | (ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff]; tauto)")


def gesetz_lean(s):
    """Mengengesetz aus dem Spiel in Lean-Syntax (dieselben Zeichen ∪ ∩ \\ ⊆ ∅)."""
    s = re.sub("((?:.\u0305)+)", lambda m: "(U \\ (" + m[1].replace("\u0305", "").replace("\u00a0", " ") + "))", s)
    return s.replace("  →  ", " → ").replace(" oder ", " ∨ ")


@pruefer("M3_gesetz")
def _(a):
    s = a["daten"]["gesetz"]
    steht(a, s)
    aus = gesetz_lean(s)
    if a["loesung"]:
        return [(f"∀ {{α : Type}} (A B C U : Set α), {aus}", MENGEN_BEWEIS)]
    f, U = dict(A.GESETZE)[s], set(range(5))
    g = next(((X, Y, Z) for X in TEIL5 for Y in TEIL5 for Z in TEIL5 if not f(X, Y, Z, U)), (set(), set(), set()))
    return [(f"¬ ∀ A B C U : Finset ℕ, {aus}", f"fun h => absurd (h {' '.join(menge(sorted(m)) for m in g)} {{0, 1, 2, 3, 4}}) (by decide)")]


M3L = {"A ∩ B": ("x ∈ A ∩ B", "(x ∈ A ∧ x ∈ B)"), "A ∪ B": ("x ∈ A ∪ B", "(x ∈ A ∨ x ∈ B)"), "A \\ B": ("x ∈ A \\ B", "(x ∈ A ∧ x ∉ B)"),
       "A ⊆ B": ("A ⊆ B", "(∀ y, y ∈ A → y ∈ B)"), "A = B": ("A = B", "(∀ y, y ∈ A ↔ y ∈ B)")}


@pruefer("M3_logik")
def _(a):
    l = M3L[a["daten"]["menge"]][0]
    return [(f"∀ (α : Type) (A B : Set α) (x : α), ({l} ↔ {M3L[o][1]})",
             "fun α A B x => by first | exact Iff.rfl | exact Set.ext_iff") if i == a["loesung"] else
            (f"¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), ({l} ↔ {M3L[o][1]})", DEC) for i, o in enumerate(a["daten"]["opt"])]


@pruefer("M4_produkt")
def _(a):
    m = _AB(a)
    fk = a["daten"]["faktoren"]
    steht(a, "|" + " × ".join(fk) + "|")
    return ist(a, "(" + " ×ˢ ".join(m[f] for f in fk) + ").card")


@pruefer("M4_paar")
def _(a):
    c = lambda x: x if isinstance(x, int) else 100 + ord(x)     # Buchstaben als Zahlen > 100: verschieden von den Zahlen 1–9
    d = a["daten"]
    return jede(a, lambda o: f"({c(o[0])}, {c(o[1])}) ∈ {menge(map(c, d['A']))} ×ˢ {menge(map(c, d['B']))}")


def _zwei_mengen(a, b, c):
    """Zeugen: Es gibt Mengen mit |A| = a, |B| = b, |A ∩ B| = c (die Angaben widersprechen sich nicht)."""
    return (f"∃ A B : Finset ℕ, A.card = {a} ∧ B.card = {b} ∧ (A ∩ B).card = {c}",
            f"⟨Finset.range {a}, Finset.Ico {a - c} {a - c + b}, {DEC}⟩")


@pruefer("M5_sieb", "M5_sieb_alltag")
def _(a):
    x, y, c = (a["daten"][k] for k in "abc")
    if [int(z) for z in re.findall(r"\d+", a["frage"].replace("Blatt 1", "").replace("Blatt 2", ""))][:3] != [x, y, c]:
        raise Abweichung(a["frage"])
    return [(f"∀ A B : Finset ℕ, A.card = {x} → B.card = {y} → (A ∩ B).card = {c} → (A ∪ B).card = {a['loesung']}",
             f"fun A B ha hb hc => (sieb A B ha hb hc).trans ({DEC})"), _zwei_mengen(x, y, c)]


@pruefer("M4_potenz_produkt")
def _(a):
    d, w = a["daten"], a["loesung"]
    art, x, y, c = d["art"], d["a"], d.get("b"), d.get("c")
    steht(a, f"|A| = {x}", *([f"|B| = {y}"] if y is not None else []), *([f"|A ∩ B| = {c}"] if c is not None else []))
    kopf = f"∀ A B : Finset ℕ, A.card = {x} → B.card = {y} → "
    if art == "produkt":
        return [(kopf + f"(A ×ˢ B).powerset.card = {w}", "by intro A B ha hb; rw [Finset.card_powerset, Finset.card_product, ha, hb]; norm_num"),
                _zwei_mengen(x, y, 0)]
    if art == "vereinigung_disjunkt":
        return [(kopf + f"Disjoint A B → (A ∪ B).powerset.card = {w}",
                 "by\n  intro A B ha hb hd\n  have h := Finset.card_union_of_disjoint hd\n  rw [Finset.card_powerset, h, ha, hb]; norm_num"),
                _zwei_mengen(x, y, 0)]
    if art == "pp":
        return [(f"∀ A : Finset ℕ, A.card = {x} → A.powerset.powerset.card = {w}",
                 "by intro A ha; rw [Finset.card_powerset, Finset.card_powerset, ha]; norm_num")]
    X = "∪" if art == "vereinigung" else "∩"
    h = "sieb A B ha hb hc" if X == "∪" else "hc"
    return [(kopf + f"(A ∩ B).card = {c} → (A {X} B).powerset.card = {w}",
             f"by intro A B ha hb hc; have h := {h}; rw [Finset.card_powerset, h]; norm_num"), _zwei_mengen(x, y, c)]


@pruefer("M5_potenzmenge")
def _(a):
    steht(a, A.menge(a["daten"]["M"]))
    return ist(a, f"{menge(a['daten']['M'])}.powerset.card", f"(Finset.card_powerset _).trans ({DEC})")


@pruefer("M5_binom")
def _(a):
    d = a["daten"]
    steht(a, f"{d['k']}-elementige Teilmengen", f"{d['n']}-elementige Menge")
    return ist(a, f"(Finset.powersetCard {d['k']} (Finset.range {d['n']})).card", f"(Finset.card_powersetCard _ _).trans ({DEC})")


@pruefer("M5_sieb_vorzeichen")
def _(a):
    d = a["daten"]
    if d["art"] == "anzahl":                             # α_k hat so viele Summanden wie k-elementige Teilmengen der n Mengen
        return ist(a, f"(Finset.powersetCard {d['k']} (Finset.range {d['n']})).card", f"(Finset.card_powersetCard _ _).trans ({DEC})")
    if d["art"] == "vorzeichen":                         # Satz siebformel: Summand zu t hat das Vorzeichen (−1)^(|t|+1)
        t = menge(d["indizes"], f"(Fin {d['n']})")
        return jede(a, lambda o: f"∀ s ∈ ([{', '.join(map(str, o))}] : List ℤ), (-1 : ℤ) ^ ({t}.card + 1) = s")
    P = lambda o: ("∀ A B C : Finset ℕ, ((A ∪ B ∪ C).card : ℤ) = A.card + B.card + C.card "
                   f"+ ({o[0]}) * ((A ∩ B).card + (A ∩ C).card + (B ∩ C).card) + ({o[1]}) * (A ∩ B ∩ C).card")
    return jede(a, P, "fun A B C => by have := DiskreteStrukturen.Mengen.summenformel_drei A B C; linarith",
                "fun h => absurd (h {0} {0} {0}) (by decide)")


@pruefer("M5_sieb_zahlen")
def _(a):
    d = a["daten"]
    steht(a, f"von 1 bis {d['n']}", f"durch {d['p']} oder durch {d['q']}")
    return ist(a, f"((Finset.Icc 1 {d['n']}).filter (fun x => {d['p']} ∣ x ∨ {d['q']} ∣ x)).card")


SCHREIB = {"vielfache": ["{x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ x = K * y}", "{x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ y = K * x}", "{x : ℕ | 1 ≤ x ∧ x < K}",
                         "{z : ℕ | ∃ x, 1 ≤ x ∧ x < K ∧ z = K * x}"],
           "quadrate": ["{z : ℕ | ∃ x, 1 ≤ x ∧ z = x ^ 2}", "{z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x}", "{x : ℕ | 1 ≤ x ∧ 1 ≤ x ^ 2}",
                        "{z : ℕ | ∃ x, 1 ≤ x ∧ z = x + x}"],
           "ungerade": ["{z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x - 1}", "{z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x}", "{x : ℕ | 1 ≤ x ∧ x % 2 = 0}",
                        "{z : ℕ | ∃ x, 1 ≤ x ∧ 1 < x ∧ z = 2 * x + 1}"]}
SCHREIB_ZIEL = {"vielfache": "{x : ℕ | 1 ≤ x ∧ K ∣ x}", "quadrate": "{x : ℕ | 1 ≤ x ∧ IsSquare x}", "ungerade": "{x : ℕ | x % 2 = 1}"}
SCHREIB_JA = {"vielfache": "by\n  ext x; constructor\n  · rintro ⟨h, y, _, rfl⟩; exact ⟨h, Dvd.intro _ rfl⟩\n"
                           "  · rintro ⟨h, y, rfl⟩; exact ⟨h, y, by omega, rfl⟩",
              "quadrate": "by\n  ext x; constructor\n  · rintro ⟨y, h, rfl⟩; exact ⟨Nat.pow_pos h, y, sq y⟩\n"
                          "  · rintro ⟨h, y, rfl⟩; exact ⟨y, Nat.pos_of_mul_pos_left h, (sq y).symm⟩",
              "ungerade": "by\n  ext x; constructor\n  · rintro ⟨y, h, rfl⟩; show _ % 2 = 1; omega\n"
                          "  · intro h; have h' : x % 2 = 1 := h; exact ⟨(x + 1) / 2, by omega, by omega⟩"}
# Ein x, in dem sich die falsche Beschreibung von der gesuchten Menge unterscheidet
SCHREIB_NEIN = {("vielfache", 1): 1, ("vielfache", 2): 1, ("vielfache", 3): "K*K", ("quadrate", 1): 1, ("quadrate", 2): 2, ("quadrate", 3): 1,
                ("ungerade", 1): 1, ("ungerade", 2): 1, ("ungerade", 3): 1}


@pruefer("M1_schreibweise")
def _(a):
    art, k = a["daten"]["art"], a["daten"]["k"]
    erste = {"vielfache": [k, 2 * k, 3 * k, 4 * k], "quadrate": [1, 4, 9, 16, 25], "ungerade": [1, 3, 5, 7]}[art]
    steht(a, "{" + ", ".join(map(str, erste)) + ", …}")
    K = lambda s: s.replace("K", str(k))
    ziel = K(SCHREIB_ZIEL[art])

    def nein(o):
        if o[1] == 0:
            return DEC
        x = SCHREIB_NEIN[o]
        x = k * k if x == "K*K" else x
        return (f"fun h => by\n  have h1 := Set.ext_iff.mp h {x}\n  simp only [Set.mem_setOf_eq] at h1\n"
                "  first\n  | omega\n"
                f"  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)\n"
                f"  | exact absurd (h1.mp ⟨by decide, {k * x}, by decide, by decide⟩) (by decide)\n"
                f"  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)\n"
                f"  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)")
    return jede(a, lambda o: f"{K(SCHREIB[o[0]][o[1]])} = {ziel}", SCHREIB_JA[art], nein)


# ---------------------------------------------------------------- Relationen und Funktionen
EIG = {"reflexiv": "reflexiv", "symmetrisch": "symmetrisch", "transitiv": "transitiv"}


@pruefer("R1_eigenschaft")
def _(a):
    d = a["daten"]
    steht(a, A.rel_text(d["R"]), f"Ist R {d['eigenschaft']}?", "M = {1, 2, 3}")
    R = paare([(x - 1, y - 1) for x, y in d["R"]], "Fin 3 × Fin 3")          # 1, 2, 3 als Elemente 0, 1, 2 von Fin 3
    e = EIG[d["eigenschaft"]]
    return wahr(a, f"{e} ({R} : Set (Fin 3 × Fin 3))", f"({e}_coe _).2 ({DEC})", f"fun h => absurd (({e}_coe _).1 h) ({DEC})")


@pruefer("R1_klassen")
def _(a):
    n, k = a["daten"]["n"], a["daten"]["k"]
    steht(a, f"{{1, …, {n}}}", f"(mod {k})")
    return ist(a, f"((Finset.Icc 1 {n}).image (fun x => (Finset.Icc 1 {n}).filter (fun y => y % {k} = x % {k}))).card")


@pruefer("R1_anzahl")
def _(a):
    n = a["daten"]["n"]
    steht(a, f"{{1, …, {n}}}²")
    p = ausdruck(a["daten"]["praedikat"], var={"x": "p.1", "y": "p.2"})
    return ist(a, f"((Finset.Icc 1 {n} ×ˢ Finset.Icc 1 {n}).filter (fun p => {p})).card")


@pruefer("R2_eigenschaft", "R2_zuordnung")
def _(a):
    d = a["daten"]
    if "A" in d:
        steht(a, *(f"h({x}) = {y}" for x, y in zip(d["A"], d["f"])))
        m, n, f = len(d["A"]), len(d["B"]), [d["B"].index(y) for y in d["f"]]
    else:
        steht(a, f"{{1, …, {d['m']}}} → {{1, …, {d['n']}}}", "f(x)| " + " | ".join(map(str, d["f"])))
        m, n, f = d["m"], d["n"], [y - 1 for y in d["f"]]
    steht(a, f"{d['eigenschaft']}?")
    return wahr(a, f"{d['eigenschaft']} (![{', '.join(map(str, f))}] : Fin {m} → Fin {n})")


PN = "by have := congrArg PNat.val h; simp at this; exact this"
FUNKTION_LEAN = {  # Text → (Lean-Funktion, Beweis injektiv bzw. nicht, Beweis surjektiv bzw. nicht); ℕ = {1, 2, …} ist ℕ+
    "f: ℕ → ℕ,  f(x) = x + 1": ("(fun x : ℕ+ => x + 1)", "fun a b h => add_right_cancel h",
                                "fun h => by obtain ⟨x, hx⟩ := h 1; have h1 := congrArg PNat.val hx; have h2 := x.pos; simp at h1"),
    "f: ℤ → ℤ,  f(x) = x + 1": ("(fun x : ℤ => x + 1)", "fun a b h => by simp only at h; omega", "fun y => ⟨y - 1, by simp only; ring⟩"),
    "f: ℕ → ℕ,  f(x) = 2x": ("(fun x : ℕ+ => 2 * x)", "fun a b h => mul_left_cancel h",
                             "fun h => by\n  obtain ⟨x, hx⟩ := h 1\n  have h1 := congrArg PNat.val hx\n  simp only [PNat.mul_coe, PNat.one_coe, PNat.val_ofNat] at h1\n  omega"),
    "f: ℤ → ℤ,  f(x) = 2x": ("(fun x : ℤ => 2 * x)", "fun a b h => by simp only at h; omega",
                             "fun h => by obtain ⟨x, hx⟩ := h 1; simp only at hx; omega"),
    "f: ℤ → ℤ,  f(x) = x²": ("(fun x : ℤ => x ^ 2)", "fun h => absurd (h (show (1 : ℤ) ^ 2 = (-1) ^ 2 by norm_num)) (by norm_num)",
                             "fun h => by obtain ⟨x, hx⟩ := h (-1); simp only at hx; nlinarith [sq_nonneg x]"),
    "f: ℕ → ℕ,  f(x) = x²": ("(fun x : ℕ+ => x ^ 2)",
                             "fun a b h => by\n  have h1 := congrArg PNat.val h\n  simp only [PNat.pow_coe] at h1\n  exact PNat.eq (Nat.pow_left_injective (by norm_num : 2 ≠ 0) h1)",
                             "fun h => by\n  obtain ⟨x, hx⟩ := h 2\n  have h1 := congrArg PNat.val hx\n  simp only [PNat.pow_coe, PNat.val_ofNat] at h1\n"
                             "  have h2 : (x : ℕ) ≤ 1 := by nlinarith\n  generalize (x : ℕ) = n at h1 h2\n  interval_cases n <;> omega"),
    "f: ℤ → ℤ,  f(x) = −x": ("(fun x : ℤ => -x)", "fun a b h => by simp only at h; omega", "fun y => ⟨-y, by simp⟩"),
    "f: ℝ → ℝ,  f(x) = 2x": ("(fun x : ℝ => 2 * x)", "fun a b h => by simp only at h; linarith", "fun y => ⟨y / 2, by simp only; ring⟩"),
    "f: ℤ → ℕ₀,  f(x) = |x|": ("(fun x : ℤ => x.natAbs)", "fun h => absurd (h (show (1 : ℤ).natAbs = (-1 : ℤ).natAbs from rfl)) (by decide)",
                               "fun y => ⟨(y : ℤ), by simp⟩"),
    "f: ℝ → ℝ,  f(x) = x²": ("(fun x : ℝ => x ^ 2)", "fun h => absurd (h (show (1 : ℝ) ^ 2 = (-1) ^ 2 by norm_num)) (by norm_num)",
                             "fun h => by obtain ⟨x, hx⟩ := h (-1); simp only at hx; nlinarith [sq_nonneg x]"),
}


@pruefer("R2_beispiel")
def _(a):
    d = a["daten"]
    steht(a, d["funktion"], d["eigenschaft"])
    if d["funktion"] not in FUNKTION_LEAN:
        raise Abweichung(f"R2_beispiel: Funktion „{d['funktion']}“ hat keine Lean-Fassung (FUNKTION_LEAN)")
    f, inj, sur = FUNKTION_LEAN[d["funktion"]]
    if d["eigenschaft"] != "bijektiv":
        e, b = ("Injective", inj) if d["eigenschaft"] == "injektiv" else ("Surjective", sur)
        return wahr(a, f"Function.{e} {f}", b, b)
    return wahr(a, f"Function.Injective {f} ∧ Function.Surjective {f}", f"⟨{inj}, {sur}⟩",
                f"by\n  first\n  | exact fun h => absurd h.1 ({inj})\n  | exact fun h => absurd h.2 ({sur})")


ABZ_LEAN = {"ℕ": ("ℕ", "Or.inr (gleichmaechtig_refl ℕ)"), "ℤ": ("ℤ", "int_abzaehlbar"), "ℚ": ("ℚ", "Or.inr rat_gleichmaechtig_nat"),
            "die Menge aller Vielfachen von 3": ("{x : ℕ | 1 ≤ x ∧ 3 ∣ x}", "abz_vielfache"),
            "{1, 2, …, 100}": ("(Finset.Icc 1 100 : Finset ℕ)", "Or.inl (Finset.finite_toSet _)"),
            "ℝ": ("ℝ", "ueberabzaehlbare_mengen.1"), "das Intervall [0, 1) ⊆ ℝ": ("(Set.Ico (0 : ℝ) 1)", "ueberabzaehlbare_mengen.2.1"),
            "P(ℕ)": ("(Set ℕ)", "ueberabzaehlbare_mengen.2.2.1"), "P(ℤ)": ("(Set ℤ)", "ueberabzaehlbare_mengen.2.2.2.1"),
            "P(ℚ)": ("(Set ℚ)", "ueberabzaehlbare_mengen.2.2.2.2")}


@pruefer("R3_abzaehlbar")
def _(a):
    steht(a, f"Ist {a['daten']['menge']} abzählbar")
    M, b = ABZ_LEAN[a["daten"]["menge"]]
    return wahr(a, f"abzaehlbar {M}", b, b)


@pruefer("R3_hilbert")
def _(a):
    n, k = a["daten"]["n"], a["daten"]["k"]
    steht(a, f"nach k + {n}", f"aus Zimmer {k}?")
    return ist(a, f"(fun k : ℕ => k + {n}) {k}")


def _code(R):
    """Buchstaben/Wörter als Zahlen: gleiche Namen gleiche Zahl, sonst verschieden; Zahlen bleiben."""
    c = lambda x: x if isinstance(x, int) else 1000 + NAMEN.setdefault(x, len(NAMEN))
    return [(c(x), c(y)) for x, y in R]


NAMEN = {}


def _TV(a):
    d = a["daten"]
    steht(a, f"T = {A._rel(d['T'])}", f"V = {A._rel(d['V'])}")
    return _code(d["T"]), _code(d["V"])


@pruefer("R4_komp_menge")
def _(a):
    T, V = _TV(a)
    return jede(a, lambda o: f"komp {rel(T)} {rel(V)} = {rel(_code(o))}", f"komp_gleich ({DEC})", f"komp_ungleich ({DEC})")


@pruefer("R4_komp_selbst")
def _(a):
    R = a["daten"]["R"]
    steht(a, f"R = {A._rel(R)}")
    return jede(a, lambda o: f"komp {rel(R)} {rel(R)} = {rel(o)}", f"komp_gleich ({DEC})", f"komp_ungleich ({DEC})")


@pruefer("R4_komp_element")
def _(a):
    T, V = _TV(a)
    steht(a, f"{A._rel([a['daten']['paar']])[1:-1]} ∈ T ∘ V")
    b = f"by rw [komp_coe, Finset.mem_coe]; decide +kernel"
    return wahr(a, f"{paar(_code([a['daten']['paar']])[0])} ∈ komp {rel(T)} {rel(V)}", b, b)


@pruefer("R4_komp_anzahl")
def _(a):
    T, V = _TV(a)
    return ist(a, f"(komp {rel(T)} {rel(V)}).ncard", "by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel")


@pruefer("R4_komp_zeuge")
def _(a):
    T, V = _TV(a)
    (x, z), = _code([a["daten"]["paar"]])
    return jede(a, lambda y: f"({x}, {y}) ∈ {paare(T)} ∧ ({y}, {z}) ∈ {paare(V)}")


@pruefer("R4_umkehr")
def _(a):
    R = a["daten"]["R"]
    steht(a, f"R = {A._rel(R)}")
    return jede(a, lambda o: f"umkehr {rel(_code(R))} = {rel(_code(o))}", f"umkehr_gleich ({DEC})", f"umkehr_ungleich ({DEC})")


@pruefer("R4_umkehr_element")
def _(a):
    R, p = a["daten"]["R"], a["daten"]["paar"]
    steht(a, f"R = {A._rel(R)}", f"{paar(p)} ∈ R⁻¹")
    b = "by rw [umkehr_coe, Finset.mem_coe]; decide +kernel"
    return wahr(a, f"{paar(p)} ∈ umkehr {rel(R)}", b, b)


PAAR_LEAN = {"a · b = c · d": "{a} * {b} = {c} * {d}", "a + b = c + d": "{a} + {b} = {c} + {d}", "a + 2b = c + 2d": "{a} + 2 * {b} = {c} + 2 * {d}",
             "{a, b} = {c, d}": "({{{a}, {b}}} : Finset ℤ) = {{{c}, {d}}}", "max(a, b) = max(c, d)": "max {a} {b} = max {c} {d}",
             "a − b = c − d": "{a} - {b} = {c} - {d}", "a + b ≤ c + d": "{a} + {b} ≤ {c} + {d}", "a ≤ c und b ≤ d": "{a} ≤ {c} ∧ {b} ≤ {d}",
             "|a − c| ≤ 1": "|{a} - {c}| ≤ 1", "a · b ≠ c · d": "{a} * {b} ≠ {c} * {d}", "a = d": "{a} = {d}", "a < c": "{a} < {c}"}


def _paarrel(txt, p, q):
    if txt not in PAAR_LEAN:
        raise Abweichung(f"Relation „{txt}“ hat keine Lean-Fassung (PAAR_LEAN)")
    return "(" + PAAR_LEAN[txt].format(a=p[0], b=p[1], c=q[0], d=q[1]) + ")"


@pruefer("R5_paar_eigenschaft")
def _(a):
    txt, e = a["daten"]["relation"], a["daten"]["eigenschaft"]
    steht(a, txt, f"Ist ∼ {e}?")
    v = {"reflexiv": "ab", "symmetrisch": "abcd", "transitiv": "abcdef"}[e]
    ab, cd, ef = "ab", "cd", "ef"
    kern = {"reflexiv": lambda: _paarrel(txt, ab, ab), "symmetrisch": lambda: f"{_paarrel(txt, ab, cd)} → {_paarrel(txt, cd, ab)}",
            "transitiv": lambda: f"{_paarrel(txt, ab, cd)} → {_paarrel(txt, cd, ef)} → {_paarrel(txt, ab, ef)}"}[e]()
    P = f"∀ {' '.join(v)} : ℤ, {' → '.join(f'1 ≤ {x}' for x in v)} → {kern}"          # ℕ = {1, 2, …} als ganze Zahlen ≥ 1
    n = len(v)
    ja = (f"by\n  intro {' '.join(v)} {' '.join('h' + x for x in v)}\n  first\n  | rfl\n  | exact fun h => h.symm\n  | exact fun h k => h.trans k\n"
          "  | exact fun h k => k.symm\n  | omega\n  | exact fun h => Ne.symm h\n  | (intro h; rwa [abs_sub_comm])\n  | simp")
    g = A._PAAR_CACHE.get(txt, {}).get(e)                # Gegenbeispiel aus dem Spiel, Lean rechnet es nach
    zahlen = [] if g is None else (list(g) if e == "reflexiv" else [x for p in g for x in p])
    nein = f"fun h => absurd (h {' '.join(map(str, zahlen))} {' '.join(['(by decide)'] * n)}) (by decide)" if zahlen else DEC
    return wahr(a, P, ja, nein)


@pruefer("R5_paar_partner")
def _(a):
    d = a["daten"]
    steht(a, d["relation"], f"zu {d['paar']}?")
    i = lambda p: tuple(f"({x} : ℤ)" for x in p)
    return jede(a, lambda o: _paarrel(d["relation"], i(d["paar"]), i(o)))


@pruefer("R6_mod")
def _(a):
    d = a["daten"]
    steht(a, f"{d['a']} mod {d['n']}")
    return jede(a, lambda o: f"({d['a']} : ℤ) % {d['n']} = {o}")


@pruefer("R6_gleiche_klasse")
def _(a):
    d = a["daten"]
    steht(a, f"[{d['x']}]", f"[{d['y']}]", f"mod {d['n']})")
    return wahr(a, f"klasse (kongruent {d['n']}) ({d['x']}) = klasse (kongruent {d['n']}) ({d['y']})",
                f"(klassen_gleich _ _ _).2 ({DEC})", f"fun h => absurd ((klassen_gleich _ _ _).1 h) ({DEC})")


@pruefer("R6_klasse")
def _(a):
    n, x = a["daten"]["n"], a["daten"]["x"]
    steht(a, f"[{x}]", f"modulo {n}")
    P = lambda o: f"klasse (kongruent {n}) {x} = " + (f"{{y | ∃ i : ℤ, y = {o[1]} + {n} * i}}" if o[0] == "rest" else
                                                      f"{{y | ∃ i : ℤ, 1 ≤ i ∧ y = {o[1]} * i}}")
    return jede(a, P, lambda o: f"klasse_liste ({DEC})", lambda o: f"klasse_liste_nicht ({DEC})" if o[0] == "rest" else
                "klasse_vielfache_nicht (by decide) (by decide)")


@pruefer("R6_klassen_anzahl")
def _(a):
    R = a["daten"]["R"]
    steht(a, A._rel(R), "{1, …, 6}")
    e = lambda x, y: f"({x} = {y} ∨ ({x}, {y}) ∈ {paare(R)} ∨ ({y}, {x}) ∈ {paare(R)})"
    M = "Finset.Icc 1 6"
    return [(f"((({M}).image (fun x => ({M}).filter (fun y => {e('y', 'x')}))).card = {a['loesung']}) ∧ "
             f"∀ x ∈ {M}, ∀ y ∈ {M}, ∀ z ∈ {M}, {e('x', 'y')} → {e('y', 'z')} → {e('x', 'z')}", DEC)]


# ---------------------------------------------------------------- Beweise und Zahlen
@pruefer("B1_kontraposition")
def _(a):
    d = a["daten"]
    steht(a, f"Was ist die {d['art']} von  {d['a']} → {d['b']}")
    P, Q = "(.var 0)", "(.var 1)"
    F = {"Inversion": f"(.impl (.neg {P}) (.neg {Q}))", "Umkehrung": f"(.impl {Q} {P})", "Kontraposition": f"(.impl (.neg {Q}) (.neg {P}))",
         "Negation": f"(.und {P} (.neg {Q}))", "Implikation": f"(.oder (.neg {P}) {Q})"}
    T = " : Formel (Fin 2))"
    if d["art"] == "Negation":
        return jede(a, lambda o: f"Aequivalent (.neg (.impl {P} {Q}){T} {F[o]}")
    return jede(a, lambda o: f"Aequivalent (.impl {P} {Q}{T} {F[o]}")


GEGEN_LEAN = {"n² + n + 41 ist eine Primzahl": "Nat.Prime ({n} ^ 2 + {n} + 41)", "2ⁿ + 1 ist eine Primzahl": "Nat.Prime (2 ^ {n} + 1)",
              "n² − n + 11 ist eine Primzahl": "Nat.Prime ({n} ^ 2 - {n} + 11)", "2ⁿ > n²": "2 ^ {n} > {n} ^ 2",
              "n! < 3ⁿ": "Nat.factorial {n} < 3 ^ {n}", "n² + 1 ist ungerade": "({n} ^ 2 + 1) % 2 = 1"}


def kleinster_teiler(z):
    p = 2
    while p * p <= z:
        if z % p == 0:
            return p
        p += 1
    return None


@pruefer("B1_gegenbeispiel")
def _(a):
    s, start = a["daten"]["behauptung"], a["daten"]["start"]
    steht(a, f"für alle n ≥ {start} gilt: {s}".replace("für", "Für"))
    if s not in GEGEN_LEAN:
        raise Abweichung(f"B1_gegenbeispiel: „{s}“ hat keine Lean-Fassung (GEGEN_LEAN)")
    out = [(f"{a['loesung']} ∈ {menge(a['gueltig'])}", DEC)]
    for n in range(start, 100):                          # akzeptierte Lösungen: genau die n < 100, für die die Aussage falsch ist
        aus, gilt = GEGEN_LEAN[s].format(n=n), n not in a["gueltig"]
        if "Prime" not in aus:
            out.append((aus if gilt else f"¬ ({aus})", "by decide"))
        elif gilt:
            out.append((aus, "by norm_num"))
        else:
            p = kleinster_teiler(eval(aus[aus.index("(") + 1:-1].replace("^", "**")))
            out.append((f"¬ {aus}", f"by intro h; have := h.eq_one_or_self_of_dvd {p} (by norm_num); norm_num at this" if p else "by norm_num"))
    return out


@pruefer("B3_reste")
def _(a):
    m, e = a["daten"]["m"], a["daten"]["e"]
    steht(a, "n²" if e == 2 else "n³", f"durch {m} ")
    return jede(a, lambda o: f"{{y : ℤ | ∃ n : ℤ, n ^ {e} % ({m} : ℕ) = y}} = ({menge(o, 'ℤ')} : Set ℤ)",
                f"reste_gleich (by decide) ({DEC})", f"reste_ungleich (by decide) ({DEC})")


TEILBAR_LEAN = {"n³ − n": "n ^ 3 - n", "n(n + 1)": "n * (n + 1)", "n(n + 1)(n + 2)": "n * (n + 1) * (n + 2)",
                "n³ + 2n": "n ^ 3 + 2 * n", "n² + n": "n ^ 2 + n"}


def zmod_beweis(d):
    """∀ n : ℤ, d ∣ f(n): Rechnung in ℤ/dℤ, alle Reste durchprobieren."""
    return (f"fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd _ {d}).mp (by\n  push_cast\n  generalize (n : ZMod {d}) = x\n  revert x; decide)")


@pruefer("B3_teiler")
def _(a):
    s, d = a["daten"]["term"], a["daten"]["d"]
    steht(a, f"{d}  teilt  {s} ?")
    if s not in TEILBAR_LEAN:
        raise Abweichung(f"B3_teiler: „{s}“ hat keine Lean-Fassung (TEILBAR_LEAN)")
    f = dict(A.TEILBAR_FAELLE)[s]
    n0 = next((n for n in range(1, 60) if f(n) % d), 1)
    if a["loesung"]:
        return [(f"∀ n : ℤ, ({d} : ℤ) ∣ {TEILBAR_LEAN[s]}", zmod_beweis(d))]
    return [(f"¬ ∀ n : ℤ, 1 ≤ n → ({d} : ℤ) ∣ {TEILBAR_LEAN[s]}", f"fun h => absurd (h {n0} (by decide)) (by decide)")]


@pruefer("B4_schubfach")
def _(a):
    d, w = a["daten"], a["loesung"]
    if d["art"] == "nachbarn":
        n = d["n"]
        steht(a, f"{{1, …, {2 * n}}}")
        return [(f"SicherNachbarn {n} {w}", f"nachbarn_genug {n} {w} (by decide)"),
                (f"¬ SicherNachbarn {n} {w - 1}", f"fun h => absurd (h ((Finset.range {w - 1}).image (fun i => 2 * i + 1)) ({DEC}) ({DEC})) ({DEC})")]
    f, k = d["f"], d["k"]
    steht(a, f"sicher {k} ", "Monat" if f == 12 else f"in {f} Farben")
    return [(f"Sicher {f} {k} {w}", "sicher_genug (by decide) (by decide)"),          # w reicht immer, w − 1 nicht
            (f"¬ Sicher {f} {k} {w - 1}", f"sicher_nicht (fun x => ⟨x.1 % {f}, Nat.mod_lt _ (by decide)⟩) ({DEC})")]


SUMME_LEAN = {"Σᵢ₌₁ⁿ (2i − 1)": "summe (fun i => 2 * i - 1) {n}", "Σᵢ₌₁ⁿ i": "summe (fun i => i) {n}",
              "Σᵢ₌₁ⁿ 2i": "summe (fun i => 2 * i) {n}", "Σᵢ₌₀ⁿ 2ⁱ": "(1 + summe (fun i => 2 ^ i) {n})"}
FORM_LEAN = {"n²": "{n} ^ 2", "n(n + 1)/2": "{n} * ({n} + 1) / 2", "n(n + 1)": "{n} * ({n} + 1)",
             "n(n + 1)(2n + 1)/6": "{n} * ({n} + 1) * (2 * {n} + 1) / 6", "2ⁿ⁺¹ − 1": "2 ^ ({n} + 1) - 1",
             "2ⁿ − 1": "2 ^ {n} - 1", "(n(n + 1)/2)²": "({n} * ({n} + 1) / 2) ^ 2", "n² + 1": "{n} ^ 2 + 1"}
SUMME_PY = {"Σᵢ₌₁ⁿ (2i − 1)": lambda n: sum(2 * i - 1 for i in range(1, n + 1)), "Σᵢ₌₁ⁿ i": lambda n: sum(range(1, n + 1)),
            "Σᵢ₌₁ⁿ 2i": lambda n: sum(2 * i for i in range(1, n + 1)), "Σᵢ₌₀ⁿ 2ⁱ": lambda n: sum(2 ** i for i in range(n + 1))}
SUMME_BEWEIS = {  # richtige geschlossene Formen für alle n ≥ 1 (Induktion bzw. Sätze aus dem Skript)
    ("Σᵢ₌₁ⁿ (2i − 1)", "n²"): "summe_ungerade",
    ("Σᵢ₌₁ⁿ i", "n(n + 1)/2"): "fun n hn => by rw [gauss_summe' n hn, mul_comm]",
    ("Σᵢ₌₁ⁿ 2i", "n(n + 1)"): "fun n _ => by\n  have h : ∀ m, summe (fun i => 2 * i) m = m * (m + 1) := by\n"
                              "    intro m; induction m with\n    | zero => rfl\n"
                              "    | succ k ih => show summe _ k + _ = _; rw [ih]; ring\n  exact h n",
    ("Σᵢ₌₀ⁿ 2ⁱ", "2ⁿ⁺¹ − 1"): "fun n _ => by\n  have h : ∀ m, 1 + summe (fun i => 2 ^ i) m = 2 ^ (m + 1) - 1 := by\n"
                              "    intro m; induction m with\n    | zero => rfl\n    | succ k ih =>\n"
                              "      show 1 + (summe (fun i => 2 ^ i) k + 2 ^ (k + 1)) = 2 ^ (k + 1 + 1) - 1\n"
                              "      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow\n"
                              "      rw [← add_assoc, ih, pow_succ 2 (k + 1)]; omega\n  exact h n",
}


@pruefer("B5_formel")
def _(a):
    s = a["daten"]["summe"]
    steht(a, f"für  {s}  (n ≥ 1)")

    def nein(o):
        n0 = next((n for n in range(1, 12) if A.SUMMEN[o](n) != SUMME_PY[s](n)), 1)
        return f"fun h => absurd (h {n0} (by decide)) (by decide)"
    return jede(a, lambda o: f"∀ n ≥ 1, {SUMME_LEAN[s].format(n='n')} = {FORM_LEAN[o].format(n='n')}",
                lambda o: SUMME_BEWEIS.get((s, o), DEC), nein)


@pruefer("B5_wert")
def _(a):
    s, n = a["daten"]["summe"], a["daten"]["n"]
    steht(a, s, f"n = {n}.")
    return ist(a, SUMME_LEAN[s].format(n=n))


INDIZES = "₀₁₂₃₄₅₆₇₈₉"


@pruefer("B6_rekursion", "B6_fib")
def _(a):
    d = a["daten"]
    if "p" in d:
        steht(a, f"a₀ = {d['a0']},", f"a{INDIZES[d['k']]} .")
        return ist(a, f"rekursion {d['a0']} {d['p']} ({d['q']}) {d['k']}")
    steht(a, f"f₀ = {d['a']}, f₁ = {d['b']},", f"f{INDIZES[d['k']]} .")
    return ist(a, f"fibAb {d['a']} {d['b']} {d['k']}")


# ---------------------------------------------------------------- Algebra
OP_ALG = {"(a + b) mod {n}": "(a + b) % {n}", "(a · b) mod {n}": "(a * b) % {n}", "(a − b) mod {n}": "(a - b) % {n}", "max(a, b)": "max a b",
          "(a + b + 1) mod {n}": "(a + b + 1) % {n}", "(2a + b) mod {n}": "(2 * a + b) % {n}"}


@pruefer("A1_eigenschaft")
def _(a):
    d, n = a["daten"], a["daten"]["n"]
    steht(a, d["op"].format(n=n), f"{{0, …, {n - 1}}}")
    if d["op"] not in OP_ALG:
        raise Abweichung(f"A1_eigenschaft: „{d['op']}“ hat keine Lean-Fassung (OP_ALG)")
    M = f"Finset.Ico (0 : ℤ) {n}"
    P = ("∀ x ∈ {M}, ∀ y ∈ {M}, op x y = op y x" if d["eigenschaft"] == "kommutativ" else
         "∀ x ∈ {M}, ∀ y ∈ {M}, ∀ z ∈ {M}, op (op x y) z = op x (op y z)").replace("{M}", M)
    P = P.replace("op (", "OP (").replace("op ", "OP ").replace("OP", f"(fun a b : ℤ => {OP_ALG[d['op']].format(n=n)})")
    return wahr(a, P)


@pruefer("A1_neutral")
def _(a):
    d, n = a["daten"], a["daten"]["n"]
    op = {"plus_k": f"(a + b + {d['k']}) % {n}", "mal": f"(a * b) % {n}", "max": "max a b", "min": "min a b"}[d["op"]]
    steht(a, f"{{0, …, {n - 1}}}", op.replace("*", "·").replace("%", "mod") if "%" in op else f"{d['op']}(a, b)")
    f = f"(fun a b : ℤ => {op})"
    return eindeutig(a, f"Finset.Ico (0 : ℤ) {n}", f"∀ x ∈ Finset.Ico (0 : ℤ) {n}, {f} x y = x ∧ {f} y x = x")


@pruefer("A2_inverses")
def _(a):
    d, n, x = a["daten"], a["daten"]["n"], a["daten"]["a"]
    steht(a, f"Inverse von {x} ", f"ℤ_{n}")
    if d["art"] == "+":
        return eindeutig(a, f"Finset.range {n}", f"addMod {n} {x} y = 0 ∧ addMod {n} y {x} = 0")
    return eindeutig(a, f"Finset.Ico 1 {n}", f"mulMod {n} {x} y = 1 ∧ mulMod {n} y {x} = 1")


@pruefer("A6_inverses_mult")
def _(a):
    n, x = a["daten"]["n"], a["daten"]["x"]
    steht(a, f"{x} · y ≡ 1 mod {n}")
    return eindeutig(a, f"ZnSternFin {n}", f"mulMod {n} {x} y = 1")


@pruefer("A3_gleichung")
def _(a):
    d = a["daten"]
    steht(a, f"ℤ_{d['p']}:  {d['a']}·x + {d['b']} = {d['c']} ")
    return eindeutig(a, f"Finset.range {d['p']}", f"({d['a']} * y + {d['b']}) % {d['p']} = {d['c']}")


@pruefer("A2_ordnung")
def _(a):
    d = a["daten"]
    steht(a, f"Ordnung hat {d['a']} in", f"ℤ_{d['n']}")
    return [(f"Ordnung{'Add' if d['art'] == '+' else 'Mul'} {d['n']} {d['a']} {a['loesung']}", DEC)]


@pruefer("A2_gruppe")
def _(a):
    art, n = a["daten"]["art"], a["daten"]["n"]
    steht(a, {"+": f"(ℤ_{n}, +)", "·": f"(ℤ_{n}, ·)", "· ohne 0": f"(ℤ_{n} \\ {{0}}, ·)"}[art])
    if art == "+":
        return wahr(a, f"IstGruppe (Zn {n}) (addMod {n})", f"(zn_add_gruppe {n} (by decide)).toIstGruppe")
    if art == "·":
        return wahr(a, f"IstGruppe (Zn {n}) (mulMod {n})", nein="zn_mal_nicht (by decide)")
    p = kleinster_teiler(n) or 1
    return wahr(a, f"IstGruppe (Zn {n} \\ {{0}}) (mulMod {n})", "zn_ohne_null_prim (by norm_num)",
                f"zn_ohne_null_nicht (a := {p}) (b := {n // p}) (by decide) (by decide) (by decide) (by decide) (by decide)")


@pruefer("A3_koerper")
def _(a):
    n = a["daten"]["n"]
    steht(a, f"ℤ_{n} ")
    return wahr(a, f"IstKoerper (Zn {n}) (addMod {n}) (mulMod {n}) 0", f"(zp_koerper_iff {n} (by decide)).2 (by norm_num)",
                f"fun h => absurd ((zp_koerper_iff {n} (by decide)).1 h) (by norm_num)")


@pruefer("A4_ggt", "A4_euklid_ggt")
def _(a):
    d = a["daten"]
    steht(a, f"ggT({d['a']}, {d['b']})")
    return ist(a, f"Nat.gcd {d['a']} {d['b']}")


@pruefer("A4_euklid")
def _(a):
    d = a["daten"]
    steht(a, f"ggT({d['a']}, {d['b']})")
    z = f"(euklidZeile {d['a']} {d['b']} {d['zeile']})"
    q = {"q": f"{z}.1 / {z}.2", "b": f"{z}.2", "r": f"{z}.1 % {z}.2"}[d["feld"]]
    # die Zeile mit □ im Text: Lean rechnet die ganze Zeile nach
    zeile = [t for t in a["frage"].splitlines() if "□" in t and "=" in t][-1].replace("□", str(a["loesung"]))
    x, qq, y, r = map(int, re.findall(r"\d+", zeile))
    return ist(a, q) + [(f"{z} = ({x}, {y}) ∧ {x} / {y} = {qq} ∧ {x} % {y} = {r}", DEC)]


@pruefer("A4_potenz")
def _(a):
    d = a["daten"]
    steht(a, f"{d['a']}^{d['k']} mod {d['n']}")
    return ist(a, f"{d['a']} ^ {d['k']} % {d['n']}")


# Struktur → (Grundtyp, Menge G, Verknüpfung, Beweis „Gruppe“ oder None, Beweise der Axiome bzw. ihrer Widerlegung)
AXIOM_LEAN = {"Abgeschlossenheit": "Abgeschlossen", "Assoziativität": "Assoziativ", "Neutrales Element": "HatNeutrales", "Inverse Elemente": "HatInverse"}
_T = "fun _ _ _ _ => trivial"
_ENDL = {"Assoziativität": "fun x _ y _ z _ => add_assoc x y z",
         "Neutrales Element": "⟨0, by simp, fun x _ => ⟨zero_add x, add_zero x⟩⟩",
         "Inverse Elemente": "⟨0, by simp, fun x _ => ⟨zero_add x, add_zero x⟩, fun x hx => ⟨-x, by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *; omega, "
                             "by simp, by simp⟩⟩"}


def _inv_fehlt(eins, x, gx, schluss, g1="trivial"):
    """Kein Inverses zu x: Das neutrale Element muss das übliche sein, und x ∘ y = e geht nicht."""
    return f"fun ⟨e, _, hn, hi⟩ => by\n  have he := (hn {eins} {g1}).1\n  obtain ⟨y, hy, h1, h2⟩ := hi {x} {gx}\n  try simp only at he h1\n  {schluss}"


STRUKTUR_LEAN = {
    "(ℤ, +)": ("ℤ", "Set.univ", "(· + ·)", "int_add_abelsche_gruppe.toIstGruppe", {}),
    "(ℚ \\ {0}, ·)": ("ℚ", "{0}ᶜ", "(· * ·)", "rat_mul_gruppe", {}),
    "(ℝ \\ {0}, ·)": ("ℝ", "{0}ᶜ", "(· * ·)", "real_mul_abelsche_gruppe.toIstGruppe", {}),
    "({1, −1}, ·)": ("ℤ", "(({1, -1} : Finset ℤ) : Set ℤ)", "(· * ·)", f"gruppe_ja ({DEC})", {}),
    "(ℤ₅, + mod 5)": ("ℕ", "Zn 5", "(addMod 5)", "(zn_add_gruppe 5 (by decide)).toIstGruppe", {}),
    "(ℕ₀, +)": ("ℕ", "Set.univ", "(· + ·)", None, {
        "Abgeschlossenheit": _T, "Assoziativität": "fun x _ y _ z _ => add_assoc x y z",
        "Neutrales Element": "⟨0, trivial, fun x _ => ⟨zero_add x, add_zero x⟩⟩",
        "Inverse Elemente": _inv_fehlt("0", "1", "trivial", "omega")}),
    "(ℤ, ·)": ("ℤ", "Set.univ", "(· * ·)", None, {
        "Abgeschlossenheit": _T, "Assoziativität": "fun x _ y _ z _ => mul_assoc x y z",
        "Neutrales Element": "⟨1, trivial, fun x _ => ⟨one_mul x, mul_one x⟩⟩",
        "Inverse Elemente": _inv_fehlt("1", "2", "trivial", "simp only [mul_one] at he; omega")}),
    "(ℚ, ·)": ("ℚ", "Set.univ", "(· * ·)", None, {
        "Abgeschlossenheit": _T, "Assoziativität": "fun x _ y _ z _ => mul_assoc x y z",
        "Neutrales Element": "⟨1, trivial, fun x _ => ⟨one_mul x, mul_one x⟩⟩",
        "Inverse Elemente": _inv_fehlt("1", "0", "trivial", "simp only [mul_one, zero_mul] at he h1; rw [he] at h1; exact zero_ne_one h1")}),
    "(ℕ₀, ·)": ("ℕ", "Set.univ", "(· * ·)", None, {
        "Abgeschlossenheit": _T, "Assoziativität": "fun x _ y _ z _ => mul_assoc x y z",
        "Neutrales Element": "⟨1, trivial, fun x _ => ⟨one_mul x, mul_one x⟩⟩",
        "Inverse Elemente": _inv_fehlt("1", "0", "trivial", "simp only [mul_one, zero_mul] at he h1; omega")}),
    "(P(ℕ), ∪)": ("(Set ℕ)", "Set.univ", "(· ∪ ·)", None, {
        "Abgeschlossenheit": _T, "Assoziativität": "fun x _ y _ z _ => Set.union_assoc x y z",
        "Neutrales Element": "⟨∅, trivial, fun x _ => ⟨Set.empty_union x, Set.union_empty x⟩⟩",
        "Inverse Elemente": _inv_fehlt("∅", "{1}", "trivial", "try simp only [Set.union_empty] at he\n  rw [he] at h1\n"
                                       "  have h3 : (1 : ℕ) ∈ ({1} ∪ y : Set ℕ) := Or.inl rfl\n  try simp only at h1\n  rw [h1] at h3; exact h3")}),
    "(P(ℕ), ∩)": ("(Set ℕ)", "Set.univ", "(· ∩ ·)", None, {
        "Abgeschlossenheit": _T, "Assoziativität": "fun x _ y _ z _ => Set.inter_assoc x y z",
        "Neutrales Element": "⟨Set.univ, trivial, fun x _ => ⟨Set.univ_inter x, Set.inter_univ x⟩⟩",
        "Inverse Elemente": _inv_fehlt("Set.univ", "∅", "trivial", "simp only [Set.inter_univ, Set.empty_inter] at he h1\n  rw [he] at h1\n"
                                       "  have h3 : (1 : ℕ) ∈ (Set.univ : Set ℕ) := trivial\n  rw [← h1] at h3; exact h3")}),
    "(ℕ, max)  mit ℕ = {1, 2, …}": ("ℕ", "{n | 1 ≤ n}", "max", None, {
        "Abgeschlossenheit": "fun x hx y _ => le_trans hx (le_max_left x y)", "Assoziativität": "fun x _ y _ z _ => max_assoc x y z",
        "Neutrales Element": "⟨1, le_refl 1, fun x hx => ⟨max_eq_right hx, max_eq_left hx⟩⟩",
        "Inverse Elemente": _inv_fehlt("1", "2", "(show 1 ≤ 2 by decide)", "omega", "(show 1 ≤ 1 by decide)")}),
    "({−1, 0, 1}, +)": ("ℤ", "{-1, 0, 1}", "(· + ·)", None, dict(_ENDL, Abgeschlossenheit="fun h => absurd (h 1 (by simp) 1 (by simp)) (by norm_num)")),
    "({−2, −1, 0, 1, 2}, +)": ("ℤ", "{-2, -1, 0, 1, 2}", "(· + ·)", None,
                               dict(_ENDL, Abgeschlossenheit="fun h => absurd (h 2 (by simp) 1 (by simp)) (by norm_num)")),
}


def _struktur(s):
    if s not in STRUKTUR_LEAN:
        raise Abweichung(f"Struktur „{s}“ hat keine Lean-Fassung (STRUKTUR_LEAN)")
    t, G, op, ja, ax = STRUKTUR_LEAN[s]
    verletzt = next((x[2] for x in A.STRUKTUREN if x[0] == s and x[2]), "Inverse Elemente")
    i = {"Abgeschlossenheit": "1", "Assoziativität": "2.1", "Inverse Elemente": "2.2"}[verletzt]
    nein = f"fun h => absurd ((gruppe_iff _ _).1 h).{i} ({ax[verletzt]})" if ax else DEC
    return t, G, op, ja or DEC, ax, nein


@pruefer("A2_ist_gruppe", "A2_welche_gruppe")
def _(a):
    def P(s):
        t, G, op, *_ = _struktur(s)
        return f"IstGruppe ({G} : Set {t}) {op}"
    if "struktur" in a["daten"]:
        s = a["daten"]["struktur"]
        steht(a, s)
        return wahr(a, P(s), _struktur(s)[3], _struktur(s)[5])
    return jede(a, P, lambda s: _struktur(s)[3], lambda s: _struktur(s)[5])


@pruefer("A2_axiom_verletzt")
def _(a):
    """Das genannte Axiom ist verletzt, die drei anderen gelten."""
    s = a["daten"]["struktur"]
    steht(a, s)
    t, G, op, _ja, ax, _nein = _struktur(s)
    return [(f"{'¬ ' if i == a['loesung'] else ''}{AXIOM_LEAN[o]} ({G} : Set {t}) {op}", ax[o]) for i, o in enumerate(a["daten"]["opt"])]


@pruefer("A2_neutral_inverses")
def _(a):
    d, w = a["daten"], a["loesung"]
    c = d["c"]
    steht(a, f"a + b {'+' if c > 0 else '−'} {abs(c)}.")
    grp = (f"IstGruppe (Set.univ : Set ℤ) (fun a b => a + b + ({c}))", f"stern_gruppe ({c})")
    if d["art"] == "neutral":
        return [grp, (f"∀ e : ℤ, (∀ a : ℤ, a + e + ({c}) = a ∧ e + a + ({c}) = a) ↔ e = {w}",
                      "fun e => ⟨fun h => by have := (h 0).1; omega, fun h a => by omega⟩")]
    x = d["a"]
    steht(a, f"Inverse von {x}?", f"e = {-c}.")
    return [grp, (f"∀ x : ℤ, ({x} + x + ({c}) = {-c} ∧ x + ({x}) + ({c}) = {-c}) ↔ x = {w}", "fun x => by omega")]


@pruefer("A2_zusammengesetzt")
def _(a):
    d = a["daten"]
    r = lambda b: f"(({b[0]} : ℝ) / {b[1]})"
    n = "by norm_num"
    if d["art"] == "a+b+ab":
        steht(a, f"Inverse von {d['a']}?")
        return jede(a, lambda o: f"({d['a']} : ℝ) + {r(o)} + {d['a']} * {r(o)} = 0", n, n)
    if d["art"] == "neutral":
        return jede(a, lambda o: f"∀ a b : ℝ, b ≠ 0 → (a + {r(o[0])} = a ∧ b * {r(o[1])} = b ∧ {r(o[0])} + a = a ∧ {r(o[1])} * b = b)",
                    "by intro a b _; norm_num", "fun h => by have := h 1 1 one_ne_zero; norm_num at this")
    steht(a, f"Inverse von ({d['a']}, {d['b']})?")
    return jede(a, lambda o: f"({d['a']} : ℝ) + {r(o[0])} = 0 ∧ ({d['b']} : ℝ) * {r(o[1])} = 1", n, n)


@pruefer("A2_tafel")
def _(a):
    d = a["daten"]
    G, n = d["G"], len(d["G"])
    steht(a, A._tafel_text(G, d["op"]))
    op = "(fun x y => (![" + ", ".join("![" + ", ".join(str(G.index(d["op"][x, y])) for y in G) + "]" for x in G) + f"] : Fin {n} → Fin {n} → Fin {n}) x y)"
    if d["art"] == "gruppe":
        return wahr(a, f"IstGruppe ((Finset.univ : Finset (Fin {n})) : Set (Fin {n})) {op}", f"gruppe_ja ({DEC})", f"gruppe_nein ({DEC})")
    neutral = lambda e: f"(∀ x, {op} {e} x = x ∧ {op} x {e} = x)"
    if d["art"] == "neutral":
        return jede(a, lambda o: neutral(G.index(o)))
    e, x = G.index(d["e"]), G.index(d["x"])
    steht(a, f"neutralem Element {d['e']}", f"Inverse von {d['x']}?")
    return [(neutral(e), DEC), (f"IstGruppe ((Finset.univ : Finset (Fin {n})) : Set (Fin {n})) {op}", f"gruppe_ja ({DEC})")] + \
        jede(a, lambda o: f"{op} {x} {G.index(o)} = {e} ∧ {op} {G.index(o)} {x} = {e}")


@pruefer("A6_zn_stern")
def _(a):
    n = a["daten"]["n"]
    steht(a, f"ℤ_{n}*")
    return jede(a, lambda o: f"ZnSternFin {n} = {menge(o)}")


# ---------------------------------------------------------------- Graphen
def graph(n, E):
    return f"(gr {n} [{', '.join(paar(k) for k in sorted(E))}] (by decide))"


def _nachbarn(n, E):
    nb = {v: [] for v in range(1, n + 1)}
    for x, y in sorted(E):
        nb[x].append(y)
        nb[y].append(x)
    return nb


def _graph(a, text=True):
    n, E = a["graph"]
    if text:
        steht(a, A._kanten_text(n, E))
    return n, E, graph(n, E)


def zusammen(n, E, G):
    """(Aussage, Beweis): G ist zusammenhängend bzw. nicht. Zeugen sucht Python, Lean prüft sie."""
    nb, eltern, tiefe, reihe = _nachbarn(n, E), {1: 1}, {1: 0}, [1]
    for v in reihe:
        for w in nb[v]:
            if w not in eltern:
                eltern[w], tiefe[w] = v, tiefe[v] + 1
                reihe.append(w)
    if len(eltern) == n:
        f = lambda d: "(fun v => ([" + ", ".join(str(d.get(v, 0)) for v in range(n + 1)) + "] : List ℕ).getD v 0)"
        return f"{G}.alsSimpleGraph.Connected", f"zusammen_ja _ 1 ({DEC}) {f(eltern)} {f(tiefe)} ({DEC})"
    b = next(v for v in range(1, n + 1) if v not in eltern)
    return f"¬ {G}.alsSimpleGraph.Connected", f"zusammen_nein _ {menge(sorted(eltern))} 1 {b} " + " ".join([f"({DEC})"] * 5)


def eulerzug(n, E):
    """Kantenzug durch alle Kanten (Hierholzer), falls höchstens zwei ungerade Grade; sonst None."""
    nb = {v: set(ws) for v, ws in _nachbarn(n, E).items()}
    ung = [v for v in nb if len(nb[v]) % 2]
    if len(ung) > 2:
        return None
    stapel, zug = [ung[0] if ung else min(x for k in E for x in k)], []
    while stapel:
        v = stapel[-1]
        if nb[v]:
            w = min(nb[v])
            nb[v].discard(w)
            nb[w].discard(v)
            stapel.append(w)
        else:
            zug.append(stapel.pop())
    return zug if len(zug) == len(E) + 1 else None


WEG = "⟨" + ", ".join([DEC] * 4) + "⟩"


def eulersch(n, E, G):
    zug = eulerzug(n, E)
    ung = [v for v, ws in _nachbarn(n, E).items() if len(ws) % 2]
    if zug and not ung:
        return f"{G}.Eulersch", f"⟨{zug}, {zug[0]}, {WEG}, {DEC}, {DEC}⟩"
    return f"¬ {G}.Eulersch", f"eulertour_nein _ {ung[0] if ung else 1} ({DEC})"


def offen(n, E, G):
    zug = eulerzug(n, E)
    ung = [v for v, ws in _nachbarn(n, E).items() if len(ws) % 2]
    if zug and len(ung) == 2:
        return f"HatOffenenEulerweg {G}", f"⟨{zug}, {zug[0]}, {zug[-1]}, by decide, {WEG}, {DEC}, {DEC}⟩"
    if not ung:
        return f"¬ HatOffenenEulerweg {G}", f"offen_nein_gerade _ ({DEC})"
    return f"¬ HatOffenenEulerweg {G}", f"offen_nein_drei _ {' '.join(map(str, (ung * 3)[:3]))} " + " ".join([f"({DEC})"] * 6)


def bipartit(n, E, G):
    nb, farbe, eltern = _nachbarn(n, E), {}, {}
    for s in nb:
        if s in farbe:
            continue
        farbe[s], eltern[s], reihe = 0, None, [s]
        for v in reihe:
            for w in nb[v]:
                if w not in farbe:
                    farbe[w], eltern[w] = 1 - farbe[v], v
                    reihe.append(w)
                elif farbe[w] == farbe[v]:               # geschlossener Weg: Wurzel → v – w → Wurzel, ungerade Länge
                    def hoch(x):
                        return [x] + (hoch(eltern[x]) if eltern[x] is not None else [])
                    weg = hoch(v)[::-1] + hoch(w)
                    return f"¬ {G}.Bipartit", f"bipartit_nein _ {weg} {weg[0]} {WEG} ({DEC})"
    S = menge([v for v in farbe if farbe[v]])
    return f"{G}.Bipartit", f"bipartit_ja (fun v => decide (v ∈ {S})) ({DEC})"


def behauptung(a, P, fakt):
    """Ja/Nein-Frage: P bzw. ¬ P nach der Lösung im Spiel; fakt = (Aussage, Beweis) mit den Zeugen."""
    return [(P if a["loesung"] else f"¬ {P}", fakt[1])]


@pruefer("G1_ungerade")
def _(a):
    n, E, G = _graph(a)
    return [(f"{G}.V.filter (fun v => {G}.grad v % 2 = 1) = {menge(a['gueltig'])}", DEC), (f"{a['loesung']} ∈ {menge(a['gueltig'])}", DEC)]


@pruefer("G1_grad")
def _(a):
    n, E, G = _graph(a)
    steht(a, f"Knoten {a['daten']['v']}?")
    return ist(a, f"{G}.grad {a['daten']['v']}")


@pruefer("G1_zeichnung")
def _(a):
    """Gerichtete Kanten sind Paare, ungerichtete sind Mengen {v, w}."""
    d = a["daten"]
    steht(a, "Gerichteter" if d["gerichtet"] else "Ungerichteter",
          "{" + ", ".join((f"({v}, {w})" if d["gerichtet"] else f"{{{v}, {w}}}") for v, w in d["E"]) + "}")
    T = "Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)"
    K = lambda E, g: f"(.inl {paare(E)} : {T})" if g else f"(.inr {menge([f'{{{v}, {w}}}' for v, w in E], '(Finset ℕ)')} : {T})"
    z = dict(a, daten={"opt": [(E, g) for _n, E, g in a["graphen"]]})
    return jede(z, lambda o: f"{K(d['E'], d['gerichtet'])} = {K(*o)}")


@pruefer("G4_kantenmenge")
def _(a):
    n, E, G = _graph(a, False)
    return jede(a, lambda o: f"{G}.E = {menge([f'{{{v}, {w}}}' for v, w in o], '(Finset ℕ)')}")


@pruefer("G4_kante_drin")
def _(a):
    n, E, G = _graph(a, False)
    v, w = a["daten"]["kante"]
    steht(a, f"{{{v}, {w}}} ∈ E")
    return wahr(a, f"({{{v}, {w}}} : Finset ℕ) ∈ {G}.E")


def _Kn(a, n, grad=False):
    steht(a, f"K_{n}")
    if grad:
        return [(f"∀ v ∈ (K {n}).V, (K {n}).grad v = {a['loesung']}", f"fun v hv => (grad_K {n} v (Finset.mem_range.mp hv)).trans ({DEC})")]
    return ist(a, f"(K {n}).E.card", f"(K_kanten {n} (by decide)).trans ({DEC})")


@pruefer("G4_vollstaendig")
def _(a):
    return _Kn(a, a["daten"]["n"], a["daten"]["art"] == "grad")


@pruefer("G4_kreis")
def _(a):
    n, art = a["daten"]["n"], a["daten"]["art"]
    steht(a, f"C_{n}")
    E = [(i, i + 1) for i in range(1, n)] + [(1, n)]
    G = graph(n, E)
    if art == "kanten":
        return ist(a, f"{G}.E.card")
    if art == "grad":
        return [(f"∀ v ∈ {G}.V, {G}.grad v = {a['loesung']}", DEC)]
    if art == "euler":
        return behauptung(a, f"{G}.Eulersch", eulersch(n, E, G))
    return behauptung(a, f"{G}.Bipartit", bipartit(n, E, G))


@pruefer("G4_gradfolge")
def _(a):
    d = a["daten"]
    l = d["grade"]
    steht(a, ", ".join(map(str, l)))
    G = graph(d["n"], d["E"])
    return [(f"∀ G : Graph ℕ, G.V.val.map G.grad = (({l} : List ℕ) : Multiset ℕ) → G.E.card = {a['loesung']}",
             f"fun G h => by\n  have h2 := kanten_aus_graden G _ h\n  have h3 : ({l} : List ℕ).sum = {sum(l)} := by decide\n  omega"),
            (f"{G}.V.val.map {G}.grad = (({l} : List ℕ) : Multiset ℕ)", DEC)]          # so einen Graphen gibt es


@pruefer("G1_teilerfremd")
def _(a):
    V, gem = a["daten"]["V"], a["daten"]["gemeinsam"]
    steht(a, f"V = {A.menge(V)}", "gemeinsamen Teiler > 1" if gem else "teilerfremd")
    return ist(a, f"(({menge(V)} ×ˢ {menge(V)}).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 {'≠' if gem else '='} 1)).card")


@pruefer("G2_euler")
def _(a):
    n, E, G = _graph(a)
    t, o = eulersch(n, E, G), offen(n, E, G)
    T, O = f"{G}.Eulersch", f"HatOffenenEulerweg {G}"
    P = {"tour": f"{T}", "offen": f"({O} ∧ ¬ {T})", "nichts": f"(¬ {T} ∧ ¬ {O})"}
    return [zusammen(n, E, G)] + jede(a, lambda x: P[x], *[f"by\n  have t : {t[0]} := {t[1]}\n  have o : {o[0]} := {o[1]}\n  tauto"] * 2)


# ---------------------------------------------------------------- Siebformel einsetzen/umstellen, Lücken aus dem Skript
TERME = {"A": "A", "B": "B", "C": "C", "AB": "A ∩ B", "AC": "A ∩ C", "BC": "B ∩ C", "ABC": "A ∩ B ∩ C"}


@pruefer("M5_sieb_einsetzen", "M5_sieb_umstellen")
def _(a):
    d, g = a["daten"], a["daten"]["gesucht"]
    zwei = "C" not in d
    namen = ["A", "B", "AB"] if zwei else list(TERME)
    term = {**{k: TERME[k] for k in namen}, "U": "A ∪ B" if zwei else "A ∪ B ∪ C"}
    angaben = a["frage"].split("Bestimme")[0]
    for k, t in term.items():                            # jede Angabe steht im Text, die gesuchte Größe nicht
        wert = re.search(re.escape(f"|{t}|") + r"(?: = \|[^|]*\|)* = (\d+)", angaben)
        if (k == g) != (wert is None) and not (d["art"] == "paar_gesucht" and k in ("AB", "AC", "BC")) or wert and int(wert[1]) != d[k]:
            raise Abweichung(f"{k}: {a['frage']}")
    if f"Bestimme  |{term[g]}|" not in a["frage"]:
        raise Abweichung(a["frage"])
    var = "A B" if zwei else "A B C"
    frei = ("AB", "AC", "BC") if d["art"] == "paar_gesucht" else (g,)
    hyp = [f"({t}).card = {d[k]}" for k, t in term.items() if k not in frei]
    if d["art"] == "paar_gesucht":
        hyp += ["(A ∩ B).card = (A ∩ C).card", "(A ∩ B).card = (B ∩ C).card"]
    formel = "Finset.card_union_add_card_inter A B" if zwei else "DiskreteStrukturen.Mengen.summenformel_drei A B C"
    satz = (f"∀ {var} : Finset ℕ, {' → '.join(hyp)} → ({term[g]}).card = {a['loesung']}",
            f"by\n  intro {var} {' '.join(f'h{i}' for i in range(len(hyp)))}\n  have h := {formel}\n  push_cast at *\n  omega")
    if zwei:
        return [satz, _zwei_mengen(d["A"], d["B"], d["AB"])]
    flaechen = {"A": d["A"] - d["AB"] - d["AC"] + d["ABC"], "B": d["B"] - d["AB"] - d["BC"] + d["ABC"], "C": d["C"] - d["AC"] - d["BC"] + d["ABC"],
                "AB": d["AB"] - d["ABC"], "AC": d["AC"] - d["ABC"], "BC": d["BC"] - d["ABC"], "ABC": d["ABC"]}
    mengen, n = {"A": [], "B": [], "C": []}, 0
    for k, z in flaechen.items():
        for m in k:
            mengen[m] += range(n, n + z)
        n += z
    zeuge = ", ".join(menge(mengen[m]) for m in "ABC")
    return [satz, ("∃ A B C : Finset ℕ, " + " ∧ ".join(f"({t}).card = {d[k]}" for k, t in term.items()), f"⟨{zeuge}, {DEC}⟩")]


@pruefer("M1_intervall")
def _(a):
    d = a["daten"]
    steht(a, f"{d['links']}{d['a']}, {d['b']}{d['rechts']}")
    I = "I" + ("c" if d["links"] == "[" else "o") + ("c" if d["rechts"] == "]" else "o")
    if d["art"] == "anzahl":
        return ist(a, f"(Finset.{I} ({d['a']} : ℤ) ({d['b']})).card")
    steht(a, f"{d['x']} ∈")
    b = f"by norm_num [Set.mem_{I}]"
    return wahr(a, f"(({d['x']}) : ℝ) ∈ Set.{I} (({d['a']}) : ℝ) (({d['b']}) : ℝ)", b, b)


@pruefer("M2_disjunkt")
def _(a):
    d = a["daten"]
    if d["art"] == "konkret":
        steht(a, f"A = {A.menge(d['A'])}", f"B = {A.menge(d['B'])}")
        return wahr(a, f"{menge(d['A'])} ∩ {menge(d['B'])} = ∅")
    steht(a, d["x"], d["y"])
    return wahr(a, f"∀ A B : Finset ℕ, ({d['x']}) ∩ ({d['y']}) = ∅",
                "by intro A B; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty]; tauto",
                "fun h => by\n  have h1 := h {1} {1}\n  have h2 := h {1} ∅\n  have h3 := h ∅ {1}\n  revert h1 h2 h3\n  decide")


@pruefer("M4_alltag")
def _(a):
    z = a["daten"]["zahlen"]
    if "n" in a["daten"]:
        steht(a, f"binäre {len(z)}-Tupel")
        return ist(a, f"Fintype.card (Fin {len(z)} → Fin 2)", "by simp")
    if [int(x) for x in re.findall(r"\d+", a["frage"])] != z:
        raise Abweichung(a["frage"])
    return ist(a, "Fintype.card (" + " × ".join(f"Fin {x}" for x in z) + ")", "by simp")


@pruefer("R1_abschluss")
def _(a):
    d = a["daten"]
    steht(a, "{" + ", ".join(f"({x}, {y})" for x, y in d["R"]) + "}")
    R, S = paare(d["R"]), paare(d["S"])
    trans = lambda T: f"(∀ p ∈ {T}, ∀ q ∈ {T}, p.2 = q.1 → (p.1, q.2) ∈ {T})"
    out = [(f"{R} ⊆ {S} ∧ {trans(S)} ∧ ∀ T ∈ {S}.powerset, {R} ⊆ T → {trans('T')} → T = {S}", DEC)]
    if d["art"] == "anzahl":
        return out + ist(a, f"{S}.card")
    steht(a, f"({d['p'][0]}, {d['p'][1]}) ∈ R⁺")
    return out + wahr(a, f"{paar(d['p'])} ∈ {S}")


@pruefer("R2_umkehrfunktion")
def _(a):
    d = a["daten"]
    steht(a, f"f(x) = {d['a']}x {'+' if d['b'] > 0 else '−'} {abs(d['b'])}")
    if d["art"] == "wert":
        steht(a, f"f⁻¹({d['y']})")
        return [(f"∀ x : ℝ, {d['a']} * x + ({d['b']}) = {d['y']} ↔ x = {a['loesung']}", "by intro x; constructor <;> intro h <;> linarith")]
    return jede(a, lambda o: f"∀ t : ℝ, (fun x : ℝ => {o}) ({d['a']} * t + ({d['b']})) = t", "by intro t; ring",
                "fun h => absurd (h 0) (by norm_num)")


@pruefer("B4_kisten")
def _(a):
    d = a["daten"]
    voll = lambda n, w: (f"∀ f : Fin {n} → Fin {d['k']}, ∃ c, {w} ≤ (Finset.univ.filter (fun x => f x = c)).card",
                         f"fun f => by\n  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := {w - 1}) f (by simp)\n  exact ⟨c, hc⟩")
    knapp = lambda n, w: (f"∃ f : Fin {n} → Fin {d['k']}, ∀ c, (Finset.univ.filter (fun x => f x = c)).card < {w}",
                          f"⟨fun i => ⟨i.1 % {d['k']}, Nat.mod_lt _ ({DEC})⟩, {DEC}⟩")
    w = a["loesung"]
    if d["art"] == "fach":
        if [int(x) for x in re.findall(r"\d+", a["frage"])] != [d["n"], d["k"]]:
            raise Abweichung(a["frage"])
        return [voll(d["n"], w), knapp(d["n"], w + 1)]
    steht(a, f"in {d['k']} Farben", f"sicher {d['m']} dieselbe")
    return [voll(w, d["m"]), knapp(w - 1, d["m"])]


@pruefer("B5_startwert")
def _(a):
    d, w = a["daten"], a["loesung"]
    if (d["text"], d["lean"]) not in [(t, l) for t, _f, l in A.STARTWERTE]:
        raise Abweichung(d["text"])
    steht(a, d["text"])
    out = [(f"∀ n ∈ Finset.Icc {w} 40, {d['lean']}", DEC)]   # geprüft bis 40, der allgemeine Beweis ist die Induktion selbst
    return out + ([(f"¬ ((fun n : ℕ => {d['lean']}) {w - 1})", DEC)] if w > 1 else [])


@pruefer("G4_adjazenz")
def _(a):
    d = a["daten"]
    steht(a, *d["zeilen"])
    if [z[4:].split() for z in d["zeilen"][1:]] != [[str(x) for x in z] for z in d["M"]]:
        raise Abweichung(a["frage"])
    M = f"({d['M']} : List (List ℕ))"
    if d["art"] == "grad":
        steht(a, f"Knoten {d['i']}?")
        return ist(a, f"({M}.getD {d['i'] - 1} []).sum")
    if d["art"] == "kanten":
        return [(f"({M}.map List.sum).sum = 2 * {a['loesung']}", DEC)]
    steht(a, f"{{{d['i']}, {d['j']}}} ∈ E")
    return wahr(a, f"({M}.getD {d['i'] - 1} []).getD {d['j'] - 1} 0 = 1")


@pruefer("G4_komplement")
def _(a):
    n, E, _G = _graph(a)
    I = f"(Finset.Icc 1 {n})"
    return ist(a, f"(({I} ×ˢ {I}).filter (fun p => p.1 < p.2 ∧ p ∉ {paare(E)})).card")


def _kanten_fin(n, E):
    return f"([{', '.join(f'({x - 1}, {y - 1})' for x, y in E)}] : List (Fin {n} × Fin {n}))"


@pruefer("G2_farben")
def _(a):
    n, E, _G = _graph(a)
    P = lambda k: f"∃ f : Fin {n} → Fin {k}, ∀ e ∈ {_kanten_fin(n, E)}, f e.1 ≠ f e.2"
    return [(P(a["loesung"]), DEC), (f"¬ ({P(a['loesung'] - 1)})", DEC)]


@pruefer("G5_isomorph")
def _(a):
    n, E, _G = _graph(a)
    F = a["daten"]["F"]
    b = "ABCDE"
    steht(a, "{" + ", ".join(f"{{{b[x - 1]}, {b[y - 1]}}}" for x, y in F) + "}")
    beide = lambda K: _kanten_fin(n, sorted([*K, *((y, x) for x, y in K)]))      # jede Kante in beiden Richtungen
    P = (f"∃ f : Fin {n} → Fin {n}, (∀ u v, f u = f v → u = v) ∧ "
         f"∀ u v, decide ((u, v) ∈ {beide(E)}) = decide ((f u, f v) ∈ {beide(F)})")
    p = A._isomorph(n, E, F)                             # Umbenennung als Zeuge; Lean prüft sie nach
    return wahr(a, P, f"⟨![{', '.join(str(x - 1) for x in p)}], {DEC}⟩" if p else DEC)


@pruefer("G2_bipartit")
def _(a):
    n, E, G = _graph(a)
    return behauptung(a, f"{G}.Bipartit", bipartit(n, E, G))


@pruefer("G3_baum")
def _(a):
    if a["daten"]["art"] == "anzahl":
        n = a["daten"]["n"]
        steht(a, f"mit {n} Knoten")
        return [(f"∀ G : Graph ℕ, G.Baum → G.V.card = {n} → G.E.card = {a['loesung']}", "fun G h hn => by have := baum_kanten G h; omega"),
                (f"∃ G : Graph ℕ, G.Baum ∧ G.V.card = {n}",
                 f"⟨wegGraph {n}, baum_ja _ (zusammen_ja _ 1 ({DEC}) (fun v => v - 1) (fun v => v) ({DEC})) ({DEC}), {DEC}⟩")]
    n, E, G = _graph(a)
    z = zusammen(n, E, G)
    if len(E) + 1 != n:
        b = f"baum_nein_anzahl _ ({DEC})"
    elif z[0].startswith("¬"):
        b = f"baum_nein_zusammen _ ({z[1]})"
    else:
        b = f"baum_ja _ ({z[1]}) ({DEC})"
    return [(f"{G}.Baum" if a["loesung"] else f"¬ {G}.Baum", b)]


@pruefer("G3_planar")
def _(a):
    d = a["daten"]
    if d["art"] == "kn":
        return _Kn(a, d["n"])
    if d["art"] == "kmn":
        x, y = d["a"], d["b"]
        steht(a, f"K_{x},{y}")
        return ist(a, f"{graph(x + y, [(i, x + j) for i in range(1, x + 1) for j in range(1, y + 1)])}.E.card")
    raise NichtPruefbar("Planarität und Polyederformel sind nicht formalisiert")


# ---------------------------------------------------------------- Zusatzprüfungen zu nicht geprüften Typen
INDUKTION = {  # Behauptung → (wahr?, Aussage, Beweis); bei falschen Behauptungen die Negation
    "Für alle n ≥ 1 gilt  1 + 2 + … + n = n(n + 1)/2.": (True, "∀ n ≥ 1, summe (fun i => i) n = (n + 1) * n / 2", "gauss_summe'"),
    "Für alle n ≥ 1 gilt  1 + 3 + … + (2n − 1) = n².": (True, "∀ n ≥ 1, summe (fun i => 2 * i - 1) n = n ^ 2", "summe_ungerade"),
    "Für alle n ≥ 0 gilt  2ⁿ ≥ n + 1.": (True, "∀ n : ℕ, 2 ^ n ≥ n + 1",
                                          "fun n => by\n  induction n with\n  | zero => simp\n  | succ k ih => rw [pow_succ]; omega"),
    "Für alle n ≥ 1 gilt  n = n + 1.": (False, "¬ ∀ n ≥ 1, n = n + 1", "fun h => by have := h 1 le_rfl; omega"),
    "Für alle n ≥ 1 ist  n² + n  ungerade.": (False, "¬ ∀ n ≥ 1, ¬ 2 ∣ n ^ 2 + n", "fun h => h 1 le_rfl (by decide)"),
    "Für alle n ≥ 1 gilt  2ⁿ > n².": (False, "¬ ∀ n ≥ 1, 2 ^ n > n ^ 2", "fun h => absurd (h 2 (by norm_num)) (by norm_num)"),
    "Für alle n ≥ 1 ist  n³ − n  durch 3 teilbar.": (True, "∀ n : ℤ, (3 : ℤ) ∣ n ^ 3 - n", zmod_beweis(3)),
}
LUECKEN = {  # Titel in INDUKTIONS_BEWEISE → (Aussage, Beweis)
    "Σᵢ₌₁ⁿ i = n(n+1)/2 für alle n ≥ 1": ("∀ n ≥ 1, summe (fun i => i) n = (n + 1) * n / 2", "gauss_summe'"),
    "Σᵢ₌₁ⁿ (2i−1) = n² für alle n ≥ 1": ("∀ n ≥ 1, summe (fun i => 2 * i - 1) n = n ^ 2", "summe_ungerade"),
    "2ⁿ > n für alle n ≥ 1": ("∀ n ≥ 1, 2 ^ n > n", "fun n _ => Nat.lt_two_pow_self"),
    "n² + n ist gerade für alle n ≥ 0": ("∀ n : ℤ, (2 : ℤ) ∣ n ^ 2 + n", zmod_beweis(2)),
}
AUSNAHMEN = {  # Behauptungen, die bewusst nicht formalisiert sind
    "Alle Pferde haben dieselbe Farbe.": "Scherzbeweis über Pferde; das Spiel fragt nur nach dem Fehler im Induktionsschritt",
}


def zusatz():
    """[(Art, Aussage, Beweis)] für Behauptungen in nicht geprüften Typen. Unbekannte Behauptungen brechen ab."""
    out = []
    for beh, _bew, korrekt, _e in A.INDUKTIONSBEWEISE:
        if beh in AUSNAHMEN:
            if korrekt:
                raise Abweichung(f"Ausnahme „{beh}“ ist im Spiel als korrekt bewiesen gewertet")
            continue
        if beh not in INDUKTION:
            raise Abweichung(f"Unbekannte Behauptung in INDUKTIONSBEWEISE: „{beh}“ – in INDUKTION eintragen oder in AUSNAHMEN begründen")
        w, aus, bew = INDUKTION[beh]
        if korrekt and not w:
            raise Abweichung(f"Im Spiel gilt ein Beweis als korrekt, dessen Behauptung falsch ist: „{beh}“")
        out.append(("Behauptungen in B5_beweis", aus, bew))
    for beh, *_ in A.INDUKTIONS_BEWEISE:
        if beh in AUSNAHMEN:
            continue
        if beh not in LUECKEN:
            raise Abweichung(f"Unbekannte Behauptung in INDUKTIONS_BEWEISE: „{beh}“ – in LUECKEN eintragen oder in AUSNAHMEN begründen")
        out.append(("Behauptungen in B5_ordnen", *LUECKEN[beh]))
    return out


def zusatz_satz(a):
    """L1_satz_formel, L1_formel_satz: Nur die Lösung hat eine zur richtigen Formel äquivalente Formel."""
    opt = a["daten"]["opt"]
    f = a["daten"]["formel"]
    vs = A.variablen(f, *opt)
    return jede(a, lambda o: f"Aequivalent {formel(f, vs)} {formel(o, vs)}")


def liste_pruefen():
    """Jeder Typ steht in genau einer Liste."""
    beide = set(PRUEFER) & set(NICHT_GEPRUEFT)
    fehlt = set(A.GEN) - set(PRUEFER) - set(NICHT_GEPRUEFT)
    fremd = (set(PRUEFER) | set(NICHT_GEPRUEFT)) - set(A.GEN)
    if beide or fehlt or fremd:
        raise Abweichung("Liste der Aufgabentypen in lean_saetze.py unvollständig: " + "; ".join(
            f"{t}: {', '.join(sorted(m))}" for t, m in (("weder geprüft noch begründet", fehlt), ("in beiden Listen", beide), ("gibt es im Spiel nicht", fremd)) if m))
