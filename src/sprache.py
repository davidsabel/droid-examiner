"""Englische Fassung: übersetzt deutsche Texte erst beim Zeichnen (siehe spiel.txt, umbrechen, Schrift).

Das Spiel rechnet überall mit den deutschen Texten weiter. T(s) sucht: ganzer Text, dann Vorlagen mit Platzhaltern
(aus den f-Strings des Programms), dann Zeilen und Sätze einzeln. Texte: englisch.tsv → englisch_bauen.py.
"""
import re

AN = [False]                                             # Liste, damit alle Module denselben Schalter sehen
_VORLAGEN, _GENAU, _GROSS, _CACHE = [], {}, {}, {}
DEUTSCH = re.compile(r"[ÄÖÜäöüß„]|\b(?:und|oder|nicht|ist|sind|der|die|das|den|dem|ein|eine|einen|einem|einer|mit|von|für|auf|zu|wenn|dann|"
                     r"gilt|haben|keine?|kein|alle[rs]?|jede[rsmn]?|wie|viele|nur|aber|aus|bei|durch|wahr|falsch|Menge|Knoten|Kanten?|Grad|Zusammen|Paare?|Gras|"
                     r"gerade|Gruppe|Beweis|Annahme|Zeile|noch|schon|genau|Sei|Seien|muss|du|ich|es|im|zum|zur|Farben|teilbar|Frage|Aufgaben?)\b")
BRAUCHT = re.compile(r"[A-Za-zÄÖÜäöüß]{2}|(?<![A-Za-z])w(?![A-Za-z])")


class En(str):
    """Schon übersetzter Text: wird nicht noch einmal übersetzt, auch nicht in Stücken."""
    __slots__ = ()

    def __getitem__(self, i):
        return En(str.__getitem__(self, i))

    def __add__(self, b):
        return En(str.__add__(self, T(b)))

    def strip(self, *a):
        return En(str.strip(self, *a))

    def split(self, *a, **k):
        return [En(t) for t in str.split(self, *a, **k)]


_TIEF = str.maketrans("0123456789nmp", "₀₁₂₃₄₅₆₇₈₉ₙₘₚ")
SATZ = r"(?<!bzw\.)(?<!\bz\.)(?<!B\.)(?<!\d\.)(?<=[.?!…])( +)(?=[A-ZÄÖÜ„(∀∃|{0-9])"


def _index(x):
    """Wie aufgaben.py: ℤ_5 → ℤ₅; bei Platzhaltern fällt nur der Unterstrich weg."""
    x = re.sub(r"([ℤKC])_\{\}", r"\1{}", x)
    return re.sub(r"([ℤKC])_(\d+(?:,\d+)?|[mnp])", lambda m: m.group(1) + m.group(2).translate(_TIEF), x)


_WORTE = set()                                           # alle Wörter der englischen Texte


def sauber(e):
    """Ist e ganz englisch? Kein typisch deutsches Wort und nur Wörter, die in den englischen Texten vorkommen."""
    return not DEUTSCH.search(e) and all(w.lower() in _WORTE for w in re.findall(r"[A-Za-zÄÖÜäöüß]{3,}", e))


def _laden():
    from englisch_texte import TEXTE
    alle = {_index(d): _index(e) for d, e in TEXTE.items()}
    for d, e in list(alle.items()):                      # mehrere Sätze: auch jeden Satz einzeln kennen
        ds, es = re.split(SATZ, d)[::2], re.split(SATZ, e)[::2]
        if len(ds) == len(es) > 1:
            for a, b in zip(ds, es):
                if a.count("{") == b.count("{") and not re.search(r"\{\w\}", e):
                    alle.setdefault(a, b)
        if d.count("|") == e.count("|") == 1 and re.search(r"\w\|\w", d):     # Abspann: Rolle|Name
            for a, b in zip(d.split("|"), e.split("|")):
                alle.setdefault(a, b)
        if d != d.strip():
            alle.setdefault(d.strip(), e.strip())
    for d, e in alle.items():
        echt = lambda x: x.replace("⦃", "{").replace("⦄", "}")
        platz = "{}" in d
        if not platz:
            _GENAU[echt(d)] = echt(e)
            _GROSS[echt(d).upper()] = echt(e).upper()
        if platz or re.search(r"⦃\w⦄", d):               # ⦃a⦄ kann auch ein Platzhalter von str.format sein
            muster, namen, n = "", [], 0
            teile = re.split(r"(\{\}|⦃\w⦄)", d)
            for i, teil in enumerate(teile):
                if teil == "{}":                         # mehrere Zeilen nur, wo der Platzhalter allein in seiner Zeile steht
                    vor, nach = "".join(teile[:i]), "".join(teile[i + 1:])
                    frei = not vor or not nach or vor[-1] == "\n" and nach[0] == "\n"
                    muster += f"(?P<g{n}>.*?)" if frei else f"(?P<g{n}>[^\\n]*?)"
                    n += 1
                elif re.fullmatch(r"⦃\w⦄", teil):
                    nm = "n_" + teil[1]
                    muster += f"(?P={nm})" if nm in namen else f"(?P<{nm}>.+?)"
                    namen.append(nm)
                else:
                    muster += re.escape(echt(teil))
            stuecke = [echt(t) for t in re.split(r"\{\}|⦃\w⦄", d)]
            buchst = sum(c.isalpha() for t in stuecke for c in t)
            _VORLAGEN.append((-buchst, max(stuecke, key=len), re.compile(muster, re.S), e, d))
    for e in alle.values():
        _WORTE.update(w.lower() for w in re.findall(r"[A-Za-zÄÖÜäöüß]{3,}", e))
    _VORLAGEN.sort(key=lambda v: v[:2])


def _einsetzen(e, m, tiefe):
    """Englische Vorlage füllen: {} der Reihe nach, {2} nach Nummer, {s} = Mehrzahl-s, ⦃a⦄ nach Name."""
    nr = [0]
    g = m.groupdict()

    def eins(t):
        t = t.group(0)
        if t[0] == "⦃":
            return _t(g["n_" + t[1]], tiefe + 1)
        k = t[1:-1]
        if k.isdigit():
            return _t(g["g" + k], tiefe + 1)
        wert = g[f"g{nr[0]}"]
        nr[0] += 1
        return ("s" if wert else "") if k == "s" else _t(wert, tiefe + 1)
    namen = {k[2:] for k in g if k.startswith("n_")}
    out = re.sub(r"\{\w?\}|⦃(?:" + ("|".join(namen) or "§") + ")⦄", eins, e)
    return out.replace("⦃", "{").replace("⦄", "}")


def _genau(s):
    e = _GENAU.get(s)
    if e is not None:
        return e
    if s[-1:] == "." and len(s) > 3:                     # Satzpunkt angehängt
        e = _genau(s[:-1])
        if e is not None:
            return e + "."
    if s[:1].isalpha():                                  # „draußen …“ ↔ „Draußen …“
        e = _GENAU.get(s[0].swapcase() + s[1:])
        if e is not None and len(s) > 2:
            return (e[:1].upper() if s[0].isupper() else e[:1].lower()) + e[1:]
        if s.isupper() and len(s) > 2:
            return _GROSS.get(s)
    return None


def _t(s, tiefe=0):
    if not s or not BRAUCHT.search(s):
        return _GENAU.get(s, s)                          # z. B. 2,5 → 2.5
    kern = s.strip(" ")
    e = _genau(s)
    if e is None and kern != s:
        e = _genau(kern)
        e = None if e is None else s.replace(kern, e, 1)
    if e is not None:
        return e
    bestes = None
    if tiefe < 6:
        for _, stueck, muster, en, _d in _VORLAGEN:
            if stueck in s:
                m = muster.fullmatch(s)
                if m:
                    e = _einsetzen(en, m, tiefe)
                    if s[0].isupper() and e[:1].islower() and s.rstrip()[-1:] in ".?!" and not re.match(r"[a-z]\b", e):
                        e = e[0].upper() + e[1:]         # ganzer Satz: groß anfangen
                    if sauber(e):
                        return e
                    if bestes is None:
                        bestes = e
    for trenner in ("\n", "   ", ". ", "; ", "  ", ": ", ", ", " · ", " = ", " "):     # in Stücke zerlegen, jedes für sich
        teile = re.split(SATZ, s) if trenner == ". " else s.split(trenner, 1 if trenner == ": " else -1)
        if len(teile) > 1 and tiefe < 8:
            e = ("" if trenner == ". " else trenner).join(_t(t, max(tiefe + 1, 6) if trenner == " " else tiefe + 1) for t in teile)
            if sauber(e):
                return e
            if bestes is None and e != s:
                bestes = e
    if re.fullmatch(r"[\w\s(){},→∈=·≤≥<>+−|-]+", s) and not re.search(r"[A-Za-zÄÖÜäöüß]{3,} [A-Za-zÄÖÜäöüß]{3,}", s):     # Mengen und Paare aus Wörtern
        e = re.sub(r"[A-Za-zÄÖÜäöüß]{3,}", lambda m: _genau(m.group(0)) or m.group(0), s)
        if sauber(e) and e != s:
            return e
    if bestes is not None:
        return bestes
    s = s.replace("ggT", "gcd")
    if re.search(r"[A-Za-zÄÖÜäöüß]{3}", s) or DEUTSCH.search(s):
        return s
    return re.sub(r"(?<![A-Za-z])w(?![A-Za-z])", "t", s) if re.fullmatch(r"[|\s]*w[|\s?.!]*|[¬∧∨→↔=\s.wf]+|.*(?:= ?|\| +)w\b.*|[wf]{2}|[wf](?:[ ,]+[wf])+", s, re.S) else re.sub(
        r"^([wf]{2})$", lambda m: m.group(0).replace("w", "t"), s)


def T(s):
    if not AN[0] or not s or s.__class__ is En or not isinstance(s, str):
        return s
    e = _CACHE.get(s)
    if e is None and "\u00a0" in s:                     # geschützte Leerzeichen nur behalten, wenn es nichts zu übersetzen gibt
        e = T(s.replace("\u00a0", " "))
        e = _CACHE[s] = En(s) if e == s.replace("\u00a0", " ") else e
    if e is None:
        if not _GENAU:
            _laden()
        if len(_CACHE) > 4000:
            _CACHE.clear()
        e = _CACHE[s] = En(re.sub(r"(\d) %", r"\1%", _t(s)))      # 80 % → 80%
    return e
