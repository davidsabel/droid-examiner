"""Baut englisch_texte.py aus englisch.tsv (eine Zeile: deutsch TAB englisch; ⏎ = Zeilenumbruch, {} = Platzhalter, ⦃⦄ = echte Klammern).

Aufruf: python3 englisch_bauen.py            → englisch_texte.py neu schreiben
        python3 englisch_bauen.py --fehlend  → Texte im Programm, die in englisch.tsv noch fehlen
"""
import ast
import os
import re
import sys

HIER = os.path.dirname(os.path.abspath(__file__))
WORT = re.compile(r"[A-Za-zÄÖÜäöüß]{2,}")


def paare():
    with open(os.path.join(HIER, "englisch.tsv"), encoding="utf-8") as f:
        return [z.rstrip("\n").split("\t") for z in f if "\t" in z]


def vorlage(n):
    """Konstante, f-String oder Summe davon → Text mit {} für das Eingesetzte; sonst None."""
    if isinstance(n, ast.Constant) and isinstance(n.value, str):
        return n.value.replace("{", "⦃").replace("}", "⦄")
    if isinstance(n, ast.JoinedStr):
        return "".join(vorlage(v) if isinstance(v, ast.Constant) else "{}" for v in n.values)
    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Add):
        a, b = vorlage(n.left), vorlage(n.right)
        return None if a is None and b is None else (a if a is not None else "{}") + (b if b is not None else "{}")
    return None


def texte_im_programm():
    out = {}
    for m in ("spiel", "aufgaben", "welten", "erklaerungen", "begriffe"):
        with open(os.path.join(HIER, m + ".py"), encoding="utf-8") as f:
            baum = ast.parse(f.read())
        doku = {id(x.body[0].value) for x in ast.walk(baum) if isinstance(x, (ast.FunctionDef, ast.ClassDef, ast.Module))
                and x.body and isinstance(x.body[0], ast.Expr)}

        def geh(n):
            if id(n) in doku:
                return
            s = vorlage(n) if isinstance(n, (ast.Constant, ast.JoinedStr, ast.BinOp)) else None
            if s is None:
                for c in ast.iter_child_nodes(n):
                    geh(c)
                return
            if WORT.search(s):
                out.setdefault(s, f"{m}.py:{n.lineno}")
            for c in ast.walk(n):
                if isinstance(c, ast.FormattedValue):
                    geh(c.value)
        geh(baum)
    return out


def ist_kennung(s):
    return re.fullmatch(r"[a-z0-9_./\\:{}%#()|-]+", s) or re.fullmatch(r"[A-Z]\w*_[\w{}]+( [A-Z]\w*_[\w{}]+)*", s) \
        or re.fullmatch(r"[\w./{}-]+\.(png|ogg|mp4|json|ttf|jpg)", s) or re.match(r"\d\d-|https?:", s)


def fehlend():
    da = {p[0] for p in paare()}
    return {s: wo for s, wo in texte_im_programm().items() if s.replace("\n", "⏎") not in da and not ist_kennung(s)}


if __name__ == "__main__":
    if "--fehlend" in sys.argv:
        for s, wo in fehlend().items():
            print(wo, "|", s.replace("\n", "⏎"))
    else:
        with open(os.path.join(HIER, "englisch_texte.py"), "w", encoding="utf-8") as f:
            f.write('"""Erzeugt von englisch_bauen.py aus englisch.tsv – nicht von Hand ändern."""\nTEXTE = {\n')
            for d, e in paare():
                f.write(f"    {d.replace('⏎', chr(10))!r}: {e.replace('⏎', chr(10))!r},\n")
            f.write("}\n")
