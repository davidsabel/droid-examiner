"""Fachbegriffe / Sprechweisen wie im Skript: (Welt, Begriff, Beschreibung bzw. Symbol)."""

BEGRIFFE = [
    # Logik
    ("logik", "Negation", "¬A – „nicht A“"),
    ("logik", "Konjunktion", "A ∧ B – „A und B“"),
    ("logik", "Disjunktion", "A ∨ B – „A oder B“"),
    ("logik", "Implikation", "A → B – „wenn A, dann B“"),
    ("logik", "Äquivalenz", "A ↔ B – „A genau dann, wenn B“"),
    ("logik", "Tautologie", "Formel, die unter jeder Belegung wahr ist"),
    ("logik", "Kontradiktion", "Formel, die unter keiner Belegung wahr ist"),
    ("logik", "erfüllbar", "Formel, die unter mindestens einer Belegung wahr ist"),
    ("logik", "Allquantor", "∀ – „für alle“"),
    ("logik", "Existenzquantor", "∃ – „es gibt (mindestens) ein“"),
    ("logik", "Quantor", "Oberbegriff für ∀ und ∃"),
    # Mengen
    ("mengen", "Element", "x ∈ M – x ist in der Menge M enthalten"),
    ("mengen", "Teilmenge", "A ⊆ B – jedes Element von A ist auch in B"),
    ("mengen", "echte Teilmenge", "A ⊊ B – A ⊆ B und A ≠ B"),
    ("mengen", "Schnitt", "A ∩ B – alle Elemente, die in A und in B sind"),
    ("mengen", "Vereinigung", "A ∪ B – alle Elemente, die in A oder in B sind"),
    ("mengen", "Differenz", "A \\ B – alle Elemente von A, die nicht in B sind"),
    ("mengen", "Komplement", "Alle Elemente der Grundmenge, die nicht in A sind"),
    ("mengen", "Kreuzprodukt", "A × B – alle geordneten Paare (a, b) mit a ∈ A, b ∈ B (auch: kartesisches Produkt)"),
    ("mengen", "Potenzmenge", "P(A) – die Menge aller Teilmengen von A"),
    ("mengen", "Mächtigkeit", "Die Anzahl der Elemente von A, geschrieben |A|"),
    ("mengen", "leere Menge", "∅ – die Menge ohne Elemente"),
    # Relationen & Funktionen
    ("relationen", "Relation", "Eine Teilmenge von A × B"),
    ("relationen", "reflexiv", "Jedes Element steht zu sich selbst in Relation: (a, a) ∈ R"),
    ("relationen", "symmetrisch", "Aus (a, b) ∈ R folgt (b, a) ∈ R"),
    ("relationen", "transitiv", "Aus (a, b) ∈ R und (b, c) ∈ R folgt (a, c) ∈ R"),
    ("relationen", "Äquivalenzrelation", "Relation, die reflexiv, symmetrisch und transitiv ist"),
    ("relationen", "Funktion", "Relation f ⊆ M × N mit genau einem f(x) für jedes x ∈ M"),
    ("relationen", "Definitionsbereich", "Bei f : M → N die Menge M"),
    ("relationen", "Wertebereich", "Bei f : M → N die Menge N"),
    ("relationen", "Bildbereich", "{ f(x) | x ∈ M } – alle tatsächlich getroffenen Werte"),
    ("relationen", "injektiv", "Verschiedene x werden auf verschiedene f(x) abgebildet"),
    ("relationen", "surjektiv", "Jedes Element des Wertebereichs wird getroffen"),
    ("relationen", "bijektiv", "injektiv und surjektiv"),
    ("relationen", "Umkehrfunktion", "f⁻¹ : N → M zu einer bijektiven Funktion f : M → N"),
    ("relationen", "endlich", "Menge mit n Elementen für ein n ∈ ℕ"),
    ("relationen", "abzählbar unendlich", "Unendliche Menge, die man bijektiv auf ℕ abbilden kann"),
    ("relationen", "abzählbar", "Endlich oder abzählbar unendlich"),
    ("relationen", "überabzählbar", "Unendlich, aber nicht abzählbar – z. B. ℝ"),
    ("relationen", "gleichmächtig", "Zwei Mengen, zwischen denen es eine Bijektion gibt"),
    # Beweise
    ("beweise", "vollständige Induktion", "Beweis für alle n: Induktionsbasis + Induktionsschritt"),
    ("beweise", "Induktionsbasis", "Man zeigt die Aussage für den kleinsten Wert, z. B. A(1)"),
    ("beweise", "Induktionshypothese", "Die Annahme, dass A(n) für ein festes n gilt"),
    ("beweise", "Induktionsschritt", "Man zeigt: aus A(n) folgt A(n + 1)"),
    ("beweise", "Kontraposition", "Statt A → B zeigt man ¬B → ¬A"),
    ("beweise", "Widerspruchsbeweis", "Man nimmt das Gegenteil an und folgert etwas Falsches"),
    ("beweise", "Fallunterscheidung", "Man zeigt die Aussage getrennt in Fällen, die alles abdecken"),
    ("beweise", "Gegenbeispiel", "Ein Beispiel, das eine Aussage widerlegt"),
    # Graphen
    ("graphen", "Knoten", "Die Punkte eines Graphen (Menge V)"),
    ("graphen", "Kanten", "Die Verbindungen eines Graphen (Menge E)"),
    ("graphen", "ungerichteter Graph", "Kanten sind Mengen {u, v} – ohne Richtung"),
    ("graphen", "gerichteter Graph", "Kanten sind Paare (u, v) – mit Richtung (Pfeile)"),
    ("graphen", "Grad eines Knotens", "deg(v) – die Anzahl der Kanten an v"),
    ("graphen", "Nullgraph", "Graph mit n Knoten und leerer Kantenmenge"),
    ("graphen", "vollständiger Graph", "Kₙ – jeder Knoten ist mit jedem anderen verbunden"),
    ("graphen", "zusammenhängend", "Zwischen je zwei Knoten gibt es einen Weg"),
    ("graphen", "Baum", "Zusammenhängender Graph ohne Kreis"),
    ("graphen", "bipartit", "Knoten zweifarbig färbbar, jede Kante verbindet verschiedene Farben"),
    ("graphen", "planar", "Ohne Kantenüberschneidungen in der Ebene zeichenbar"),
    ("graphen", "Eulertour", "Geschlossener Weg, der jede Kante genau einmal benutzt"),
    ("graphen", "offener Eulerweg", "Eulerweg mit verschiedenem Anfangs- und Endknoten"),
    # Algebra
    ("algebra", "assoziativ", "(a ∘ b) ∘ c = a ∘ (b ∘ c)"),
    ("algebra", "kommutativ", "a ∘ b = b ∘ a"),
    ("algebra", "neutrales Element", "e mit e ∘ a = a ∘ e = a für alle a"),
    ("algebra", "inverses Element", "a⁻¹ mit a ∘ a⁻¹ = a⁻¹ ∘ a = e"),
    ("algebra", "Gruppe", "Assoziativ, mit neutralem Element und Inversen zu allen Elementen"),
    ("algebra", "abelsche Gruppe", "Gruppe, deren Verknüpfung kommutativ ist"),
]

# Begriffe, die sich überschneiden (Ober-/Unterbegriff): nie gegeneinander als Ablenker anbieten
KONFLIKTE = [{"abzählbar", "abzählbar unendlich", "endlich"}, {"Teilmenge", "echte Teilmenge"},
             {"Gruppe", "abelsche Gruppe"}, {"Quantor", "Allquantor", "Existenzquantor"},
             {"Relation", "Funktion", "Äquivalenzrelation"}, {"vollständige Induktion", "Induktionsschritt", "Induktionsbasis"},
             {"Wertebereich", "Bildbereich"}, {"bijektiv", "injektiv", "surjektiv"}]


def ablenker_ok(richtig, anderer):
    return not any(richtig in k and anderer in k for k in KONFLIKTE)
