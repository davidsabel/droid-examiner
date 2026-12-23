"""Erklär-Einheiten: kurze animierte Tafel-Vorträge von LEMMA, Folie für Folie.

Jede Folie: (Titel, [Zeilen], Bild).  Die Zeilen erscheinen nacheinander; Bild ist eine animierte
Skizze (siehe spiel.ErklaerBild) oder None.  Zuordnung Level → Einheit über ZU_LEVEL.
"""

EINHEITEN = {
    "junktoren": ("Junktoren", [
        ("Die Junktoren", [
            "¬A (nicht): dreht den Wahrheitswert um.",
            "A ∧ B (und): nur wahr, wenn beide wahr sind.",
            "A ∨ B (oder): wahr, wenn mindestens eins wahr ist.",
            "A → B (wenn, dann): nur falsch, wenn A wahr und B falsch ist.",
            "A ↔ B (genau dann, wenn): wahr, wenn beide gleich sind.",
        ], "junktoren"),
        ("Vom Satz zur Formel", [
            "Erst die Aussagen benennen, dann die Verbindungswörter übersetzen.",
            "„Wenn A, dann B“ und „B, falls A“:  A → B.",
            "„A nur dann, wenn B“:  auch A → B!",
            "„Weder A noch B“:  ¬A ∧ ¬B.",
            "„Entweder A oder B“:  A ⊕ B. Genau eins ist wahr.",
        ], "r_satz"),
    ]),
    "gesetze": ("Formeln umformen", [
        ("Die wichtigsten Gesetze", [
            "De Morgan:  ¬(A ∧ B) ≡ ¬A ∨ ¬B  und  ¬(A ∨ B) ≡ ¬A ∧ ¬B.",
            "Implikation auflösen:  A → B ≡ ¬A ∨ B.",
            "Distributivgesetz:  A ∧ (B ∨ C) ≡ (A ∧ B) ∨ (A ∧ C).",
            "Absorption:  A ∨ (A ∧ B) ≡ A  und  A ∧ (A ∨ B) ≡ A.",
            "Doppelte Negation:  ¬¬A ≡ A.",
        ], "r_demorgan"),
        ("Vereinfachen Schritt für Schritt", [
            "1. Pfeile auflösen.",
            "2. Negationen mit De Morgan nach innen ziehen.",
            "3. Doppelte Negationen streichen.",
            "4. Gemeinsames ausklammern, dann wegfallen lassen, was immer w ist.",
            "Schreib zu jedem Schritt das Gesetz dazu!",
        ], "r_vereinfachen"),
    ]),
    "quantoren": ("Quantoren", [
        ("Für alle und es gibt", [
            "∀x: P(x) heißt: P(x) gilt für jedes x.",
            "∃x: P(x) heißt: P(x) gilt für mindestens ein x.",
            "∀ widerlegen: ein Gegenbeispiel.  ∃ zeigen: ein Beispiel.",
            "Die Reihenfolge zählt! ∀x ∃y: Jedes x darf sein eigenes y haben.",
            "∃y ∀x: Ein einziges y muss für alle x passen.",
        ], "quantoren"),
        ("Verneinen", [
            "Die Negation wandert von links nach rechts durch.",
            "Dabei wird aus ∀ ein ∃ und aus ∃ ein ∀.",
            "Ganz am Ende wird die Aussage selbst verneint.",
            "Aus < wird dabei ≥, nicht >!",
        ], "r_quantor"),
        ("Quantoren auseinanderziehen", [
            "∀ passt zu ∧:  ∀x: (P(x) ∧ Q(x)) ≡ (∀x: P(x)) ∧ (∀x: Q(x)).",
            "∃ passt zu ∨:  ∃x: (P(x) ∨ Q(x)) ≡ (∃x: P(x)) ∨ (∃x: Q(x)).",
            "Verboten: ∀ über ∨. Jede Zahl ist gerade oder ungerade. Aber weder sind alle gerade noch alle ungerade.",
            "Verboten: ∃ über ∧. Es gibt gerade und es gibt ungerade Zahlen. Aber keine ist beides.",
        ], "verteilen"),
    ]),
    "mengen": ("Mengen", [
        ("∈ oder ⊆?", [
            "x ∈ M: x ist ein Element, liegt also direkt in M.",
            "A ⊆ M: Jedes Element von A liegt in M.",
            "Trick: Für ⊆ die äußeren Klammern wegdenken und jedes Element prüfen.",
            "Die leere Menge ist Teilmenge von jeder Menge.",
        ], "r_element"),
        ("Mengenbeschreibung durch Eigenschaft", [
            "Aufzählend: {1, 3, 5, …}.",
            "Durch Eigenschaft: {x ∈ M | P(x)} sind alle x aus M, die P(x) erfüllen. Lies | als „mit der Eigenschaft“.",
            "Erweitert: {h(x) | x ∈ X, P(x)}. Hier wird h auf jedes passende x angewendet.",
            "Reihenfolge und Wiederholungen sind egal: {1, 2} = {2, 1, 1}.",
            "Potenzmenge P(M): alle Teilmengen von M. Das sind 2^|M| viele.",
        ], "r_schreibweise"),
        ("Operationen", [
            "Vereinigung A ∪ B: in A oder in B (oder in beiden).",
            "Schnitt A ∩ B: in A und in B.",
            "Differenz A \\ B: in A, aber nicht in B.",
            "Komplement A̅ = U \\ A: alles aus der Grundmenge U, was nicht in A liegt.",
        ], "operationen"),
        ("Teilmengeneigenschaft beweisen", [
            "Ziel: A ⊆ B. Das heißt: Wenn x ∈ A, dann x ∈ B.",
            "Anfang: „Sei x ∈ A.“  Ende: „Also x ∈ B.“",
            "Verknoten: ∪ heißt oder, ∩ heißt und. Dann hilft die Logik.",
            "Für A = B brauchst du beide Richtungen: A ⊆ B und B ⊆ A.",
        ], "g_teilmenge"),
        ("Intervalle", [
            "[a, b]: alle x ∈ ℝ mit a ≤ x ≤ b. Beide Ränder gehören dazu.",
            "(a, b): alle x ∈ ℝ mit a < x < b. Kein Rand gehört dazu.",
            "(a, b] und [a, b): nur der Rand an der eckigen Klammer gehört dazu.",
        ], "r_intervall"),
        ("Disjunkte Mengen", [
            "M und N heißen disjunkt, wenn sie kein gemeinsames Element haben.",
            "Also genau dann, wenn M ∩ N = ∅ gilt.",
            "A \\ B und B sind immer disjunkt.",
        ], "r_disjunkt"),
    ]),
    "induktion": ("Vollständige Induktion", [
        ("Die Idee: Dominosteine", [
            "Ziel: A(n) gilt für alle n ≥ 1.",
            "Unendlich viele Fälle – einzeln geht das nicht.",
            "Trick: Wie bei Dominosteinen genügen zwei Dinge:",
            "1. Der erste Stein fällt.",
            "2. Wenn ein Stein fällt, fällt auch der nächste.",
        ], "domino"),
        ("Das Gerüst", [
            "Induktionsbasis (IB): Zeige A(1).",
            "Induktionsschritt (IS): Sei n ∈ ℕ beliebig.",
            "Im Schritt kommt zuerst die Induktionshypothese (IH): A(n) gilt.",
            "Damit zeigst du: Dann gilt auch A(n + 1).",
            "Der Schritt MUSS die IH benutzen – sonst ist es keine Induktion!",
        ], "g_induktion"),
        ("Summenzeichen und Produktzeichen", [
            "Σ heißt: alles addieren.  Π heißt: alles multiplizieren.",
            "i läuft von der unteren bis zur oberen Grenze.",
            "Beispiel:  Πᵢ₌₁ⁿ i = 1 · 2 · … · n = n!",
            "Der Trick im Induktionsschritt: das letzte Glied abspalten.",
            "Σᵢ₌₁ⁿ⁺¹ i = Σᵢ₌₁ⁿ i + (n+1)",
            "Πᵢ₌₁ⁿ⁺¹ i = (Πᵢ₌₁ⁿ i) · (n+1)",
        ], "zeichen"),
        ("Beispiel: Σᵢ₌₁ⁿ i = n(n+1)/2", [
            "IB: Für n = 1 ist Σᵢ₌₁¹ i = 1 und 1·2/2 = 1. ✓",
            "IS: Sei n ∈ ℕ.  IH: Es gelte Σᵢ₌₁ⁿ i = n(n+1)/2.",
            "Abspalten:  Σᵢ₌₁ⁿ⁺¹ i = Σᵢ₌₁ⁿ i + (n+1)",
            "IH einsetzen:  = n(n+1)/2 + (n+1)",
            "Zusammenfassen:  = (n(n+1) + 2(n+1))/2 = (n+1)(n+2)/2. ✓",
        ], "summe"),
        ("Anderer Startwert", [
            "Manche Aussagen gelten erst ab einem Startwert n₀.",
            "Dann ist die Induktionsbasis A(n₀) statt A(1).",
            "Im Induktionsschritt darfst du n ≥ n₀ benutzen.",
        ], "r_start"),
    ]),
    "schubfach": ("Schubfachprinzip", [
        ("Socken und Kisten", [
            "Verteile n Gegenstände auf k Schubfächer.",
            "Ist n > k, dann liegen in einem Fach mindestens 2.",
            "Allgemein: Bei n > m·k Gegenständen liegen in einem Fach mehr als m.",
            "Beispiel: 3·4 + 1 = 13 Socken in 4 Kisten → eine Kiste hat ≥ 4.",
        ], "schubfach"),
        ("Typische Klausurfrage", [
            "„Wie viele Leute braucht man, damit zwei im selben Monat Geburtstag haben?“",
            "Schubfächer = 12 Monate, Gegenstände = Leute.",
            "Mit 12 Leuten geht es noch schief (jeder ein anderer Monat).",
            "Mit 13 Leuten klappt es garantiert:  13 > 12.",
        ], "schubfach"),
    ]),
    "sieb": ("Siebformel", [
        ("Zwei Mengen", [
            "|A ∪ B| = |A| + |B| − |A ∩ B|",
            "Warum minus? Die Elemente in A ∩ B zählen wir sonst doppelt.",
            "Beispiel: 20 mögen Kaffee, 15 Tee, 5 beides → 20 + 15 − 5 = 30.",
        ], "venn2"),
        ("Drei Mengen", [
            "|A ∪ B ∪ C| = |A| + |B| + |C|",
            "  − |A ∩ B| − |A ∩ C| − |B ∩ C|",
            "  + |A ∩ B ∩ C|",
            "Die Mitte wurde 3× addiert und 3× abgezogen – also einmal wieder dazu.",
            "Klausur-Tipp: Erst alle 7 Zahlen aus dem Text heraussuchen, dann einsetzen!",
        ], "venn3"),
        ("Klausur-Tipp: Formel umstellen", [
            "Manchmal ist nach etwas anderem gefragt, z. B. nach |A ∩ B|.",
            "Dann stellst du um:  |A ∩ B| = |A| + |B| − |A ∪ B|.",
            "Beispiel: 30 Leute, jeder mag Kaffee oder Tee. 20 mögen Kaffee, 15 Tee.",
            "Beides mögen 20 + 15 − 30 = 5.",
            "Genauso:  |A| = |A ∪ B| − |B| + |A ∩ B|.",
            "Bei drei Mengen: Bekanntes einsetzen, nach dem Gesuchten auflösen.",
        ], "umstellen"),
    ]),
    "produkt": ("Produktformel", [
        ("Unabhängige Wahlen multiplizieren", [
            "Ein Handy: 3 Farben und 2 Speichergrößen.",
            "Zu jeder Farbe gibt es jede Speichergröße: 3 · 2 = 6 Varianten.",
            "Allgemein:  |A × B| = |A| · |B|.",
            "Bei mehr Wahlen einfach weiter multiplizieren:  |A × B × C| = |A|·|B|·|C|.",
        ], "baum"),
        ("Optionale Extras: die Potenzmenge", [
            "Eine Pizza mit 3 optionalen Extras: Käse, Oliven, Zwiebeln.",
            "Jedes Extra: ja oder nein. Also 2 · 2 · 2 = 2³ = 8 Varianten.",
            "Jede Variante ist eine Teilmenge der Extras. Auch ∅ zählt: ohne alles!",
            "Alle Teilmengen zusammen sind die Potenzmenge P(M). Es gilt |P(M)| = 2^|M|.",
            "Kombiniert: 4 Größen und 3 optionale Extras ergeben 4 · 2³ = 32 Pizzen.",
        ], "extras"),
    ]),
    "wahrheitstafel": ("Wahrheitstafeln", [
        ("Alle Belegungen durchgehen", [
            "Bei n Variablen gibt es 2ⁿ Belegungen (Zeilen).",
            "Für jede Zeile: von innen nach außen auswerten.",
            "A → B ist nur falsch, wenn A wahr und B falsch ist.",
            "A ↔ B ist wahr, wenn beide gleich sind.",
        ], "wahrheit"),
        ("Tautologie, erfüllbar, Kontradiktion", [
            "Tautologie: letzte Spalte überall w.",
            "Erfüllbar: mindestens ein w.",
            "Kontradiktion (unerfüllbar): überall f.",
            "Äquivalent: zwei Formeln haben dieselbe letzte Spalte.",
        ], "wahrheit"),
        ("Schaltungen", [
            "Und-Gatter: Am Ausgang liegt nur w, wenn beide Eingänge w sind.",
            "Oder-Gatter: Am Ausgang liegt w, wenn mindestens ein Eingang w ist.",
            "Nicht: dreht w und f um.",
            "Das äußerste ∧ oder ∨ der Formel ist das letzte Gatter vor dem Ausgang.",
        ], "gatter"),
        ("Rätsel lösen: Modelle suchen", [
            "Für jede Person eine Variable: w heißt „war es“.",
            "Jeden Hinweis als Formel schreiben.",
            "Wer es nicht war, sagt die Wahrheit: ¬B → ¬M.",
            "Eine Belegung suchen, die alle Formeln wahr macht. Sie heißt Modell.",
        ], "r_detektiv"),
    ]),
    "beweisarten": ("Beweisarten", [
        ("Direkter Beweis", [
            "Ziel: F → G. Aus der Voraussetzung F folgern wir G.",
            "Anfang hinschreiben: „Sei F erfüllt.“",
            "Ende hinschreiben: „Also gilt G.“ Dazwischen Platz lassen.",
            "Definitionen einsetzen: oben vorwärts, unten rückwärts.",
            "In der Mitte verknoten: Eine Rechnung verbindet beide Enden.",
        ], "g_direkt"),
        ("Kontraposition", [
            "Statt F → G zeigen wir ¬G → ¬F. Das ist gleichwertig.",
            "Beispiel: n² ungerade → n ungerade.",
            "Wir zeigen: n gerade → n² gerade.",
            "Anfang: „Sei ¬G erfüllt.“  Ende: „Also gilt ¬F.“",
            "Dazwischen verknoten wie beim direkten Beweis.",
        ], "g_kontra"),
        ("Widerspruchsbeweis", [
            "Wir nehmen an, dass die Aussage falsch ist.",
            "Anfang: „Angenommen, …“ und dann das Gegenteil.",
            "Ende: „Widerspruch. Also war die Annahme falsch.“",
            "Verknoten: so lange folgern, bis etwas nicht zusammenpasst.",
            "Bei F → G heißt die Annahme: F gilt, aber G gilt nicht.",
        ], "g_wider"),
        ("Fallunterscheidung", [
            "Wir teilen in Fälle, die zusammen alles abdecken.",
            "Anfang: „Fall 1: F gilt. Fall 2: F gilt nicht.“",
            "Ende: „In beiden Fällen gilt G.“",
            "In jedem Fall weißt du etwas mehr als vorher.",
            "Verknoten: Genau dieses Extra benutzt du im Fall.",
        ], "g_faelle"),
    ]),
    "graph": ("Graphen: Grundbegriffe", [
        ("Ungerichtet oder gerichtet?", [
            "Ein Graph G = (V, E) hat Knoten V und Kanten E.",
            "Ungerichtet: Kanten sind Mengen {u, v}. Es gibt keine Richtung.",
            "Gerichtet: Kanten sind Paare (u, v), gezeichnet als Pfeil von u nach v.",
            "Also: {1, 2} = {2, 1}, aber (1, 2) ≠ (2, 1).",
            "Gerichtete Graphen haben für jeden Knoten einen Ausgrad und einen Ingrad.",
        ], "gerichtet"),
        ("Weg, Kreis, Zusammenhang", [
            "Weg: eine Folge von Kanten von u nach v.",
            "Kreis: ein Weg, der wieder am Start ankommt.",
            "Zusammenhängend: Von jedem Knoten gibt es einen Weg zu jedem anderen.",
            "Sonst zerfällt der Graph in Zusammenhangskomponenten.",
        ], "zusammenhang"),
        ("Vollständige Graphen Kₙ", [
            "In Kₙ ist jeder Knoten mit jedem anderen verbunden.",
            "Jeder der n Knoten hat also Grad n − 1.",
            "So zählst du jede Kante doppelt, daher durch 2 teilen:",
            "Kₙ hat n · (n − 1) / 2 Kanten.",
        ], "vollstaendig"),
        ("Gleich oder nur isomorph?", [
            "Gleich: dieselben Knoten und dieselben Kanten.",
            "Isomorph: Nach Umbenennen der Knoten sind die Kanten gleich.",
            "Zeigen: eine Bijektion f zwischen den Knoten angeben.",
            "Widerlegen: Knotenzahl, Kantenzahl oder Grade passen nicht zusammen.",
        ], "isomorph"),
        ("Adjazenzmatrix", [
            "In Zeile i und Spalte j steht 1, wenn es die Kante {i, j} gibt, sonst 0.",
            "Der Grad von i ist die Summe der Zeile i.",
            "Bei ungerichteten Graphen steht jede Kante doppelt: an (i, j) und an (j, i).",
        ], "r_matrix"),
    ]),
    "grad": ("Grad und Handschlaglemma", [
        ("Grad eines Knotens", [
            "Der Grad eines Knotens = Anzahl seiner Kanten.",
            "Jede Kante hat zwei Enden – sie zählt bei beiden Knoten.",
            "Also: Summe aller Grade = 2 · Anzahl der Kanten.",
            "Folgerung: Die Anzahl der Knoten mit ungeradem Grad ist immer gerade!",
        ], "handschlag"),
        ("So benutzt du das Handschlaglemma", [
            "Kanten zählen: alle Grade addieren, durch 2 teilen.",
            "Beispiel: Grade 3, 3, 2, 2, 2. Summe 12, also 6 Kanten.",
            "Unmöglich? Grade 3, 2, 2, 2 haben Summe 9. Das ist ungerade, also gibt es keinen solchen Graphen!",
            "Auf der Party: Die Anzahl der Leute mit ungerade vielen Handschlägen ist gerade.",
        ], "r_handschlag"),
    ]),
    "euler": ("Eulertour und Eulerweg", [
        ("Jede Kante genau einmal", [
            "Eulertour: geschlossener Weg, der jede Kante genau einmal benutzt.",
            "Bei jedem Durchlaufen eines Knotens: eine Kante rein, eine raus.",
            "Darum: Eulertour ↔ zusammenhängend und alle Grade gerade.",
            "Genau zwei ungerade Knoten: offener Eulerweg (Start und Ende dort).",
            "Eulerweg = Eulertour oder offener Eulerweg.",
        ], "euler"),
        ("Nicht verwechseln: Hamiltonkreis", [
            "Eulertour: jede KANTE genau einmal.",
            "Hamiltonkreis: jeder KNOTEN genau einmal, dann zurück zum Start.",
            "Hier haben alle Knoten Grad 3, also ungerade: keine Eulertour.",
            "Einen Hamiltonkreis gibt es trotzdem!",
        ], "hamilton"),
    ]),
    "baum": ("Bäume", [
        ("Baum = zusammenhängend und kreisfrei", [
            "Ein Baum ist ein zusammenhängender Graph ohne Kreis.",
            "Ohne „zusammenhängend“ heißt er Wald: Er zerfällt in Bäume.",
            "Ein Baum mit n Knoten hat genau n − 1 Kanten.",
            "Jeder neue Knoten bringt genau eine neue Kante mit.",
            "Eine Kante mehr: Es entsteht ein Kreis. Eine weniger: Er zerfällt.",
        ], "baum_waechst"),
    ]),
    "planar": ("Planare Graphen", [
        ("Was heißt planar?", [
            "Planar: Man kann den Graphen so zeichnen, dass sich keine Kanten kreuzen.",
            "Achtung: Eine Zeichnung mit Kreuzung beweist noch nichts!",
            "Vielleicht geht es, wenn du einen Knoten verschiebst.",
            "Beispiel: K₄ sieht gekreuzt aus, ist aber planar.",
        ], "planar"),
        ("Eulersche Polyederformel", [
            "Für zusammenhängende planare Graphen:  g = m − n + 2.",
            "n = Knoten, m = Kanten, g = Gebiete.",
            "Das Gebiet außen herum zählt mit!",
            "Beispiel: n = 5 und m = 7. Also g = 7 − 5 + 2 = 4.",
            "Klausur-Tipp: Auch hier kannst du umstellen:  m = n + g − 2.",
        ], "polyeder"),
        ("Nicht planar: K₅ und K₃,₃", [
            "K₅: fünf Knoten, jeder mit jedem.",
            "K₃,₃: drei Häuser, drei Anschlüsse, jedes Haus mit jedem Anschluss.",
            "Beide kannst du nie ohne Kreuzung zeichnen.",
            "Das ist ein Satz aus der Vorlesung. Du darfst ihn benutzen.",
        ], "nicht_planar"),
        ("Warum ist K₃,₃ nicht planar?", [
            "Beweis durch Widerspruch: Wir nehmen an, K₃,₃ ist planar.",
            "Wir zählen die Gebiete auf zwei Arten.",
            "Bipartit: Jeder Kreis hat gerade viele, also mindestens 4 Kanten.",
            "Jede Kante grenzt an höchstens 2 Gebiete. Also 4g ≤ 2m.",
        ], "g_k33"),
    ]),
    "bipartit": ("Bipartite Graphen", [
        ("Zwei Farben genügen", [
            "Bipartit: Du kannst die Knoten mit zwei Farben färben, und jede Kante verbindet verschiedene Farben.",
            "So prüfst du es: Einen Knoten färben, seine Nachbarn in der anderen Farbe, und so weiter.",
            "Geht es auf: bipartit. Stoßen gleiche Farben aneinander: nicht bipartit.",
        ], "bipartit"),
        ("Kreise verraten es", [
            "In einem bipartiten Graphen hat jeder Kreis gerade viele Kanten.",
            "Auf dem Kreis wechseln sich die Farben nämlich ab.",
            "Ein Dreieck oder ein Fünfeck im Graphen? Dann ist er nicht bipartit.",
            "Jeder Baum ist bipartit: Er hat gar keinen Kreis.",
        ], "bipartit"),
        ("Färbungen", [
            "Färbe die Knoten so, dass benachbarte Knoten verschiedene Farben haben.",
            "Zwei Farben reichen genau dann, wenn der Graph bipartit ist.",
            "Vierfarbensatz: Für planare Graphen reichen immer vier Farben.",
        ], "r_farben"),
    ]),
    "relationen": ("Eigenschaften von Relationen", [
        ("Reflexiv, symmetrisch, transitiv", [
            "Reflexiv: Jedes Element steht zu sich selbst in Relation – überall Schleifen.",
            "Symmetrisch: Zu jedem Pfeil a → b gibt es auch b → a.",
            "Transitiv: Aus a → b und b → c folgt a → c (Abkürzung muss da sein).",
            "Gegenbeispiel finden reicht, um eine Eigenschaft zu widerlegen!",
        ], "relation"),
        ("Transitiver Abschluss", [
            "R⁺ ist die kleinste transitive Relation, die R enthält.",
            "Starte mit R. Fehlt zu (a, b) und (b, c) das Paar (a, c)? Dann ergänze es.",
            "Wiederhole das, bis nichts mehr fehlt. Auch neue Paare zählen mit!",
        ], "r_abschluss"),
    ]),
    "aequivalenz": ("Äquivalenzrelation beweisen", [
        ("Das Muster", [
            "Zu zeigen: reflexiv, symmetrisch und transitiv. Immer gleich:",
            "1. Anfang und Ende hinschreiben, dazwischen eine Lücke lassen.",
            "2. Auf beiden Seiten die Definition von ∼ einsetzen.",
            "3. In der Mitte verknoten: von oben nach unten rechnen.",
            "Schritt 1 geht immer, auch wenn du ∼ noch gar nicht verstanden hast!",
        ], "g_muster"),
        ("Anfang und Ende stehen fest", [
            "Reflexiv: „Sei x ∈ M. … Dann gilt x ∼ x.“",
            "Symmetrisch: „Sei x ∼ y. … Dann gilt auch y ∼ x.“",
            "Transitiv: „Sei x ∼ y und y ∼ z. … Dann gilt auch x ∼ z.“",
            "Jetzt drei Beispiele mit ≡₃.",
        ], "relation"),
        ("Reflexiv: x ≡₃ x", [
            "Erinnerung: x ≡₃ y gilt, wenn x − y ein Vielfaches von 3 ist.",
            "Anfang: ein beliebiges x. Mehr wissen wir nicht.",
            "Ende: x ≡₃ x. Definition einsetzen: x − x ist Vielfaches von 3.",
            "Verknoten: x − x ausrechnen.",
        ], "g_reflexiv"),
        ("Symmetrisch: aus x ≡₃ y folgt y ≡₃ x", [
            "Anfang: x ≡₃ y. Definition einsetzen: x − y = 3k.",
            "Ende: y ≡₃ x. Dafür muss y − x ein Vielfaches von 3 sein.",
            "Verknoten: y − x ist das Negative von x − y.",
        ], "g_symmetrisch"),
        ("Transitiv: aus x ≡₃ y und y ≡₃ z folgt x ≡₃ z", [
            "Anfang: zwei Voraussetzungen, also zwei Gleichungen.",
            "Nimm verschiedene Buchstaben: 3k und 3m!",
            "Ende: x ≡₃ z. Dafür muss x − z ein Vielfaches von 3 sein.",
            "Verknoten: Gleichungen addieren, dann fällt y heraus.",
        ], "g_transitiv"),
    ]),
    "klassen": ("Äquivalenzklassen", [
        ("Schubladen", [
            "Eine Äquivalenzrelation sortiert M in Schubladen.",
            "Jedes Element liegt in genau einer Schublade.",
            "[x] ist die Schublade von x: alles, was zu x äquivalent ist.",
            "Bei ≡₃ gibt es drei: Rest 0, Rest 1 und Rest 2.",
            "[1] und [4] sind dieselbe Schublade, nur anders beschriftet.",
        ], "schubladen"),
    ]),
    "komposition": ("Komposition und Umkehrrelation", [
        ("Komposition R ∘ S", [
            "R führt von M nach N, S führt von N nach O.",
            "(x, z) ∈ R ∘ S heißt: Es gibt ein y mit (x, y) ∈ R und (y, z) ∈ S.",
            "Also: zwei Pfeile hintereinander werden zu einem.",
            "So gehst du vor: Jedes Paar aus R nehmen und in S weiterlaufen.",
        ], "komposition"),
        ("Umkehrrelation R⁻¹", [
            "Alle Pfeile umdrehen: Aus (x, y) wird (y, x).",
            "Beispiel: R = {(1, a), (2, a), (2, c)}.",
            "Dann ist R⁻¹ = {(a, 1), (a, 2), (c, 2)}.",
            "Bei einer bijektiven Funktion ist die Umkehrrelation wieder eine Funktion.",
        ], "umkehr"),
    ]),
    "funktionen": ("Injektiv, surjektiv, bijektiv", [
        ("Mäntel und Haken", [
            "Die Funktion f : M → N hängt jeden Mantel an einen Haken.",
            "Injektiv: kein Haken doppelt. Aus x₁ ≠ x₂ folgt f(x₁) ≠ f(x₂).",
            "Surjektiv: kein Haken leer. Zu jedem y ∈ N gibt es ein x ∈ M mit f(x) = y.",
            "Bijektiv: injektiv und surjektiv. Jeder Haken genau einmal.",
        ], "abbildung"),
        ("Injektiv beweisen", [
            "Beispiel: f : ℝ → ℝ mit f(x) = 2x + 3.",
            "Per Kontraposition: Aus f(x₁) = f(x₂) folgt x₁ = x₂.",
            "Anfang: „Sei f(x₁) = f(x₂).“  Ende: „Also x₁ = x₂.“",
            "Verknoten: f einsetzen und umformen.",
        ], "g_injektiv"),
        ("Surjektiv beweisen", [
            "Wieder f : ℝ → ℝ mit f(x) = 2x + 3.",
            "Anfang: „Sei y ∈ ℝ beliebig.“  Ende: „Also f(x) = y.“",
            "Verknoten: ein passendes x angeben.",
            "Das findest du auf dem Schmierzettel: 2x + 3 = y nach x auflösen.",
        ], "g_surjektiv"),
        ("Widerlegen: ein Gegenbeispiel", [
            "Beispiel: f : ℝ → ℝ mit f(x) = x².",
            "Nicht injektiv: f(−2) = f(2) = 4.",
            "Nicht surjektiv: Es gibt kein x mit f(x) = −1.",
            "Die Mengen zählen mit! f(x) = −x ist von ℤ nach ℤ bijektiv, von ℕ nach ℤ nur injektiv.",
        ], "parabel"),
        ("Umkehrfunktion", [
            "Nur bijektive Funktionen haben eine Umkehrfunktion f⁻¹.",
            "Schreib y = f(x), löse nach x auf und vertausche x und y.",
            "Probe: f⁻¹(f(x)) = x.",
        ], "r_umkehr"),
    ]),
    "abzaehlbar": ("Abzählbarkeit", [
        ("Unendlich, aber abzählbar", [
            "Abzählbar: endlich oder gleichmächtig zu ℕ.",
            "Praktisch heißt das: Man kann alle Elemente in eine Liste schreiben.",
            "Jedes Element muss nach endlich vielen Schritten drankommen.",
            "ℤ geht, wenn du zwischen plus und minus abwechselst.",
            "Auch ℚ ist abzählbar.",
        ], "ganze_zahlen"),
        ("Überabzählbar", [
            "ℝ und P(ℕ) sind überabzählbar: Keine Liste enthält alle.",
            "Beweis durch Widerspruch: Angenommen, es gibt eine vollständige Liste.",
            "Ändere in Zeile 1 die 1. Ziffer, in Zeile 2 die 2. Ziffer, und so weiter.",
            "Die neue Zahl unterscheidet sich von jeder Zeile. Sie fehlt in der Liste!",
        ], "cantor"),
    ]),
    "modulo": ("Modulo rechnen", [
        ("Reste", [
            "a mod n ist der Rest beim Teilen durch n. Er liegt immer in {0, …, n − 1}.",
            "Auch bei negativen Zahlen: Addiere n so oft, bis du in diesem Bereich bist.",
            "a ≡ b mod n heißt: gleicher Rest.",
            "Beim Rechnen darfst du jederzeit durch den Rest ersetzen.",
        ], "uhr"),
        ("Große Potenzen", [
            "Nie erst die riesige Zahl ausrechnen!",
            "Schrittweise quadrieren und jedes Mal den Rest nehmen.",
            "Am Ende die passenden Potenzen multiplizieren.",
        ], "r_potenz"),
        ("ℤₙ und ℤₙ*", [
            "ℤₙ = {0, …, n − 1}. Mit + modulo n ist das immer eine Gruppe.",
            "ℤₙ* = alle x aus ℤₙ mit ggT(x, n) = 1.",
            "Mit · modulo n ist ℤₙ* eine abelsche Gruppe.",
            "Inverses von x: das y mit x · y ≡ 1 mod n. Bei kleinem n probieren.",
            "Bei großem n hilft der erweiterte Euklidische Algorithmus.",
        ], "r_stern"),
    ]),
    "gruppe": ("Gruppen", [
        ("Verknüpfungen", [
            "Eine Verknüpfung ∘ auf M macht aus zwei Elementen von M wieder eins.",
            "Assoziativ: (a ∘ b) ∘ c = a ∘ (b ∘ c). Klammern sind egal.",
            "Kommutativ: a ∘ b = b ∘ a. Die Reihenfolge ist egal.",
            "Plus und Mal in ℤ können beides. Minus kann keins davon!",
        ], "r_minus"),
        ("Die Gruppenaxiome", [
            "(G, ∘) ist eine Gruppe, wenn gilt:",
            "Abgeschlossen und assoziativ:  (a ∘ b) ∘ c = a ∘ (b ∘ c).",
            "Neutrales Element e:  e ∘ a = a ∘ e = a.",
            "Inverses: zu jedem a gibt es a⁻¹ mit a ∘ a⁻¹ = e.",
            "In der Tafel: jedes Element genau einmal pro Zeile und Spalte!",
        ], "gruppe"),
        ("Abelsche Gruppen", [
            "Eine Gruppe heißt abelsch, wenn sie auch kommutativ ist: a ∘ b = b ∘ a für alle a, b.",
            "In der Tafel siehst du das sofort: Sie ist an der Diagonale gespiegelt.",
            "Beispiele: (ℤ, +), (ℝ \\ {0}, ·), (ℤₙ, +) und (ℤₙ*, ·).",
            "Widerlegen: ein Paar mit a ∘ b ≠ b ∘ a genügt.",
        ], "abelsch"),
    ]),
    "boole": ("Anzahl Boolescher Funktionen", [
        ("Wie viele gibt es?", [
            "Eine n-stellige Boolesche Funktion macht aus n Wahrheitswerten einen: w oder f.",
            "Ihre Wahrheitstafel legt sie eindeutig fest.",
            "Bei n Eingaben hat die Tafel 2ⁿ Zeilen.",
            "In jeder Zeile darfst du w oder f wählen.",
            "Also 2 · 2 · … · 2 mit 2ⁿ Faktoren: Es gibt 2^(2ⁿ) Funktionen.",
        ], "boole_tafel"),
        ("Die ersten Werte", [
            "0-stellig: nur die Konstanten w und f.",
            "1-stellig: Identität, konstant f, konstant w, Negation.",
            "2-stellig: 16 Stück, darunter ∧, ∨, → und ↔.",
            "Nicht verwechseln: 2ⁿ Zeilen, aber 2^(2ⁿ) Funktionen!",
        ], "boole_zahlen"),
    ]),
    "euklid": ("Euklidischer Algorithmus", [
        ("So geht's", [
            "Gesucht: ggT(x, y). Starte mit X = x und Y = y.",
            "Teile X durch Y mit Rest:  X = q · Y + r  mit 0 ≤ r < Y.",
            "Ist r = 0? Dann ist Y der ggT. Fertig!",
            "Sonst: Y wird das neue X, r wird das neue Y. Und nochmal.",
            "Warum klappt das? Wer X und Y teilt, teilt auch r. Der ggT bleibt gleich.",
        ], "euklid_kurz"),
        ("Beispiel: ggT(75, 48)", [
            "Schreib die Gleichungen untereinander.",
            "Y und r rutschen in jeder Zeile eins nach links.",
            "Die Reste werden immer kleiner, also hört es sicher auf.",
            "Bei Rest 0 steht der ggT als Y in der letzten Zeile: 3.",
            "Probe: 75 = 25 · 3 und 48 = 16 · 3.",
        ], "euklid_lang"),
    ]),
    "koerper": ("Körper", [
        ("Definition", [
            "In einem Körper (K, +, ·) kann man „normal“ rechnen.",
            "(K, +) ist eine abelsche Gruppe mit neutralem Element 0.",
            "(K \\ {0}, ·) ist eine abelsche Gruppe mit neutralem Element 1.",
            "Distributivgesetz:  x · (y + z) = x · y + x · z.",
            "ℚ und ℝ sind Körper. ℤ nicht: 2 hat dort kein Inverses bezüglich ·.",
        ], "koerper_def"),
        ("ℤₚ mit p prim: ein Körper", [
            "ℤₙ ist genau dann ein Körper, wenn n eine Primzahl ist.",
            "Modulo n hat x genau dann ein Inverses bezüglich ·, wenn ggT(x, n) = 1.",
            "Ist p prim, gilt das für alle x ≠ 0. Also ist ℤₚ* = ℤₚ \\ {0}.",
            "In ℤ₅ steht in jeder Zeile eine 1: Jedes x ≠ 0 hat ein Inverses.",
        ], "koerper_5"),
        ("ℤ₆: kein Körper", [
            "6 = 2 · 3 ist nicht prim.",
            "In Zeile 2 steht keine 1: 2 hat kein Inverses bezüglich ·.",
            "Und 2 · 3 = 0 in ℤ₆. So etwas gibt es in einem Körper nicht.",
            "Achtung: (ℤ₆*, ·) ist trotzdem eine Gruppe, aber nur mit 1 und 5.",
        ], "koerper_6"),
    ]),
}

ZU_LEVEL = {
    "L0": "junktoren", "L1": "wahrheitstafel", "L1R": "wahrheitstafel", "L4": "wahrheitstafel",
    "L2": "gesetze", "L2T": "gesetze", "L6": "gesetze", "L3": "boole", "L5": "quantoren", "L5R": "quantoren",
    "M1": "mengen", "M1S": "mengen", "M2": "mengen", "M2S": "mengen", "M3": "mengen", "M3T": "mengen",
    "M4": "produkt", "M4P": "produkt", "M5": "sieb", "M5S": "sieb",
    "R1": "relationen", "R1T": "relationen", "R4": "komposition", "R4R": "komposition", "R5": "aequivalenz", "R6": "klassen",
    "R2": "funktionen", "R2Z": "funktionen", "R2T": "funktionen", "R3": "abzaehlbar",
    "B1": "beweisarten", "B2": "beweisarten", "B2L": "beweisarten", "B3": "beweisarten", "B3F": "beweisarten",
    "B4": "schubfach", "B5": "induktion", "B5R": "induktion", "B6F": "induktion", "B6": "induktion",
    "G1": "graph", "G1Z": "graph", "G4": "graph", "G4R": "graph", "G5": "graph", "G5T": "graph", "G6": "grad",
    "G2": "euler", "G2L": "euler", "G3": "planar",
    "A1": "gruppe", "A2": "gruppe", "A2S": "gruppe", "A3": "gruppe", "A3R": "gruppe", "A5T": "gruppe",
    "A5": "modulo", "A6": "modulo", "A4": "euklid", "A7": "koerper",
}

# Für die Übersicht in kleine Portionen zerlegt: Schlüssel → (Titel, Einheit, Nummern der Folien). Vor den Leveln kommt weiter die ganze Einheit.
TEILE = {
    "t_junktoren": ("Junktoren", "junktoren", (0,)), "t_satz": ("Vom Satz zur Formel", "junktoren", (1,)),
    "t_tafel": ("Wahrheitstafeln", "wahrheitstafel", (0, 1)), "t_anwendung": ("Schaltungen und Rätsel", "wahrheitstafel", (2, 3)),
    "t_gesetze": ("Gesetze der Logik", "gesetze", (0,)), "t_vereinfachen": ("Formeln vereinfachen", "gesetze", (1,)),
    "t_element": ("∈ oder ⊆?", "mengen", (0,)), "t_beschreibung": ("Mengen beschreiben", "mengen", (1, 4)),
    "t_operationen": ("Operationen auf Mengen", "mengen", (2, 5)), "t_teilmenge": ("Teilmengeneigenschaft beweisen", "mengen", (3,)),
    "t_produkt": ("Produktformel", "produkt", (0,)), "t_potenzmenge": ("Optionale Extras: die Potenzmenge", "produkt", (1,)),
    "t_sieb2": ("Siebformel: zwei Mengen", "sieb", (0,)), "t_sieb3": ("Siebformel: drei Mengen", "sieb", (1, 2)),
    "t_komposition": ("Komposition", "komposition", (0,)), "t_umkehr": ("Umkehrrelation", "komposition", (1,)),
    "t_injektiv": ("Injektiv, surjektiv, bijektiv", "funktionen", (0, 4)), "t_injbeweis": ("Injektiv und surjektiv: beweisen, widerlegen", "funktionen", (1, 2, 3)),
    "t_direkt": ("Direkter Beweis", "beweisarten", (0,)), "t_kontra": ("Kontraposition", "beweisarten", (1,)),
    "t_wider": ("Widerspruchsbeweis", "beweisarten", (2,)), "t_faelle": ("Fallunterscheidung", "beweisarten", (3,)),
    "t_induktion": ("Vollständige Induktion: Idee und Gerüst", "induktion", (0, 1, 4)), "t_summe": ("Summenzeichen und Produktzeichen", "induktion", (2,)),
    "t_indbeispiel": ("Induktion: ein Beispiel", "induktion", (3,)),
    "t_graph": ("Graphen: Grundbegriffe", "graph", (0, 1, 4)), "t_kn": ("Vollständige Graphen Kₙ", "graph", (2,)), "t_isomorph": ("Gleich oder nur isomorph?", "graph", (3,)),
    "t_verknuepfung": ("Verknüpfungen", "gruppe", (0,)), "t_gruppe": ("Die Gruppenaxiome", "gruppe", (1,)), "t_abelsch": ("Abelsche Gruppen", "gruppe", (2,)),
    "t_modulo": ("Modulo rechnen", "modulo", (0, 1)), "t_zn": ("ℤₙ und ℤₙ*", "modulo", (2,)),
    "t_koerper": ("Körper: Definition", "koerper", (0,)), "t_zp": ("Wann ist ℤₙ ein Körper?", "koerper", (1, 2)),
}
EINHEITEN.update({k: (titel, [EINHEITEN[e][1][i] for i in nr]) for k, (titel, e, nr) in TEILE.items()})

THEMEN = {   # Übersicht „Erklärungen“: Welt → Einheiten in Lernreihenfolge, überall acht
    "logik": ["t_junktoren", "t_satz", "t_tafel", "t_gesetze", "t_vereinfachen", "boole", "t_anwendung", "quantoren"],
    "mengen": ["t_element", "t_beschreibung", "t_operationen", "t_teilmenge", "t_produkt", "t_potenzmenge", "t_sieb2", "t_sieb3"],
    "relationen": ["relationen", "aequivalenz", "klassen", "t_komposition", "t_umkehr", "t_injektiv", "t_injbeweis", "abzaehlbar"],
    "beweise": ["t_direkt", "t_kontra", "t_wider", "t_faelle", "schubfach", "t_induktion", "t_summe", "t_indbeispiel"],
    "graphen": ["t_graph", "t_kn", "t_isomorph", "grad", "euler", "baum", "planar", "bipartit"],
    "algebra": ["t_verknuepfung", "t_gruppe", "t_abelsch", "t_modulo", "t_zn", "euklid", "t_koerper", "t_zp"],
}

KURZ = {   # Beschriftung in der Übersicht, wenn der Titel für den Knopf zu lang ist (höchstens zwei Zeilen)
    "t_satz": "Vom Satz\nzur Formel", "t_tafel": "Wahrheits-\ntafeln", "t_anwendung": "Schaltungen\nund Rätsel", "t_gesetze": "Gesetze\nder Logik",
    "t_vereinfachen": "Formeln ver-\neinfachen", "boole": "Boolesche\nFunktionen",
    "t_beschreibung": "Mengen\nbeschreiben", "t_operationen": "Operationen", "t_teilmenge": "Teilmenge\nbeweisen", "t_produkt": "Produkt-\nformel",
    "t_potenzmenge": "Potenzmenge", "t_sieb2": "Siebformel:\n2 Mengen", "t_sieb3": "Siebformel:\n3 Mengen",
    "relationen": "Reflexiv, sym-\nmetrisch, …", "aequivalenz": "Äquivalenzrel.\nbeweisen", "klassen": "Äquivalenz-\nklassen", "t_umkehr": "Umkehr-\nrelation",
    "t_injektiv": "Injektiv, sur-\njektiv, bijektiv", "t_injbeweis": "Injektiv usw.\nbeweisen", "abzaehlbar": "Abzählbar-\nkeit",
    "t_direkt": "Direkter\nBeweis", "t_kontra": "Kontra-\nposition", "t_wider": "Widerspruchs-\nbeweis", "t_faelle": "Fallunter-\nscheidung",
    "schubfach": "Schubfach-\nprinzip", "t_induktion": "Induktion:\nGerüst", "t_summe": "Summen-\nzeichen", "t_indbeispiel": "Induktion:\nBeispiel",
    "t_graph": "Grund-\nbegriffe", "t_kn": "Vollständig:\nKₙ", "t_isomorph": "Isomorphie", "grad": "Grad, Hand-\nschlaglemma", "euler": "Eulertour,\nEulerweg",
    "planar": "Planare\nGraphen", "bipartit": "Bipartite\nGraphen",
    "t_gruppe": "Gruppen-\naxiome", "t_abelsch": "Abelsche\nGruppen", "t_modulo": "Modulo\nrechnen", "euklid": "Euklidischer\nAlgorithmus",
    "t_koerper": "Körper:\nDefinition", "t_zp": "Wann ist ℤₙ\nein Körper?",
}
