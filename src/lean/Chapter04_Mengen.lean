import Mathlib

/-!
# Kapitel 4: Mengen

Formalisierung von `skript/chapter-mengen.tex`.
Grundlagen zum Lesen von Lean-Beweisen: siehe den Spickzettel in `Chapter01_Einleitung.lean`.

## Wie Mengen in Lean aussehen

* `Set α` ist der Typ aller Mengen, deren Elemente vom (Grund-)Typ `α` sind.
  Der Typ `α` selbst spielt die Rolle des **Universums** `U` aus dem Skript;
  `Set.univ` ist die Menge aller Elemente von `α`, also `U` selbst.
* `x ∈ M`, `M ⊆ N`, `M ⊂ N`, `M ∩ N`, `M ∪ N`, `M \ N`, `∅` schreiben sich wie im Skript.
  Das Komplement `M̄` schreibt man `Mᶜ`.
* `{x | P x}` ist die Menge aller `x` mit der Eigenschaft `P x`,
  `{x ∈ M | P x}` die Menge aller `x ∈ M` mit `P x`.
* Für **endliche** Mengen, bei denen wir Elemente zählen wollen, verwenden wir `Finset α`.
  Die Mächtigkeit `|M|` heißt dort `M.card`.
* Das kartesische Produkt `M × N` von Mengen schreibt man `M ×ˢ N` (das `ˢ` steht für „set“),
  weil `×` in Lean schon für das Produkt von *Typen* vergeben ist. Ein Paar ist `(x, y)`.

Die zentrale Beweisidee des Kapitels ist (wie im Skript): Mengenoperationen werden auf
logische Verknüpfungen zurückgeführt. In Lean heißt das: Nach `ext x` übersetzen wir mit
`simp only [Set.mem_inter_iff, …]` die Aussage über Mengen in eine Aussage der Logik
(`∧`, `∨`, `¬`) und beweisen diese dann elementar mit den Regeln aus dem Kapitel Logik.

## Abweichungen vom Skript

* Universum `U` = ganzer Grundtyp `α` (`Set.univ`), Komplement `Mᶜ`; Voraussetzung `M ⊆ U` entfällt
  (`komplement_eq_differenz`, `disjunkt_eigenschaft`, `deMorgan_schnitt`, Rechengesetze).
* ℕ beginnt in Lean bei 0; ℕ ⊂ ℤ als Bild der Umwandlung (Beispiel nach `gleich_iff_teilmengen`).
* Russellsche Antinomie für eine abstrakte Elementbeziehung (`russell`).
* Echte Teilmenge: Mathlib-Definition, Skript-Definition als Äquivalenz (`echte_teilmenge_iff`).
* De Morgan (2) elementweise statt „analog“ (`deMorgan_vereinigung`).
* Konkrete endliche Mengen als `Finset` (Beispiele).
* n-Tupel als Funktionen `Fin n → α`, Index ab 0 (`kartProd`, `produktformel_allgemein`, `BinTupel`).
* `|N \ M| = |N| - |M|` mit kurzem Beweis über Mathlib-Lemmas statt „offensichtlich“ (`card_differenz`).
* Komplement endlich als `U \ M` (`card_komplement`).
* Summenformel für drei Mengen in ℤ und über die Zwei-Mengen-Formel bewiesen (`summenformel_drei`).
* Siebformel über Indexmenge, Mathlib-Lemma (`siebformel`).
* Produktformel teilweise mit Mathlib-Lemmas (`produktformel`); allgemeine Produktformel per
  Mathlib (`produktformel_allgemein`, `anzahl_binTupel`).
* Schachbrett mit {0,…,7} statt Buchstaben (Beispiel nach `produktformel_allgemein`).
* Potenzmenge mit Bijektionsbeweis nur für `Fin n` (`anzahl_teilmengen`), allgemein per Mathlib
  (`card_potenzmenge`).
* Binomialkoeffizient über die feste Menge {0,…,n-1} (`binom`); Sonderfälle über Mathlib-Lemmas
  (`binom_null`, `binom_voll`, `binom_eins`).
* Rekursionsformel mit verschobenen Indizes und Mathlib-Lemma für die Aufteilung (`binom_rekursion`),
  Skriptform für `Nat.choose` (`rekursionsformel`).
* Explizite Formel per Mathlib, Division in ℕ (`explizite_formel`).

## Nicht formalisiert

* Venn-Diagramme (reine Bildargumente).
* Definition der Zahlenmengen ℕ, ℤ, ℚ, ℝ (wir verwenden Leans eingebaute Typen).
* Zeugen 2/3 ∉ ℤ und √2 ∉ ℚ (letzteres steht im Skript nur in einem ausgeblendeten Teil).
* Unendliche Mächtigkeiten (`|ℕ| = ∞`, `|ℤ \ ℕ| = ∞`): `Finset.card` ist nur für endliche Mengen definiert.
* Aufgaben zum Aufzählen von Mengen und Textaufgaben (Essensbestellung, Skatblatt, Siebformel für vier Mengen).
* Die informelle Abzählbegründung der Summenformel für drei Mengen (ersetzt durch eine Rechnung).

## Zusätze (nicht im Skript)

* `teilmenge_def`, `mem_eigenschaft`, `mem_schnitt`, `mem_vereinigung`, `mem_differenz`, `mem_kreuzprodukt`:
  die Definitionen des Skripts als Lean-Aussagen (gelten per Definition).
* `gleich_iff_teilmengen`: Mengengleichheit = beide Inklusionen (im Skript Definition, in Lean ein Satz).
* `summenformel_add`: Summenformel ohne Subtraktion.
* `binom_eq_choose`: eigene Definition `binom` stimmt mit Mathlibs `Nat.choose` überein.
* `kodiere`, `dekodiere`: die Bijektion aus dem Potenzmengen-Beweis als Lean-Funktionen.
* Beweise für die Rechengesetze, Distributivgesetze des Kreuzprodukts und `kartProd_leer`
  (im Skript ohne Beweis bzw. nur als Venn-Diagramm).

## In diesem Kapitel neu verwendete Lean-Taktiken

* `ext x`        – Mengengleichheit `A = B` zeigen, indem man für jedes `x` zeigt: `x ∈ A ↔ x ∈ B`
                   (bei Paaren `ext ⟨x, y⟩`, bei Tupeln/Funktionen `funext i`).
* `simp only [L₁, L₂]` – formt das Ziel *nur* mit den genannten Regeln `L₁, L₂` um
                   (hier: „`x ∈ M ∩ N` bedeutet `x ∈ M ∧ x ∈ N`“ usw.).
* `intro h`      – „Wir nehmen an, dass … gilt (Annahme `h`)“ bzw. „Sei `x` beliebig“.
* `constructor`  – eine `∧`- oder `↔`-Aussage in ihre zwei Teile zerlegen.
* `rcases h with h₁ | h₂` – Fallunterscheidung bei `h : A ∨ B`;
  `rcases h with ⟨h₁, h₂⟩` zerlegt `h : A ∧ B`.
* `rintro muster` – `intro` und `rcases` in einem Schritt.
* `obtain ⟨y, hy⟩ := h` – packt ein `∃` (oder ein `∧`) in seine Bestandteile aus.
* `left` / `right` – bei `A ∨ B` zeigen wir `A` bzw. `B`.
* `exact h`      – „genau das ist `h`“, das Ziel ist erledigt.
* `refine ⟨a, ?_⟩` – wie `exact`, aber mit Lücken `?_`, die danach noch zu zeigen sind.
* `apply f`      – „wegen `f` genügt es, die Voraussetzungen von `f` zu zeigen“.
* `have h : A := …` – Zwischenbehauptung `A` beweisen und unter dem Namen `h` merken.
* `by_cases h : A` – Fallunterscheidung: `A` gilt / `A` gilt nicht.
* `by_contra h`  – Widerspruchsbeweis: Angenommen, das Ziel gilt nicht (`h`).
* `rw [h]`       – „rewrite“: ersetzt gemäß Gleichung (oder `↔`) `h` die linke durch die rechte Seite;
                   `rw [← h]` ersetzt umgekehrt; `rw [h] at h'` ersetzt in der Annahme `h'`.
* `nth_rewrite 1 [h]` – wie `rw`, aber nur an der ersten Stelle.
* `unfold f`     – setzt die Definition von `f` ein.
* `calc`         – Gleichungskette wie auf Papier, jeder Schritt mit eigener Begründung.
* `rfl`          – beide Seiten sind per Definition gleich.
* `trivial`      – beweist die triviale Aussage `True`.
* `decide`       – rechnet eine Aussage über endliche, konkrete Objekte einfach aus.
* `omega`        – erledigt lineare Rechnungen mit `+`, `-`, `≤` über ℕ und ℤ.
* `norm_num`     – konkrete Zahlenrechnungen.
* `t₁ <;> t₂`    – führe `t₂` in *allen* Teilzielen aus, die `t₁` erzeugt.

Notation: `⟨a, b⟩` ist ein Beweis von `A ∧ B` (aus `a : A` und `b : B`) bzw. von `∃ x, P x`
(Zeuge `a`, Beweis `b`); `h.1`, `h.2` sind die beiden Teile von `h : A ∧ B`;
bei `h : A ↔ B` ist `h.mp : A → B` und `h.mpr : B → A`;
`Or.inl a` beweist `A ∨ B` aus `a : A`, `Or.inr b` aus `b : B`;
`·` leitet den Beweis eines Teilziels ein; `fun x => …` ist die Funktion `x ↦ …`;
`¬ A` bedeutet „aus `A` folgt ein Widerspruch (`False`)“. Ein Beweis von `¬ A` ist daher
eine Funktion, die aus einem Beweis von `A` einen Widerspruch macht, und für `hn : ¬ A` und
`ha : A` ist `hn ha : False`. Aus `h : False` folgt alles: `h.elim`.
-/

namespace DiskreteStrukturen
namespace Mengen

variable {α β : Type*}

/-! ## 4.1 Was sind Mengen? -/

/-- Russellsche Antinomie: Es gibt keine „Menge“ `R`, die genau die `x` mit `x ∉ x` enthält.

Wir formulieren das abstrakt: `el x y` steht für „`x` ist Element von `y`“ (eine beliebige
Elementbeziehung). Dann kann es kein `R` geben mit `x ∈ R ↔ x ∉ x` für alle `x`,
denn weder `R ∈ R` noch `R ∉ R` kann gelten.

**Abweichung vom Skript:** Das Skript argumentiert mit der konkreten Menge R = {x | x ∉ x}. In Lean ist `x ∈ x` für `Set` nicht einmal hinschreibbar (Typen verhindern das), daher formulieren wir die Antinomie für eine beliebige Elementbeziehung `el`. -/
theorem russell (el : α → α → Prop) : ¬ ∃ R : α, ∀ x, el x R ↔ ¬ el x x := by
  -- Annahme (für Widerspruch): es gibt so ein R mit Eigenschaft hR.
  rintro ⟨R, hR⟩      -- ("rintro" = "intro" + Auspacken des ∃ in den Zeugen R und hR)
  -- Setze x := R ein: R ∈ R ↔ R ∉ R.
  have hRR : el R R ↔ ¬ el R R := hR R   -- ("have" = Zwischenbehauptung merken)
  by_cases hdrin : el R R   -- Fallunterscheidung: gilt R ∈ R oder nicht? ("by_cases")
  · -- Fall 1: R ∈ R. Dann liefert hRR (Richtung "→", hRR.mp) auch R ∉ R – Widerspruch.
    exact (hRR.mp hdrin) hdrin   -- ("exact" = genau das ist der Beweis)
  · -- Fall 2: R ∉ R. Dann liefert hRR (Richtung "←", hRR.mpr) R ∈ R – Widerspruch.
    exact hdrin (hRR.mpr hdrin)

/-- Beispiel: Für `M = {2,4,6,9}` gilt `4 ∈ M` und `5 ∉ M`.

**Abweichung vom Skript:** Konkrete endliche Mengen schreiben wir hier und in den folgenden Beispielen als `Finset`, damit `decide` sie ausrechnen kann. -/
example : (4 : ℕ) ∈ ({2, 4, 6, 9} : Finset ℕ) ∧ (5 : ℕ) ∉ ({2, 4, 6, 9} : Finset ℕ) := by
  decide  -- endliche Prüfung: "decide" rechnet die Aussage einfach aus

/-- Definition Teilmenge: `M ⊆ N` heißt `∀ x ∈ M : x ∈ N`. In Lean ist das genau die Definition
von `⊆`, deshalb genügt `Iff.rfl` („beide Seiten sind per Definition dasselbe“). -/
theorem teilmenge_def (M N : Set α) : M ⊆ N ↔ ∀ x, x ∈ M → x ∈ N :=
  Iff.rfl

/-- Definition echte Teilmenge: `M ⊂ N` gilt genau dann, wenn `M ⊆ N` und es ein `y ∈ N`
mit `y ∉ M` gibt.

(In Mathlib ist `M ⊂ N` definiert als `M ⊆ N ∧ ¬ (N ⊆ M)`; wir zeigen, dass das dasselbe ist.)

**Abweichung vom Skript:** Mathlib definiert `M ⊂ N` als `M ⊆ N ∧ ¬(N ⊆ M)`; die Skript-Definition (es gibt `y ∈ N` mit `y ∉ M`) erhalten wir als äquivalente Charakterisierung. -/
theorem echte_teilmenge_iff (M N : Set α) : M ⊂ N ↔ M ⊆ N ∧ ∃ y ∈ N, y ∉ M := by
  rw [Set.ssubset_def]  -- Mathlibs Definition von ⊂ einsetzen ("rw" = Gleiches durch Gleiches)
  constructor           -- ↔-Aussage: beide Richtungen einzeln ("constructor")
  · -- "→": Sei M ⊆ N (hMN) und ¬(N ⊆ M) (hnicht).
    rintro ⟨hMN, hnicht⟩  -- (Annahme einführen und das ∧ in seine Teile zerlegen)
    -- Der erste Teil von "M ⊆ N ∧ ∃ …" ist hMN; der zweite (?_) bleibt zu zeigen.
    refine ⟨hMN, ?_⟩      -- ("refine" = wie exact, aber mit Lücken ?_)
    by_contra hkein       -- Annahme (für Widerspruch): kein y ∈ N mit y ∉ M ("by_contra")
    -- Dann wäre N ⊆ M – Widerspruch zu hnicht. Es genügt also, N ⊆ M zu zeigen.
    apply hnicht          -- ("apply hnicht": statt False genügt die Voraussetzung N ⊆ M)
    intro y hyN           -- Sei y ∈ N.
    by_contra hyM         -- Angenommen y ∉ M ...
    exact hkein ⟨y, hyN, hyM⟩   -- ... dann wäre y genau ein von hkein ausgeschlossenes Element.
  · -- "←": Sei M ⊆ N und y ∈ N mit y ∉ M.
    rintro ⟨hMN, y, hyN, hyM⟩
    -- Zu zeigen: M ⊆ N (das ist hMN) und ¬(N ⊆ M): wäre N ⊆ M (hNM), so wäre y ∈ M,
    -- Widerspruch zu hyM. ("fun hNM => …" = "Angenommen hNM, dann …")
    exact ⟨hMN, fun hNM => hyM (hNM hyN)⟩

/-- Definition Mengengleichheit: `M = N` genau dann, wenn `M ⊆ N` und `N ⊆ M`. -/
theorem gleich_iff_teilmengen (M N : Set α) : M = N ↔ M ⊆ N ∧ N ⊆ M := by
  constructor          -- beide Richtungen
  · -- "→":
    intro hgleich      -- Sei M = N (Annahme hgleich). ("intro" = "Wir nehmen an …")
    rw [hgleich]       -- Ersetze M durch N: zu zeigen ist N ⊆ N ∧ N ⊆ N.
    -- Jedes Element von N liegt in N: "fun x hx => hx" = "Sei x ∈ N (hx), dann ist hx der Beweis".
    exact ⟨fun x hx => hx, fun x hx => hx⟩
  · -- "←":
    rintro ⟨h1, h2⟩    -- Seien h1 : M ⊆ N und h2 : N ⊆ M.
    ext x              -- Mengengleichheit: für jedes x zeige x ∈ M ↔ x ∈ N ("ext x")
    constructor        -- beide Richtungen
    · intro hx         -- Sei x ∈ M.
      exact h1 hx      -- Wegen M ⊆ N ist x ∈ N.
    · intro hx         -- Sei x ∈ N.
      exact h2 hx      -- Wegen N ⊆ M ist x ∈ M.

/-- Die Reihenfolge der Elemente spielt keine Rolle: `{1,2,3} = {3,2,1}`. -/
example : ({1, 2, 3} : Finset ℕ) = {3, 2, 1} := by
  decide  -- endliche Mengen konkret vergleichen

/-- Mehrfach aufgeschriebene Elemente zählen nur einmal: `{1,2,2,3,3,3} = {1,2,3}`. -/
example : ({1, 2, 2, 3, 3, 3} : Finset ℕ) = {1, 2, 3} := by
  decide  -- endliche Mengen konkret vergleichen

/-- Die Inklusion `ℕ ⊂ ℤ` ist echt, bezeugt durch `-1 ∈ ℤ`, aber `-1 ∉ ℕ`.
Die natürlichen Zahlen innerhalb von ℤ sind in Lean das Bild der Umwandlung `ℕ → ℤ`,
`Set.range (fun n : ℕ => (n : ℤ))` („alle ganzen Zahlen der Form `(n : ℤ)` mit `n ∈ ℕ`“).

**Abweichung vom Skript:** Im Skript ist ℕ = {1, 2, 3, …}; in Lean beginnt ℕ bei 0 (entspricht ℕ₀). ℕ als Teilmenge von ℤ wird als Bild der Umwandlung `ℕ → ℤ` modelliert. Die Zeugen 2/3 ∉ ℤ und √2 ∉ ℚ sind nicht formalisiert. -/
example : (-1 : ℤ) ∉ Set.range (fun n : ℕ => (n : ℤ)) := by
  rintro ⟨n, hn⟩                     -- Annahme (für Widerspruch): (n : ℤ) = -1 für ein n ∈ ℕ.
  have hn' : (n : ℤ) = -1 := hn      -- hn noch einmal lesbar hingeschrieben
  omega                              -- (n : ℤ) ≥ 0, also ≠ -1: einfache Rechnung ("omega")

/-- Mengenbeschreibung durch Eigenschaft: `x ∈ {y ∈ M | P(y)}` ist äquivalent zu `x ∈ M ∧ P(x)`.
Das ist in Lean genau die Definition, daher `Iff.rfl`. -/
theorem mem_eigenschaft (M : Set α) (P : α → Prop) (x : α) :
    x ∈ {y ∈ M | P y} ↔ x ∈ M ∧ P x :=
  Iff.rfl

/-- Intervalle: Das geschlossene Intervall `[a,b]` heißt in Mathlib `Set.Icc a b`
(`Icc` = „interval closed closed“), und es gilt `x ∈ [a,b] ↔ a ≤ x ∧ x ≤ b`.
Analog: `(a,b)` = `Set.Ioo a b`, `(a,b]` = `Set.Ioc a b`, `[a,b)` = `Set.Ico a b`. -/
example (a b x : ℝ) : x ∈ Set.Icc a b ↔ a ≤ x ∧ x ≤ b := Iff.rfl

/-- Offenes Intervall: `x ∈ (a,b) ↔ a < x ∧ x < b`. -/
example (a b x : ℝ) : x ∈ Set.Ioo a b ↔ a < x ∧ x < b := Iff.rfl

/-! ### 4.1.1 Operationen auf Mengen -/

/-- Definition Schnitt: `x ∈ M ∩ N` genau dann, wenn `x ∈ M ∧ x ∈ N`. -/
theorem mem_schnitt (M N : Set α) (x : α) : x ∈ M ∩ N ↔ x ∈ M ∧ x ∈ N := Iff.rfl

/-- Definition Vereinigung: `x ∈ M ∪ N` genau dann, wenn `x ∈ M ∨ x ∈ N`. -/
theorem mem_vereinigung (M N : Set α) (x : α) : x ∈ M ∪ N ↔ x ∈ M ∨ x ∈ N := Iff.rfl

/-- Definition Differenz: `x ∈ M \ N` genau dann, wenn `x ∈ M ∧ x ∉ N`. -/
theorem mem_differenz (M N : Set α) (x : α) : x ∈ M \ N ↔ x ∈ M ∧ x ∉ N := Iff.rfl

/-- Beispiel: Für `A = {1,2,3}` und `B = {2,4,6}` ist `A ∩ B = {2}`, `A ∪ B = {1,2,3,4,6}`
und `A \ B = {1,3}`. -/
example : ({1, 2, 3} ∩ {2, 4, 6} : Finset ℕ) = {2} ∧
    ({1, 2, 3} ∪ {2, 4, 6} : Finset ℕ) = {1, 2, 3, 4, 6} ∧
    ({1, 2, 3} \ {2, 4, 6} : Finset ℕ) = {1, 3} := by
  decide  -- konkret ausrechnen

/-- Definition disjunkt: `M` und `N` sind disjunkt, wenn `M ∩ N = ∅`.
(Mathlib hat dafür `Disjoint M N`; für Mengen ist das dasselbe, siehe
`Set.disjoint_iff_inter_eq_empty`.) -/
def disjunkt (M N : Set α) : Prop := M ∩ N = ∅

/-- `{x ∈ U | P(x)}` und `{x ∈ U | ¬P(x)}` sind disjunkt (hier ist `U` der ganze Typ `α`).

**Abweichung vom Skript:** Das Universum U ist der ganze Typ `α`; statt {x ∈ U | P(x)} schreiben wir daher {x | P x}. -/
theorem disjunkt_eigenschaft (P : α → Prop) : disjunkt {x | P x} {x | ¬ P x} := by
  unfold disjunkt  -- Definition von "disjunkt" einsetzen ("unfold")
  ext x            -- Mengengleichheit elementweise: x ∈ linke Seite ↔ x ∈ ∅
  -- Übersetze in Logik: x ∈ A ∩ B ist x ∈ A ∧ x ∈ B; x ∈ {x | P x} ist P x; x ∈ ∅ ist False.
  -- ("simp only [...]" formt nur mit den genannten Regeln um)
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false]
  constructor          -- Zu zeigen: P x ∧ ¬P x ↔ False, beide Richtungen.
  · rintro ⟨hP, hnP⟩   -- Angenommen P x und ¬P x ...
    exact hnP hP       -- ... das ist ein Widerspruch.
  · intro hfalse       -- Angenommen False ...
    exact hfalse.elim  -- ... daraus folgt alles (".elim").

/-- Definition Komplement: `M̄ = U \ M`. In Lean ist das Universum `U` die Menge
`Set.univ` aller Elemente des Typs `α`, und das Komplement schreibt man `Mᶜ`.

**Abweichung vom Skript:** Das Universum U ist kein beliebiger Mengen-Parameter, sondern der ganze Grundtyp `α` (also `Set.univ`); die Voraussetzung M ⊆ U entfällt damit (sie gilt immer). Das Komplement ist in Mathlib direkt definiert; wir zeigen, dass es mit U \ M übereinstimmt. -/
theorem komplement_eq_differenz (M : Set α) : Mᶜ = Set.univ \ M := by
  ext x    -- elementweise
  -- x ∈ Mᶜ ist ¬(x ∈ M); x ∈ univ \ M ist True ∧ ¬(x ∈ M).
  simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ]
  constructor                 -- beide Richtungen
  · intro hx                  -- Sei x ∉ M.
    exact ⟨trivial, hx⟩       -- x ∈ U gilt immer ("trivial" beweist True), und x ∉ M.
  · intro hx                  -- Sei x ∈ U und x ∉ M.
    exact hx.2                -- Der zweite Teil ist x ∉ M.

/-! ### 4.1.2 Mengen und Logik

Im Skript werden alle Mengenoperationen auf `∧`, `∨`, `¬` zurückgeführt. Die Beweise unten
machen genau das: nach `ext x` und `simp only [...]` steht eine Aussage der Aussagenlogik da,
die wir mit den Gesetzen aus dem Kapitel Logik beweisen. Die Richtung „→“ der `↔`-Aussage
entspricht dabei der Inklusion „⊆“, die Richtung „←“ der Inklusion „⊇“. -/

/-- Satz von De Morgan (1): `(M ∩ N)ᶜ = Mᶜ ∪ Nᶜ`.

Der Beweis folgt der Gleichungskette im Skript.

**Abweichung vom Skript:** Das Universum U ist der Typ `α` (siehe oben), daher entfällt „x ∈ U“ in den Mengenbeschreibungen. -/
theorem deMorgan_schnitt (M N : Set α) : (M ∩ N)ᶜ = Mᶜ ∪ Nᶜ := by
  -- Gleichungskette wie im Skript ("calc"); jeder Schritt hat eine Begründung nach ":=".
  calc (M ∩ N)ᶜ
      = {x | ¬ (x ∈ M ∩ N)} := rfl                -- Einsetzen von ‾ ("rfl": per Definition gleich)
    _ = {x | ¬ (x ∈ M ∧ x ∈ N)} := rfl            -- Einsetzen von ∩ und Vereinfachung
    _ = {x | ¬ (x ∈ M) ∨ ¬ (x ∈ N)} := by         -- logischer De Morgan:
          ext x                                    --   für jedes x ist zu zeigen ...
          exact not_and_or                         --   ¬(A ∧ B) ↔ ¬A ∨ ¬B (Kapitel Logik)
    _ = {x | x ∈ Mᶜ ∨ x ∈ Nᶜ} := rfl              -- Vereinfachung (¬(x ∈ M) heißt x ∈ Mᶜ)
    _ = Mᶜ ∪ Nᶜ := rfl                            -- Einsetzen von ∪

/-- Satz von De Morgan (2): `(M ∪ N)ᶜ = Mᶜ ∩ Nᶜ`.

Im Skript „analog“; wir führen den Beweis hier elementweise.

**Abweichung vom Skript:** Das Skript sagt nur „analog“; wir führen statt der Gleichungskette einen elementweisen Beweis über „⊆“ und „⊇“. -/
theorem deMorgan_vereinigung (M N : Set α) : (M ∪ N)ᶜ = Mᶜ ∩ Nᶜ := by
  ext x    -- elementweise
  -- Übersetzung in Logik: ¬(x ∈ M ∨ x ∈ N) ↔ ¬(x ∈ M) ∧ ¬(x ∈ N)
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
  constructor                  -- "⊆" und "⊇"
  · -- "⊆":
    intro hx                   -- Sei x weder in M noch in N (hx).
    constructor                -- Zu zeigen: x ∉ M und x ∉ N.
    · intro hM                 -- Angenommen x ∈ M, ...
      exact hx (Or.inl hM)     -- ... dann x ∈ M ∨ x ∈ N (linke Seite, "Or.inl"), Widerspruch.
    · intro hN                 -- Angenommen x ∈ N, ...
      exact hx (Or.inr hN)     -- ... dann x ∈ M ∨ x ∈ N (rechte Seite, "Or.inr"), Widerspruch.
  · -- "⊇":
    intro hx hMN               -- Sei x ∉ M und x ∉ N (hx); angenommen x ∈ M ∨ x ∈ N (hMN).
    rcases hMN with hM | hN    -- Fallunterscheidung über das ∨ ("rcases ... with h1 | h2")
    · exact hx.1 hM            -- Fall x ∈ M: Widerspruch zu x ∉ M (erster Teil von hx).
    · exact hx.2 hN            -- Fall x ∈ N: Widerspruch zu x ∉ N (zweiter Teil von hx).

/-! #### Rechengesetze für Mengen -/

/-- Kommutativgesetz für `∩`: `M ∩ N = N ∩ M`. (Logik: `A ∧ B ↔ B ∧ A`) -/
theorem schnitt_komm (M N : Set α) : M ∩ N = N ∩ M := by
  ext x                           -- elementweise
  simp only [Set.mem_inter_iff]   -- in Logik: x ∈ M ∧ x ∈ N ↔ x ∈ N ∧ x ∈ M
  constructor                     -- "⊆" und "⊇"
  · rintro ⟨hM, hN⟩               -- "⊆": Sei x ∈ M und x ∈ N.
    exact ⟨hN, hM⟩                -- Dann x ∈ N und x ∈ M (Teile vertauscht).
  · rintro ⟨hN, hM⟩               -- "⊇": Sei x ∈ N und x ∈ M.
    exact ⟨hM, hN⟩                -- Dann x ∈ M und x ∈ N.

/-- Kommutativgesetz für `∪`: `M ∪ N = N ∪ M`. (Logik: `A ∨ B ↔ B ∨ A`) -/
theorem vereinigung_komm (M N : Set α) : M ∪ N = N ∪ M := by
  ext x                       -- elementweise
  simp only [Set.mem_union]   -- in Logik: x ∈ M ∨ x ∈ N ↔ x ∈ N ∨ x ∈ M
  constructor                 -- "⊆" und "⊇"
  · rintro (hM | hN)          -- "⊆": Fallunterscheidung x ∈ M oder x ∈ N.
    · right                   -- Fall x ∈ M: zeige die rechte Seite von x ∈ N ∨ x ∈ M ("right")
      exact hM
    · left                    -- Fall x ∈ N: zeige die linke Seite ("left")
      exact hN
  · rintro (hN | hM)          -- "⊇": Fallunterscheidung x ∈ N oder x ∈ M.
    · right                   -- Fall x ∈ N: rechte Seite von x ∈ M ∨ x ∈ N
      exact hN
    · left                    -- Fall x ∈ M: linke Seite
      exact hM

/-- Assoziativgesetz für `∩`: `(M ∩ N) ∩ O = M ∩ (N ∩ O)`. -/
theorem schnitt_assoz (M N O : Set α) : (M ∩ N) ∩ O = M ∩ (N ∩ O) := by
  ext x                           -- elementweise
  simp only [Set.mem_inter_iff]   -- in Logik: (A ∧ B) ∧ C ↔ A ∧ (B ∧ C)
  constructor                     -- "⊆" und "⊇"
  · rintro ⟨⟨hM, hN⟩, hO⟩         -- "⊆": Sei x ∈ M, x ∈ N, x ∈ O.
    exact ⟨hM, ⟨hN, hO⟩⟩          -- umgeklammert
  · rintro ⟨hM, ⟨hN, hO⟩⟩         -- "⊇": ebenso
    exact ⟨⟨hM, hN⟩, hO⟩

/-- Assoziativgesetz für `∪`: `(M ∪ N) ∪ O = M ∪ (N ∪ O)`. -/
theorem vereinigung_assoz (M N O : Set α) : (M ∪ N) ∪ O = M ∪ (N ∪ O) := by
  ext x                       -- elementweise
  simp only [Set.mem_union]   -- in Logik: (A ∨ B) ∨ C ↔ A ∨ (B ∨ C)
  constructor                 -- "⊆" und "⊇"
  · rintro ((hM | hN) | hO)   -- "⊆": drei Fälle x ∈ M, x ∈ N, x ∈ O
    · exact Or.inl hM                 -- x ∈ M: linke Seite
    · exact Or.inr (Or.inl hN)        -- x ∈ N: rechts, darin links
    · exact Or.inr (Or.inr hO)        -- x ∈ O: rechts, darin rechts
  · rintro (hM | (hN | hO))   -- "⊇": dieselben drei Fälle
    · exact Or.inl (Or.inl hM)        -- x ∈ M: links, darin links
    · exact Or.inl (Or.inr hN)        -- x ∈ N: links, darin rechts
    · exact Or.inr hO                 -- x ∈ O: rechte Seite

/-- Distributivgesetz: `M ∪ (N ∩ O) = (M ∪ N) ∩ (M ∪ O)`. -/
theorem vereinigung_distrib (M N O : Set α) : M ∪ (N ∩ O) = (M ∪ N) ∩ (M ∪ O) := by
  ext x                                         -- elementweise
  simp only [Set.mem_union, Set.mem_inter_iff]  -- in Logik: A ∨ (B ∧ C) ↔ (A ∨ B) ∧ (A ∨ C)
  constructor                                   -- "⊆" und "⊇"
  · rintro (hM | ⟨hN, hO⟩)             -- "⊆": Fall x ∈ M oder Fall x ∈ N ∩ O
    · exact ⟨Or.inl hM, Or.inl hM⟩     -- x ∈ M: dann in beiden Vereinigungen
    · exact ⟨Or.inr hN, Or.inr hO⟩     -- x ∈ N ∩ O: x ∈ M ∪ N und x ∈ M ∪ O
  · rintro ⟨h1, h2⟩                    -- "⊇": Sei x ∈ M ∪ N (h1) und x ∈ M ∪ O (h2).
    rcases h1 with hM | hN             -- Fallunterscheidung nach h1
    · exact Or.inl hM                  -- Fall x ∈ M: fertig
    · rcases h2 with hM | hO           -- Fall x ∈ N: unterscheide weiter nach h2
      · exact Or.inl hM                --   x ∈ M: fertig
      · exact Or.inr ⟨hN, hO⟩          --   x ∈ O: dann x ∈ N ∩ O

/-- Distributivgesetz: `M ∩ (N ∪ O) = (M ∩ N) ∪ (M ∩ O)`. -/
theorem schnitt_distrib (M N O : Set α) : M ∩ (N ∪ O) = (M ∩ N) ∪ (M ∩ O) := by
  ext x                                         -- elementweise
  simp only [Set.mem_inter_iff, Set.mem_union]  -- in Logik: A ∧ (B ∨ C) ↔ (A ∧ B) ∨ (A ∧ C)
  constructor                                   -- "⊆" und "⊇"
  · rintro ⟨hM, hN | hO⟩            -- "⊆": Sei x ∈ M und (x ∈ N oder x ∈ O).
    · exact Or.inl ⟨hM, hN⟩         -- Fall x ∈ N: x ∈ M ∩ N
    · exact Or.inr ⟨hM, hO⟩         -- Fall x ∈ O: x ∈ M ∩ O
  · rintro (⟨hM, hN⟩ | ⟨hM, hO⟩)    -- "⊇": Fall x ∈ M ∩ N oder Fall x ∈ M ∩ O
    · exact ⟨hM, Or.inl hN⟩         -- x ∈ M und x ∈ N ∪ O
    · exact ⟨hM, Or.inr hO⟩         -- x ∈ M und x ∈ N ∪ O

/-- Neutrales Element für `∩`: `M ∩ U = M`. -/
theorem schnitt_univ (M : Set α) : M ∩ Set.univ = M := by
  ext x                                          -- elementweise
  simp only [Set.mem_inter_iff, Set.mem_univ]    -- in Logik: x ∈ M ∧ True ↔ x ∈ M
  constructor                                    -- beide Richtungen
  · intro hx             -- Sei x ∈ M ∧ True.
    exact hx.1           -- Dann x ∈ M.
  · intro hx             -- Sei x ∈ M.
    exact ⟨hx, trivial⟩  -- Dann x ∈ M ∧ True.

/-- Neutrales Element für `∪`: `M ∪ ∅ = M`. -/
theorem vereinigung_leer (M : Set α) : M ∪ ∅ = M := by
  ext x                                                -- elementweise
  simp only [Set.mem_union, Set.mem_empty_iff_false]   -- in Logik: x ∈ M ∨ False ↔ x ∈ M
  constructor                                          -- beide Richtungen
  · rintro (hM | hfalse)   -- Fall x ∈ M oder Fall False
    · exact hM             -- Fall x ∈ M: fertig.
    · exact hfalse.elim    -- Fall False: unmöglich.
  · intro hM               -- Sei x ∈ M.
    exact Or.inl hM        -- Dann gilt die linke Seite von x ∈ M ∨ False.

/-- Existenz des Komplements: `M ∩ Mᶜ = ∅`. (Logik: `A ∧ ¬A` ist falsch) -/
theorem schnitt_komplement (M : Set α) : M ∩ Mᶜ = ∅ := by
  ext x   -- elementweise; in Logik: x ∈ M ∧ x ∉ M ↔ False
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false]
  constructor          -- beide Richtungen
  · rintro ⟨hM, hnM⟩   -- x ∈ M und x ∉ M ...
    exact hnM hM       -- ... Widerspruch.
  · intro hfalse       -- aus False ...
    exact hfalse.elim  -- ... folgt alles.

/-- Existenz des Komplements: `M ∪ Mᶜ = U`.
(Logik: `A ∨ ¬A` ist wahr – Satz vom ausgeschlossenen Dritten) -/
theorem vereinigung_komplement (M : Set α) : M ∪ Mᶜ = Set.univ := by
  ext x   -- elementweise; in Logik: x ∈ M ∨ x ∉ M ↔ True
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ]
  constructor        -- beide Richtungen
  · intro _          -- ("_" = diese Annahme brauchen wir nicht)
    trivial          -- True gilt immer.
  · intro _
    exact em (x ∈ M) -- Satz vom ausgeschlossenen Dritten ("em" = excluded middle)

/-- Aufgabe aus dem Skript: `(M \ N) ∩ O = (M ∩ O) \ (N ∩ O)`. -/
example (M N O : Set α) : (M \ N) ∩ O = (M ∩ O) \ (N ∩ O) := by
  ext x                                         -- elementweise
  simp only [Set.mem_inter_iff, Set.mem_sdiff]  -- in Logik übersetzen
  constructor                                   -- "⊆" und "⊇"
  · rintro ⟨⟨hM, hnN⟩, hO⟩    -- "⊆": Sei x ∈ M, x ∉ N, x ∈ O.
    -- x ∈ M ∩ O, und x ∉ N ∩ O, denn sonst wäre x ∈ N.
    exact ⟨⟨hM, hO⟩, fun hNO => hnN hNO.1⟩
  · rintro ⟨⟨hM, hO⟩, hnNO⟩   -- "⊇": Sei x ∈ M ∩ O und x ∉ N ∩ O.
    -- x ∉ N, denn sonst wäre x ∈ N ∩ O (wegen x ∈ O).
    exact ⟨⟨hM, fun hN => hnNO ⟨hN, hO⟩⟩, hO⟩

/-- Aufgabe aus dem Skript: `M \ (N \ O)` ist nicht immer gleich `(M \ N) \ O`.
Gegenbeispiel: `{1,2,3} \ ({1,2} \ {1}) = {1,3}`, aber `({1,2,3} \ {1,2}) \ {1} = {3}`. -/
example : ({1, 2, 3} \ ({1, 2} \ {1}) : Finset ℕ) ≠ ({1, 2, 3} \ {1, 2}) \ {1} := by
  decide  -- konkret ausrechnen

/-! #### Weitere Gesetze -/

/-- Absorptionsgesetz: `M ∩ (M ∪ N) = M`. -/
theorem absorption_schnitt (M N : Set α) : M ∩ (M ∪ N) = M := by
  ext x                                         -- elementweise
  simp only [Set.mem_inter_iff, Set.mem_union]  -- in Logik: A ∧ (A ∨ B) ↔ A
  constructor                                   -- "⊆" und "⊇"
  · intro hx                  -- Sei x ∈ M ∩ (M ∪ N).
    exact hx.1                -- erster Teil: x ∈ M
  · intro hM                  -- Sei x ∈ M.
    exact ⟨hM, Or.inl hM⟩     -- x ∈ M, und damit auch x ∈ M ∪ N

/-- Absorptionsgesetz: `M ∪ (M ∩ N) = M`. -/
theorem absorption_vereinigung (M N : Set α) : M ∪ (M ∩ N) = M := by
  ext x                                         -- elementweise
  simp only [Set.mem_union, Set.mem_inter_iff]  -- in Logik: A ∨ (A ∧ B) ↔ A
  constructor                                   -- "⊆" und "⊇"
  · rintro (hM | ⟨hM, _⟩)     -- Fall x ∈ M oder Fall x ∈ M ∩ N
    · exact hM                -- Fall x ∈ M: fertig
    · exact hM                -- Fall x ∈ M ∩ N: insbesondere x ∈ M
  · intro hM                  -- Sei x ∈ M.
    exact Or.inl hM           -- linke Seite der Vereinigung

/-- Idempotenzgesetz: `M ∪ M = M`. -/
theorem idempotenz_vereinigung (M : Set α) : M ∪ M = M := by
  ext x                       -- elementweise
  simp only [Set.mem_union]   -- in Logik: A ∨ A ↔ A
  constructor                 -- "⊆" und "⊇"
  · rintro (hM | hM) <;> exact hM   -- in beiden Fällen x ∈ M ("<;>" = in allen Fällen dasselbe)
  · intro hM                  -- Sei x ∈ M.
    exact Or.inl hM           -- linke Seite

/-- Idempotenzgesetz: `M ∩ M = M`. -/
theorem idempotenz_schnitt (M : Set α) : M ∩ M = M := by
  ext x                           -- elementweise
  simp only [Set.mem_inter_iff]   -- in Logik: A ∧ A ↔ A
  constructor                     -- "⊆" und "⊇"
  · intro hx                      -- Sei x ∈ M ∧ x ∈ M.
    exact hx.1                    -- erster Teil
  · intro hM                      -- Sei x ∈ M.
    exact ⟨hM, hM⟩                -- zweimal dasselbe

/-- Involutionsgesetz (doppeltes Komplement): `(Mᶜ)ᶜ = M`. (Logik: `¬¬A ↔ A`) -/
theorem involution (M : Set α) : Mᶜᶜ = M := by
  ext x                           -- elementweise
  simp only [Set.mem_compl_iff]   -- in Logik: ¬¬(x ∈ M) ↔ x ∈ M
  constructor                     -- "⊆" und "⊇"
  · intro hnn                 -- Sei ¬¬(x ∈ M).
    by_contra hn              -- Angenommen x ∉ M ("by_contra": Widerspruchsbeweis) ...
    exact hnn hn              -- ... Widerspruch zu ¬¬(x ∈ M).
  · intro hM hn               -- Sei x ∈ M und angenommen x ∉ M ...
    exact hn hM               -- ... Widerspruch.

/-- Extremalgesetz: `M ∪ U = U`. -/
theorem extremal_vereinigung (M : Set α) : M ∪ Set.univ = Set.univ := by
  ext x                                     -- elementweise
  simp only [Set.mem_union, Set.mem_univ]   -- in Logik: x ∈ M ∨ True ↔ True
  constructor                               -- beide Richtungen
  · intro _                                 -- egal was gilt ...
    trivial                                 -- ... True gilt immer.
  · intro _
    exact Or.inr trivial                    -- rechte Seite True

/-- Extremalgesetz: `M ∩ ∅ = ∅`. -/
theorem extremal_schnitt (M : Set α) : M ∩ ∅ = ∅ := by
  ext x                                                     -- elementweise
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false]    -- x ∈ M ∧ False ↔ False
  constructor                                               -- beide Richtungen
  · intro hx                 -- Sei x ∈ M ∧ False.
    exact hx.2               -- der zweite Teil ist False
  · intro hfalse             -- aus False ...
    exact hfalse.elim        -- ... folgt alles.

/-! ## 4.2 Kartesisches Produkt -/

/-- Definition kartesisches Produkt: `(x,y) ∈ M × N` genau dann, wenn `x ∈ M` und `y ∈ N`.
(In Lean: `M ×ˢ N`, per Definition.) -/
theorem mem_kreuzprodukt (M : Set α) (N : Set β) (x : α) (y : β) :
    (x, y) ∈ M ×ˢ N ↔ x ∈ M ∧ y ∈ N :=
  Iff.rfl

/-- Ist eine der Mengen leer, so ist das Kreuzprodukt leer: `M × ∅ = ∅`. -/
theorem kreuzprodukt_leer (M : Set α) : M ×ˢ (∅ : Set β) = ∅ := by
  ext ⟨x, y⟩      -- elementweise; ein Element des Produkts ist ein Paar (x, y)
  simp only [Set.mem_prod, Set.mem_empty_iff_false]   -- x ∈ M ∧ False ↔ False
  constructor     -- beide Richtungen
  · intro h       -- Sei x ∈ M und y ∈ ∅ (= False).
    exact h.2     -- Der zweite Teil ist False.
  · intro hfalse
    exact hfalse.elim   -- aus False folgt alles

/-- Beispiel: `{1} × {4} = {(1,4)}` und `{1,2} × {4,5,6}` hat die sechs Paare aus dem Skript. -/
example : ({1} ×ˢ {4} : Finset (ℕ × ℕ)) = {(1, 4)} ∧
    ({1, 2} ×ˢ {4, 5, 6} : Finset (ℕ × ℕ)) = {(1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6)} := by
  decide   -- konkret ausrechnen

/-- Distributivgesetz für `∪` und `×`: `(M ∪ N) × O = (M × O) ∪ (N × O)`. -/
theorem kreuz_vereinigung_links (M N : Set α) (O : Set β) :
    (M ∪ N) ×ˢ O = (M ×ˢ O) ∪ (N ×ˢ O) := by
  ext ⟨x, y⟩    -- elementweise für Paare (x, y)
  -- in Logik: (x ∈ M ∨ x ∈ N) ∧ y ∈ O ↔ (x ∈ M ∧ y ∈ O) ∨ (x ∈ N ∧ y ∈ O)
  simp only [Set.mem_prod, Set.mem_union]
  constructor                       -- "⊆" und "⊇"
  · rintro ⟨hM | hN, hO⟩            -- "⊆": y ∈ O und (Fall x ∈ M oder Fall x ∈ N)
    · exact Or.inl ⟨hM, hO⟩         -- (x,y) ∈ M × O
    · exact Or.inr ⟨hN, hO⟩         -- (x,y) ∈ N × O
  · rintro (⟨hM, hO⟩ | ⟨hN, hO⟩)    -- "⊇": Fall (x,y) ∈ M × O oder Fall (x,y) ∈ N × O
    · exact ⟨Or.inl hM, hO⟩         -- x ∈ M ∪ N und y ∈ O
    · exact ⟨Or.inr hN, hO⟩         -- x ∈ M ∪ N und y ∈ O

/-- Distributivgesetz für `∪` und `×`: `M × (N ∪ O) = (M × N) ∪ (M × O)`. -/
theorem kreuz_vereinigung_rechts (M : Set α) (N O : Set β) :
    M ×ˢ (N ∪ O) = (M ×ˢ N) ∪ (M ×ˢ O) := by
  ext ⟨x, y⟩                                -- elementweise für Paare
  simp only [Set.mem_prod, Set.mem_union]   -- in Logik übersetzen
  constructor                               -- "⊆" und "⊇"
  · rintro ⟨hM, hN | hO⟩            -- "⊆": x ∈ M und (Fall y ∈ N oder Fall y ∈ O)
    · exact Or.inl ⟨hM, hN⟩         -- (x,y) ∈ M × N
    · exact Or.inr ⟨hM, hO⟩         -- (x,y) ∈ M × O
  · rintro (⟨hM, hN⟩ | ⟨hM, hO⟩)    -- "⊇": Fall (x,y) ∈ M × N oder Fall (x,y) ∈ M × O
    · exact ⟨hM, Or.inl hN⟩         -- x ∈ M und y ∈ N ∪ O
    · exact ⟨hM, Or.inr hO⟩         -- x ∈ M und y ∈ N ∪ O

/-- Distributivgesetz für `∩` und `×`: `(M ∩ N) × O = (M × O) ∩ (N × O)`. -/
theorem kreuz_schnitt_links (M N : Set α) (O : Set β) :
    (M ∩ N) ×ˢ O = (M ×ˢ O) ∩ (N ×ˢ O) := by
  ext ⟨x, y⟩                                    -- elementweise für Paare
  simp only [Set.mem_prod, Set.mem_inter_iff]   -- in Logik übersetzen
  constructor                                   -- "⊆" und "⊇"
  · rintro ⟨⟨hM, hN⟩, hO⟩           -- "⊆": x ∈ M, x ∈ N, y ∈ O
    exact ⟨⟨hM, hO⟩, ⟨hN, hO⟩⟩      -- (x,y) ∈ M × O und (x,y) ∈ N × O
  · rintro ⟨⟨hM, hO⟩, ⟨hN, _⟩⟩      -- "⊇": (x,y) ∈ M × O und (x,y) ∈ N × O
    exact ⟨⟨hM, hN⟩, hO⟩            -- x ∈ M ∩ N und y ∈ O

/-- Distributivgesetz für `∩` und `×`: `M × (N ∩ O) = (M × N) ∩ (M × O)`. -/
theorem kreuz_schnitt_rechts (M : Set α) (N O : Set β) :
    M ×ˢ (N ∩ O) = (M ×ˢ N) ∩ (M ×ˢ O) := by
  ext ⟨x, y⟩                                    -- elementweise für Paare
  simp only [Set.mem_prod, Set.mem_inter_iff]   -- in Logik übersetzen
  constructor                                   -- "⊆" und "⊇"
  · rintro ⟨hM, ⟨hN, hO⟩⟩           -- "⊆": x ∈ M, y ∈ N, y ∈ O
    exact ⟨⟨hM, hN⟩, ⟨hM, hO⟩⟩      -- (x,y) ∈ M × N und (x,y) ∈ M × O
  · rintro ⟨⟨hM, hN⟩, ⟨_, hO⟩⟩      -- "⊇": (x,y) ∈ M × N und (x,y) ∈ M × O
    exact ⟨hM, ⟨hN, hO⟩⟩            -- x ∈ M und y ∈ N ∩ O

/-- Distributivgesetz für `\` und `×`: `(M \ N) × O = (M × O) \ (N × O)`. -/
theorem kreuz_differenz_links (M N : Set α) (O : Set β) :
    (M \ N) ×ˢ O = (M ×ˢ O) \ (N ×ˢ O) := by
  ext ⟨x, y⟩    -- elementweise für Paare
  -- in Logik: (x ∈ M ∧ x ∉ N) ∧ y ∈ O ↔ (x ∈ M ∧ y ∈ O) ∧ ¬(x ∈ N ∧ y ∈ O)
  simp only [Set.mem_prod, Set.mem_sdiff]
  constructor                       -- "⊆" und "⊇"
  · rintro ⟨⟨hM, hnN⟩, hO⟩          -- "⊆": Sei x ∈ M, x ∉ N, y ∈ O.
    -- (x,y) ∈ M × O; und (x,y) ∉ N × O, da sonst x ∈ N.
    exact ⟨⟨hM, hO⟩, fun hNO => hnN hNO.1⟩
  · rintro ⟨⟨hM, hO⟩, hnNO⟩         -- "⊇": Sei x ∈ M, y ∈ O und (x,y) ∉ N × O.
    -- x ∉ N, denn sonst wäre (x,y) ∈ N × O.
    exact ⟨⟨hM, fun hN => hnNO ⟨hN, hO⟩⟩, hO⟩

/-- Distributivgesetz für `\` und `×`: `M × (N \ O) = (M × N) \ (M × O)`. -/
theorem kreuz_differenz_rechts (M : Set α) (N O : Set β) :
    M ×ˢ (N \ O) = (M ×ˢ N) \ (M ×ˢ O) := by
  ext ⟨x, y⟩                                -- elementweise für Paare
  simp only [Set.mem_prod, Set.mem_sdiff]   -- in Logik übersetzen
  constructor                               -- "⊆" und "⊇"
  · rintro ⟨hM, ⟨hN, hnO⟩⟩          -- "⊆": Sei x ∈ M, y ∈ N, y ∉ O.
    -- (x,y) ∈ M × N; und (x,y) ∉ M × O, da sonst y ∈ O.
    exact ⟨⟨hM, hN⟩, fun hMO => hnO hMO.2⟩
  · rintro ⟨⟨hM, hN⟩, hnMO⟩         -- "⊇": Sei x ∈ M, y ∈ N und (x,y) ∉ M × O.
    -- y ∉ O, denn sonst wäre (x,y) ∈ M × O.
    exact ⟨hM, ⟨hN, fun hO => hnMO ⟨hM, hO⟩⟩⟩

/-! ### 4.2.1 Allgemeines kartesisches Produkt

Ein `n`-Tupel `(x₁, …, xₙ)` stellen wir in Lean als Funktion `x : Fin n → α` dar:
`x i` ist die `i`-te Komponente. Achtung: `Fin n = {0, 1, …, n-1}`, die Positionen werden
also ab `0` gezählt (nicht ab `1` wie im Skript). -/

/-- Allgemeines kartesisches Produkt `M₁ × ⋯ × Mₙ = {(x₁,…,xₙ) | x₁ ∈ M₁, …, xₙ ∈ Mₙ}`.
(Mathlib: `Set.pi Set.univ M`.)

**Abweichung vom Skript:** Ein n-Tupel (x₁,…,xₙ) wird als Funktion `Fin n → α` dargestellt, Positionen werden ab 0 gezählt; außerdem stammen alle Komponenten aus demselben Grundtyp `α`. -/
def kartProd {n : ℕ} (M : Fin n → Set α) : Set (Fin n → α) :=
  {x | ∀ i, x i ∈ M i}

/-- Ist eine der Mengen `Mᵢ` leer, so ist `M₁ × ⋯ × Mₙ = ∅`. -/
theorem kartProd_leer {n : ℕ} (M : Fin n → Set α) (i : Fin n) (hi : M i = ∅) :
    kartProd M = ∅ := by
  ext x    -- elementweise für Tupel x
  -- x ∈ kartProd M bedeutet ∀ j, x j ∈ M j; x ∈ ∅ ist False.
  simp only [kartProd, Set.mem_setOf_eq, Set.mem_empty_iff_false]
  constructor                    -- beide Richtungen
  · intro hx                     -- Sei x im Produkt, also x j ∈ M j für alle j.
    have hxi : x i ∈ M i := hx i -- insbesondere für die i-te Komponente
    rw [hi] at hxi               -- M i = ∅ einsetzen ("rw ... at h" = in der Annahme h ersetzen)
    exact hxi                    -- x i ∈ ∅ ist (per Definition) False.
  · intro hfalse                 -- aus False ...
    exact hfalse.elim            -- ... folgt alles.

/-! ## 4.3 Mächtigkeiten und Zählformeln

Ab hier arbeiten wir mit endlichen Mengen `Finset α`; `M.card` ist die Mächtigkeit `|M|`.
Um Elemente vergleichen zu können, braucht Lean die Annahme `[DecidableEq α]`
(„Gleichheit von Elementen ist entscheidbar“) – das ist eine technische Voraussetzung.
Achtung: In ℕ ist die Subtraktion „abgeschnitten“ (`3 - 5 = 0`); deshalb müssen wir bei
Formeln mit `-` manchmal zusätzlich wissen, dass nichts Negatives herauskommt. -/

section Maechtigkeiten

variable [DecidableEq α] [DecidableEq β]

/-- Beispiele: `|{-1,0,1,2,3,4}| = 6` und `|∅| = 0`. -/
example : ({-1, 0, 1, 2, 3, 4} : Finset ℤ).card = 6 ∧ (∅ : Finset ℕ).card = 0 := by
  decide   -- konkret abzählen

/-- Satz: Seien `M, N` endlich mit `M ⊆ N`. Dann gilt `|N \ M| = |N| - |M|`.

Im Skript „offensichtlich“. Begründung: `N` zerfällt in die disjunkten Teile `N \ M` und `M`.

**Abweichung vom Skript:** Das Skript nennt den Satz „offensichtlich“; wir führen einen kurzen Beweis über die disjunkte Zerlegung N = (N \ M) ∪ M und benutzen dafür die Mathlib-Lemmas `sdiff_union_of_subset`, `sdiff_disjoint` und `card_union_of_disjoint`. -/
theorem card_differenz {M N : Finset α} (h : M ⊆ N) : (N \ M).card = N.card - M.card := by
  -- (N \ M) ∪ M = N, denn M ⊆ N (Mathlib-Lemma sdiff_union_of_subset)
  have hzerl : (N \ M) ∪ M = N := Finset.sdiff_union_of_subset h
  -- N \ M und M sind disjunkt (Mathlib-Lemma sdiff_disjoint)
  have hdisj : Disjoint (N \ M) M := Finset.sdiff_disjoint
  -- Mächtigkeit einer disjunkten Vereinigung ist die Summe der Mächtigkeiten
  have hsumme : ((N \ M) ∪ M).card = (N \ M).card + M.card :=
    Finset.card_union_of_disjoint hdisj
  rw [hzerl] at hsumme   -- also |N| = |N \ M| + |M|
  omega                  -- umstellen: |N \ M| = |N| - |M| ("omega" = lineare Rechnung)

/-- Mächtigkeit des Komplements: Für ein endliches Universum `U` und `M ⊆ U` gilt
`|M̄| = |U \ M| = |U| - |M|`.

**Abweichung vom Skript:** Das Komplement wird hier direkt als `U \ M` mit einer endlichen Menge `U` geschrieben (nicht als `Mᶜ` im Typ `α`). -/
theorem card_komplement {U M : Finset α} (h : M ⊆ U) : (U \ M).card = U.card - M.card :=
  card_differenz h   -- Spezialfall des vorigen Satzes (mit N = U)

/-- Summenformel: Für endliche `M, N` gilt `|M ∪ N| = |M| + |N| - |M ∩ N|`.

Beweis wie im Skript: `M ∪ N` setzt sich aus den drei disjunkten Mengen
`M \ N`, `N \ M` und `M ∩ N` zusammen. -/
theorem summenformel (M N : Finset α) :
    (M ∪ N).card = M.card + N.card - (M ∩ N).card := by
  -- Schritt 1: M ∪ N = (M \ N) ∪ (N \ M) ∪ (M ∩ N)
  have hzerl : M ∪ N = (M \ N) ∪ (N \ M) ∪ (M ∩ N) := by
    ext x    -- elementweise
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]   -- in Logik übersetzen
    constructor                                  -- "⊆" und "⊇"
    · rintro (hM | hN)                           -- "⊆": Fall x ∈ M oder Fall x ∈ N
      · by_cases hN : x ∈ N                      -- Fall x ∈ M: liegt x auch in N?
        · exact Or.inr ⟨hM, hN⟩                  --   ja: x ∈ M ∩ N
        · exact Or.inl (Or.inl ⟨hM, hN⟩)         --   nein: x ∈ M \ N
      · by_cases hM : x ∈ M                      -- Fall x ∈ N: liegt x auch in M?
        · exact Or.inr ⟨hM, hN⟩                  --   ja: x ∈ M ∩ N
        · exact Or.inl (Or.inr ⟨hN, hM⟩)         --   nein: x ∈ N \ M
    · rintro ((⟨hM, _⟩ | ⟨hN, _⟩) | ⟨hM, _⟩)     -- "⊇": drei Fälle
      · exact Or.inl hM                          -- x ∈ M \ N: insbesondere x ∈ M
      · exact Or.inr hN                          -- x ∈ N \ M: insbesondere x ∈ N
      · exact Or.inl hM                          -- x ∈ M ∩ N: insbesondere x ∈ M
  -- Schritt 2: Die drei Teile sind paarweise disjunkt.
  have hd1 : Disjoint (M \ N) (N \ M) := by
    rw [Finset.disjoint_left]       -- disjunkt heißt: kein x liegt in beiden
    intro x hx1 hx2                 -- Angenommen x ∈ M \ N und x ∈ N \ M.
    rw [Finset.mem_sdiff] at hx1 hx2  -- hx1 : x ∈ M ∧ x ∉ N, hx2 : x ∈ N ∧ x ∉ M
    exact hx1.2 hx2.1               -- x ∉ N, aber x ∈ N: Widerspruch
  have hd2 : Disjoint ((M \ N) ∪ (N \ M)) (M ∩ N) := by
    rw [Finset.disjoint_left]       -- kein x liegt in beiden
    intro x hx1 hx2                 -- Angenommen x liegt in beiden.
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hx1  -- in Logik übersetzen
    rw [Finset.mem_inter] at hx2                                       -- x ∈ M ∧ x ∈ N
    rcases hx1 with ⟨_, hnN⟩ | ⟨_, hnM⟩   -- Fall x ∈ M \ N oder Fall x ∈ N \ M
    · exact hnN hx2.2               -- x ∉ N, aber x ∈ M ∩ N: Widerspruch
    · exact hnM hx2.1               -- x ∉ M, aber x ∈ M ∩ N: Widerspruch
  -- Schritt 3: M \ N = M \ (M ∩ N) und N \ M = N \ (M ∩ N)
  have hMN : M \ N = M \ (M ∩ N) := by
    ext x                                              -- elementweise
    simp only [Finset.mem_sdiff, Finset.mem_inter]     -- in Logik übersetzen
    constructor                                        -- "⊆" und "⊇"
    · rintro ⟨hM, hnN⟩                   -- Sei x ∈ M, x ∉ N.
      exact ⟨hM, fun h => hnN h.2⟩       -- x ∉ M ∩ N, sonst wäre x ∈ N.
    · rintro ⟨hM, hnMN⟩                  -- Sei x ∈ M, x ∉ M ∩ N.
      exact ⟨hM, fun hN => hnMN ⟨hM, hN⟩⟩  -- x ∉ N, sonst wäre x ∈ M ∩ N.
  have hNM : N \ M = N \ (M ∩ N) := by
    ext x                                              -- elementweise
    simp only [Finset.mem_sdiff, Finset.mem_inter]     -- in Logik übersetzen
    constructor                                        -- "⊆" und "⊇"
    · rintro ⟨hN, hnM⟩                   -- Sei x ∈ N, x ∉ M.
      exact ⟨hN, fun h => hnM h.1⟩       -- x ∉ M ∩ N, sonst wäre x ∈ M.
    · rintro ⟨hN, hnMN⟩                  -- Sei x ∈ N, x ∉ M ∩ N.
      exact ⟨hN, fun hM => hnMN ⟨hM, hN⟩⟩  -- x ∉ M, sonst wäre x ∈ M ∩ N.
  -- M ∩ N ist Teilmenge von M und von N, also |M ∩ N| ≤ |M| und |M ∩ N| ≤ |N|.
  have hsub1 : M ∩ N ⊆ M := Finset.inter_subset_left
  have hsub2 : M ∩ N ⊆ N := Finset.inter_subset_right
  have hle1 : (M ∩ N).card ≤ M.card := Finset.card_le_card hsub1
  have hle2 : (M ∩ N).card ≤ N.card := Finset.card_le_card hsub2
  -- Schritt 4: die Rechnung aus dem Skript
  calc (M ∪ N).card
      = ((M \ N) ∪ (N \ M) ∪ (M ∩ N)).card := by rw [← hzerl]   -- Zerlegung (Schritt 1)
    _ = (M \ N).card + (N \ M).card + (M ∩ N).card := by        -- disjunkt (Schritt 2)
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    _ = (M \ (M ∩ N)).card + (N \ (M ∩ N)).card + (M ∩ N).card := by
          rw [← hMN, ← hNM]                                     -- Schritt 3
    _ = (M.card - (M ∩ N).card) + (N.card - (M ∩ N).card) + (M ∩ N).card := by
          rw [card_differenz hsub1, card_differenz hsub2]       -- |N \ M| = |N| - |M| für M ⊆ N
    _ = M.card + N.card - (M ∩ N).card := by
          omega   -- Zusammenfassen (hle1, hle2 sichern ab, dass "-" hier echt ist)

/-- Summenformel ohne Subtraktion: `|M ∪ N| + |M ∩ N| = |M| + |N|`. -/
theorem summenformel_add (M N : Finset α) :
    (M ∪ N).card + (M ∩ N).card = M.card + N.card := by
  have hsumme := summenformel M N   -- die Summenformel von oben
  -- |M ∩ N| ≤ |M|, damit die Subtraktion oben "echt" ist
  have hle : (M ∩ N).card ≤ M.card := Finset.card_le_card Finset.inter_subset_left
  omega                             -- umstellen

/-- Summenformel für disjunkte Mengen: `|M ∪ N| = |M| + |N|`.

**Abweichung vom Skript:** „Disjunkt“ ist als Voraussetzung `M ∩ N = ∅` formuliert (wie in der Skript-Definition). -/
theorem summenformel_disjunkt (M N : Finset α) (h : M ∩ N = ∅) :
    (M ∪ N).card = M.card + N.card := by
  rw [summenformel M N, h]   -- Summenformel anwenden und M ∩ N = ∅ einsetzen ...
  rfl                        -- ... |∅| = 0, und "a - 0 = a" gilt per Definition

/-- Beispiel: Für `M = {1,2,3}` und `N = {2,3,4}` ist `|M ∪ N| = 3 + 3 - 2 = 4`. -/
example : (({1, 2, 3} : Finset ℕ) ∪ {2, 3, 4}).card = 4 := by
  rw [summenformel]   -- Summenformel anwenden
  decide              -- 3 + 3 - 2 = 4 ausrechnen

/-- Summenformel für drei Mengen:
`|M ∪ N ∪ O| = |M|+|N|+|O| - |M∩N| - |M∩O| - |N∩O| + |M∩N∩O|`.

Das Skript begründet dies durch Abzählen, wie oft jedes Element gezählt wird. Wir rechnen
hier stattdessen mit der Summenformel für zwei Mengen (dreimal angewendet). Damit die
Subtraktionen keine Probleme machen, rechnen wir in ℤ (`(n : ℤ)` wandelt `n ∈ ℕ` nach ℤ um).

**Abweichung vom Skript:** Die Aussage ist in ℤ formuliert (wegen der abgeschnittenen Subtraktion in ℕ), und der Beweis rechnet mit der Summenformel für zwei Mengen statt mit dem Abzählargument des Skripts. -/
theorem summenformel_drei (M N O : Finset α) :
    ((M ∪ N ∪ O).card : ℤ) = M.card + N.card + O.card
      - (M ∩ N).card - (M ∩ O).card - (N ∩ O).card + (M ∩ N ∩ O).card := by
  have h1 := summenformel_add (M ∪ N) O   -- Summenformel für (M ∪ N) und O
  have h2 := summenformel_add M N         -- Summenformel für M und N
  -- (M ∪ N) ∩ O = (M ∩ O) ∪ (N ∩ O)  (Distributivgesetz, Mathlib: union_inter_distrib_right)
  have hdist : (M ∪ N) ∩ O = (M ∩ O) ∪ (N ∩ O) := Finset.union_inter_distrib_right M N O
  -- (M ∩ O) ∩ (N ∩ O) = M ∩ N ∩ O
  have hschnitt : (M ∩ O) ∩ (N ∩ O) = M ∩ N ∩ O := by
    ext x                            -- elementweise
    simp only [Finset.mem_inter]     -- in Logik übersetzen
    constructor                      -- "⊆" und "⊇"
    · rintro ⟨⟨hM, hO⟩, ⟨hN, _⟩⟩     -- x ∈ M, O, N ...
      exact ⟨⟨hM, hN⟩, hO⟩           -- ... also x ∈ M ∩ N ∩ O
    · rintro ⟨⟨hM, hN⟩, hO⟩          -- x ∈ M, N, O ...
      exact ⟨⟨hM, hO⟩, ⟨hN, hO⟩⟩     -- ... also x ∈ (M ∩ O) ∩ (N ∩ O)
  have h3 := summenformel_add (M ∩ O) (N ∩ O)   -- Summenformel für (M ∩ O) und (N ∩ O)
  rw [hschnitt] at h3                -- Schnitt vereinfachen
  rw [hdist] at h1                   -- Distributivgesetz einsetzen
  omega   -- Jetzt nur noch die Gleichungen h1, h2, h3 kombinieren (lineare Rechnung)

/-- Siebformel (Prinzip von Inklusion und Exklusion): Für endliche Mengen `M_i` (`i ∈ s`) ist
`|⋃ M_i| = α₁ - α₂ + α₃ - …`, wobei `αⱼ` die Summe der Mächtigkeiten aller Schnitte von `j`
der Mengen ist.

In Lean: Wir summieren über alle nichtleeren Indexmengen `t ⊆ s`; der Schnitt der `M_i`
mit `i ∈ t` (`t.inf' _ M`) geht mit Vorzeichen `(-1)^(|t|+1)` ein, also `+` für `|t| = 1`,
`-` für `|t| = 2`, usw. Das Skript gibt keinen Beweis an; wir verwenden das Mathlib-Lemma.

**Abweichung vom Skript:** Die Mengen sind durch eine beliebige endliche Indexmenge `s` indiziert, die αᵢ werden als eine Summe über alle nichtleeren Teilmengen `t ⊆ s` mit Vorzeichen (−1)^(|t|+1) geschrieben (Aussage in ℤ), und der Beweis ist das Mathlib-Lemma `inclusion_exclusion_card_biUnion`. -/
theorem siebformel {ι : Type*} [DecidableEq ι] (s : Finset ι) (M : ι → Finset α) :
    ((s.biUnion M).card : ℤ) = ∑ t : s.powerset.filter (·.Nonempty),
      (-1 : ℤ) ^ (t.1.card + 1) * (t.1.inf' (Finset.mem_filter.1 t.2).2 M).card :=
  Finset.inclusion_exclusion_card_biUnion s M

/-- Produktformel: `|M × N| = |M| · |N|`.

Beweis wie im Skript: Für jedes `x ∈ M` gibt es `|N|` Paare `(x, y)` mit `y ∈ N`.
Formal: `M × N` ist die disjunkte Vereinigung der „Zeilen“ `{(x,y) | y ∈ N}` für `x ∈ M`,
jede Zeile hat `|N|` Elemente, und es gibt `|M|` Zeilen.

**Abweichung vom Skript:** Die Zerlegung in Zeilen und das Zusammenzählen benutzen die Mathlib-Lemmas `product_eq_biUnion` und `card_biUnion`. -/
theorem produktformel (M : Finset α) (N : Finset β) :
    (M ×ˢ N).card = M.card * N.card := by
  -- M × N = ⋃_{x ∈ M} {(x, y) | y ∈ N}   (Mathlib-Lemma product_eq_biUnion)
  rw [Finset.product_eq_biUnion]
  -- Mächtigkeit einer disjunkten Vereinigung = Summe der Mächtigkeiten der Teile;
  -- es entstehen zwei Ziele: die Summe ausrechnen, und die Disjunktheit nachweisen.
  rw [Finset.card_biUnion]
  · -- Ziel 1: Jede Zeile hat |N| Elemente, also Summe = |M| · |N|.
    calc ∑ x ∈ M, (N.image fun y => (x, y)).card
        = ∑ x ∈ M, N.card := by
            apply Finset.sum_congr rfl    -- summandenweise: für jedes x ∈ M ...
            intro x _                     -- Sei x ∈ M.
            -- ... ist y ↦ (x, y) injektiv, also hat die Zeile genau |N| Elemente.
            apply Finset.card_image_of_injective
            intro y1 y2 hgleich           -- Aus (x, y1) = (x, y2) ...
            exact (Prod.ext_iff.mp hgleich).2   -- ... folgt (zweite Komponente) y1 = y2.
      _ = M.card * N.card := by
            rw [Finset.sum_const, smul_eq_mul]  -- |M|-mal der Summand |N| ergibt |M| · |N|
  · -- Ziel 2: Verschiedene Zeilen sind disjunkt.
    intro x1 _ x2 _ hverschieden          -- Seien x1, x2 ∈ M mit x1 ≠ x2.
    rw [Function.onFun, Finset.disjoint_left]   -- disjunkt: kein Paar liegt in beiden Zeilen
    intro p hp1 hp2                       -- Angenommen, p liegt in Zeile x1 und in Zeile x2.
    rw [Finset.mem_image] at hp1 hp2      -- d.h. p = (x1, y1) und p = (x2, y2) für gewisse y
    obtain ⟨y1, _, hy1⟩ := hp1            -- p = (x1, y1)  ("obtain" packt das ∃ aus)
    obtain ⟨y2, _, hy2⟩ := hp2            -- p = (x2, y2)
    rw [← hy1] at hy2                     -- also (x2, y2) = (x1, y1)
    exact hverschieden (Prod.ext_iff.mp hy2).1.symm   -- erste Komponente: x1 = x2, Widerspruch

-- (`omit …`: die technische Annahme `DecidableEq α` wird hier nicht gebraucht)
omit [DecidableEq α] in
/-- Produktformel für `k` Mengen: `|M₁ × ⋯ × M_k| = |M₁| · ⋯ · |M_k|`.
(`Fintype.piFinset M` ist das allgemeine kartesische Produkt der endlichen Mengen `M i` als
Menge von Tupeln `Fin k → α`.) Das Skript verschiebt den Beweis auf später (Induktion);
wir verwenden das Mathlib-Lemma.

**Abweichung vom Skript:** Kein Skriptbeweis vorhanden; wir verwenden das Mathlib-Lemma `Fintype.card_piFinset`. Tupel sind Funktionen `Fin k → α` (siehe `kartProd`). -/
theorem produktformel_allgemein {k : ℕ} (M : Fin k → Finset α) :
    (Fintype.piFinset M).card = ∏ i, (M i).card :=
  Fintype.card_piFinset M

/-- Beispiel: Ein Schachbrett `{A,…,H} × {1,…,8}` hat `8 · 8 = 64` Felder.
(Die Spalten `A,…,H` und Zeilen `1,…,8` nummerieren wir hier mit `0,…,7`.)

**Abweichung vom Skript:** Statt {A,…,H} × {1,…,8} verwenden wir {0,…,7} × {0,…,7}. -/
example : ((Finset.range 8) ×ˢ (Finset.range 8)).card = 64 := by
  rw [produktformel]   -- |M × N| = |M| · |N|
  decide               -- 8 · 8 = 64

/-- Binäre `n`-Tupel `(b₁, …, bₙ)` mit `bᵢ ∈ {0,1}`: Funktionen `Fin n → Fin 2`
(`Fin 2 = {0, 1}`).

**Abweichung vom Skript:** Statt {0,1}ⁿ als n-faches Kreuzprodukt verwenden wir Funktionen `Fin n → Fin 2`. -/
abbrev BinTupel (n : ℕ) := Fin n → Fin 2

/-- Die Anzahl der binären `n`-Tupel ist `2^n`.

Beweis wie im Skript: Produktformel für das `n`-fache Kreuzprodukt von `{0,1}`:
`|{0,1}^n| = |{0,1}|^n = 2^n`. (`Fintype.card T` ist die Anzahl der Elemente eines
endlichen Typs `T`; `Fintype.card_fun` ist die Produktformel für Tupel/Funktionen.)

**Abweichung vom Skript:** Die Produktformel für das n-fache Produkt ist das Mathlib-Lemma `Fintype.card_fun`. -/
theorem anzahl_binTupel (n : ℕ) : Fintype.card (BinTupel n) = 2 ^ n := by
  calc Fintype.card (BinTupel n)
      = Fintype.card (Fin 2) ^ Fintype.card (Fin n) := Fintype.card_fun  -- Produktformel
    _ = 2 ^ n := by rw [Fintype.card_fin, Fintype.card_fin]  -- |{0,1}| = 2, |{1,…,n}| = n

/-- Beispiel: `𝒫({1,2}) = {∅, {1}, {2}, {1,2}}`. (In Lean heißt die Potenzmenge
einer endlichen Menge `M.powerset`.) -/
example : ({1, 2} : Finset ℕ).powerset = {∅, {1}, {2}, {1, 2}} := by
  decide   -- konkret ausrechnen

/-- Kodierung einer Teilmenge `N ⊆ {x₁,…,xₙ}` als binäres Tupel `B_N` wie im Skript:
`b_{N,i} = 1`, wenn `xᵢ ∈ N`, und `0` sonst. Die Grundmenge ist hier `Fin n = {0,…,n-1}`
(also `xᵢ = i`); eine Teilmenge ist ein `Finset (Fin n)`. -/
def kodiere {n : ℕ} (N : Finset (Fin n)) : BinTupel n :=
  fun i => if i ∈ N then 1 else 0

/-- Umkehrung: Ein binäres Tupel `b` repräsentiert die Teilmenge `{xᵢ | bᵢ = 1}`. -/
def dekodiere {n : ℕ} (b : BinTupel n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => b i = 1)

/-- Satz (Mächtigkeit der Potenzmenge): Eine `n`-elementige Menge hat genau `2^n` Teilmengen.

Beweis wie im Skript: Teilmengen und binäre `n`-Tupel entsprechen sich eineindeutig
(`kodiere` und `dekodiere` sind zueinander invers). Also gibt es genauso viele Teilmengen
wie binäre `n`-Tupel, und das sind `2^n`.

**Abweichung vom Skript:** Die n-elementige Menge ist konkret `Fin n = {0,…,n-1}` (die Nummerierung x₁,…,xₙ des Skripts ist damit fest); die Aussage wird als Anzahl der Elemente des Typs `Finset (Fin n)` formuliert. -/
theorem anzahl_teilmengen (n : ℕ) : Fintype.card (Finset (Fin n)) = 2 ^ n := by
  -- Die Bijektion zwischen Teilmengen und binären Tupeln
  -- ("≃" = Bijektion, gegeben durch Hin- und Rückrichtung, die zueinander invers sind)
  let bij : Finset (Fin n) ≃ BinTupel n :=
    { toFun := kodiere          -- Hinrichtung: Teilmenge ↦ Tupel
      invFun := dekodiere       -- Rückrichtung: Tupel ↦ Teilmenge
      left_inv := by            -- dekodiere (kodiere N) = N:
        intro N                 -- Sei N eine Teilmenge.
        ext i                   -- elementweise: i ∈ dekodiere (kodiere N) ↔ i ∈ N
        -- ausschreiben: (if i ∈ N then 1 else 0) = 1 ↔ i ∈ N
        simp only [dekodiere, kodiere, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ N                -- Fallunterscheidung: i ∈ N oder nicht
        · simp only [hi, if_true]          -- Fall i ∈ N: 1 = 1 ↔ True, stimmt
        · simp only [hi, if_false]         -- Fall i ∉ N: noch zu zeigen 0 = 1 ↔ False
          decide                           -- stimmt (konkret ausrechnen)
      right_inv := by           -- kodiere (dekodiere b) = b:
        intro b                 -- Sei b ein binäres Tupel.
        funext i                -- Gleichheit von Tupeln: komponentenweise ("funext")
        -- ausschreiben: (if b i = 1 then 1 else 0) = b i
        simp only [kodiere, dekodiere, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hb : b i = 1              -- Fallunterscheidung: b i = 1 oder nicht
        · rw [if_pos hb, hb]               -- Fall b i = 1: beide Seiten 1
        · rw [if_neg hb]                   -- Fall b i ≠ 1: links steht 0 ...
          omega                            -- ... und b i ∈ {0,1}, b i ≠ 1, also b i = 0
      }
  calc Fintype.card (Finset (Fin n))
      = Fintype.card (BinTupel n) := Fintype.card_congr bij  -- gleich viele (Bijektion)
    _ = 2 ^ n := anzahl_binTupel n                            -- binäre n-Tupel

-- (`omit …`: die technische Annahme `DecidableEq α` wird hier nicht gebraucht)
omit [DecidableEq α] in
/-- Dieselbe Aussage für beliebige endliche Mengen: `|𝒫(M)| = 2^|M|`.
Hier verwenden wir das Mathlib-Lemma (dessen Beweis per Induktion geht); die Idee
des Skripts zeigt `anzahl_teilmengen` oben.

**Abweichung vom Skript:** Für beliebige endliche Mengen verwenden wir das Mathlib-Lemma `Finset.card_powerset` statt des Bijektionsarguments. -/
theorem card_potenzmenge (M : Finset α) : M.powerset.card = 2 ^ M.card :=
  Finset.card_powerset M

/-! ### Binomialkoeffizienten -/

/-- Definition Binomialkoeffizient: `binom n k` ist die Anzahl der `k`-elementigen Teilmengen
einer `n`-elementigen Menge. Als `n`-elementige Menge nehmen wir `{0, 1, …, n-1}`
(`Finset.range n`); `powersetCard k M` ist die Menge der `k`-elementigen Teilmengen von `M`.

**Abweichung vom Skript:** Statt „einer beliebigen n-elementigen Menge“ verwenden wir die feste Menge {0,…,n-1}; dass es auf die Menge nicht ankommt, zeigt `binom_eq_choose`. -/
def binom (n k : ℕ) : ℕ := ((Finset.range n).powersetCard k).card

/-- Beispiel: `binom 4 2 = 6`. -/
example : binom 4 2 = 6 := by
  decide   -- alle 2-elementigen Teilmengen von {0,1,2,3} abzählen

/-- `binom n 0 = 1`: Die einzige nullelementige Teilmenge ist die leere Menge.

**Abweichung vom Skript:** Benutzt das Mathlib-Lemma `powersetCard_zero` (das ist genau die Begründung des Skripts). -/
theorem binom_null (n : ℕ) : binom n 0 = 1 := by
  unfold binom                    -- Definition einsetzen
  rw [Finset.powersetCard_zero]   -- die 0-elementigen Teilmengen: genau {∅}
  rfl                             -- |{∅}| = 1

/-- `binom n n = 1`: Die einzige `n`-elementige Teilmenge ist die ganze Menge.

**Abweichung vom Skript:** Benutzt das Mathlib-Lemma `powersetCard_self`. -/
theorem binom_voll (n : ℕ) : binom n n = 1 := by
  unfold binom                    -- Definition einsetzen
  have hn : (Finset.range n).card = n := Finset.card_range n   -- |{0,…,n-1}| = n
  nth_rewrite 1 [← hn]            -- schreibe den Index k = n als |{0,…,n-1}| (nur 1. Stelle)
  rw [Finset.powersetCard_self]   -- die |M|-elementigen Teilmengen von M: genau {M}
  rfl                             -- |{M}| = 1

/-- `binom n 1 = n`: Für jedes Element gibt es eine einelementige Teilmenge.

**Abweichung vom Skript:** Benutzt das Mathlib-Lemma `powersetCard_one`. -/
theorem binom_eins (n : ℕ) : binom n 1 = n := by
  unfold binom   -- Definition einsetzen
  -- die 1-elementigen Teilmengen von M sind die {x} für x ∈ M (Mathlib: powersetCard_one),
  -- davon gibt es so viele wie Elemente x, also |{0,…,n-1}| = n
  rw [Finset.powersetCard_one, Finset.card_map, Finset.card_range]

/-- Rekursionsformel für Binomialkoeffizienten:
`binom (n+1) (k+1) = binom n (k+1) + binom n k`.

(Das ist die Formel `(n über k) = (n-1 über k) + (n-1 über k-1)` des Skripts für `1 ≤ k ≤ n`,
mit `n+1` statt `n` und `k+1` statt `k` geschrieben, um Subtraktionen zu vermeiden; siehe
`rekursionsformel` unten für die Form des Skripts.)

Beweis wie im Skript: Sei `M = {0, …, n}` und `m = n` das besondere Element.
Die `(k+1)`-elementigen Teilmengen von `M` teilen sich in zwei disjunkte Sorten:
* die, die `m` nicht enthalten: das sind die `(k+1)`-elementigen Teilmengen von `M \ {m}`;
* die, die `m` enthalten: das sind die Mengen `S ∪ {m}` für `k`-elementige `S ⊆ M \ {m}`.

**Abweichung vom Skript:** Indizes verschoben (n+1, k+1 statt n, k), um Subtraktion in ℕ zu vermeiden; die Aufteilung in „mit m“ und „ohne m“ liefert das Mathlib-Lemma `powersetCard_succ_insert`. -/
theorem binom_rekursion (n k : ℕ) : binom (n + 1) (k + 1) = binom n (k + 1) + binom n k := by
  unfold binom   -- Definition einsetzen
  have hm : n ∉ Finset.range n := Finset.notMem_range_self  -- m = n liegt nicht in {0,…,n-1}
  rw [Finset.range_add_one]   -- {0, …, n} = {0, …, n-1} ∪ {n}  ("insert n …")
  -- Aufteilung der (k+1)-elementigen Teilmengen in "ohne m" ∪ "mit m"
  -- (Mathlib: powersetCard_succ_insert; "insert m S" ist S ∪ {m})
  rw [Finset.powersetCard_succ_insert hm]
  -- Beide Sorten sind disjunkt:
  have hdisj : Disjoint ((Finset.range n).powersetCard (k + 1))
      (((Finset.range n).powersetCard k).image (insert n)) := by
    rw [Finset.disjoint_left]        -- keine Menge T liegt in beiden
    intro T hT1 hT2                  -- Angenommen doch.
    rw [Finset.mem_powersetCard] at hT1   -- T ⊆ {0,…,n-1} (enthält also n nicht) ...
    rw [Finset.mem_image] at hT2          -- ... und T = S ∪ {n} für ein S
    obtain ⟨S, _, hS⟩ := hT2              -- dieses S auspacken
    have hnT : n ∈ T := by           -- Also n ∈ T:
      rw [← hS]                      --   T = S ∪ {n} einsetzen
      exact Finset.mem_insert_self n S   --   n ∈ S ∪ {n}
    exact hm (hT1.1 hnT)             -- Widerspruch: n ∈ T ⊆ {0,…,n-1}
  -- ... also addieren sich die Anzahlen.
  rw [Finset.card_union_of_disjoint hdisj]
  -- Hinzufügen von m ändert die Anzahl nicht: S ↦ S ∪ {m} ist injektiv
  -- (auf Mengen, die m nicht enthalten), denn S erhält man durch Entfernen von m zurück.
  have hinj : Set.InjOn (insert n) ((Finset.range n).powersetCard k : Set (Finset ℕ)) := by
    intro S1 hS1 S2 hS2 hgleich      -- Seien S1, S2 solche Mengen mit S1 ∪ {n} = S2 ∪ {n}.
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hS1 hS2   -- S1, S2 ⊆ {0,…,n-1}
    have h1 : n ∉ S1 := fun hn1 => hm (hS1.1 hn1)   -- also n ∉ S1
    have h2 : n ∉ S2 := fun hn2 => hm (hS2.1 hn2)   -- und n ∉ S2
    -- S1 = (S1 ∪ {n}) \ {n} = (S2 ∪ {n}) \ {n} = S2   ("erase" = Element entfernen)
    calc S1 = (insert n S1).erase n := (Finset.erase_insert h1).symm
      _ = (insert n S2).erase n := by rw [hgleich]
      _ = S2 := Finset.erase_insert h2
  rw [Finset.card_image_of_injOn hinj]   -- |{S ∪ {m}}| = |{S}|, fertig

/-- Unsere Definition stimmt mit Mathlibs `Nat.choose n k` überein. -/
theorem binom_eq_choose (n k : ℕ) : binom n k = Nat.choose n k := by
  unfold binom   -- Definition einsetzen
  -- Anzahl der k-elementigen Teilmengen einer |M|-elementigen Menge ist (|M| über k)
  rw [Finset.card_powersetCard, Finset.card_range]

/-- Rekursionsformel in der Form des Skripts: Für `1 ≤ k ≤ n` gilt
`(n über k) = (n-1 über k) + (n-1 über k-1)`.

**Abweichung vom Skript:** Formuliert für Mathlibs `Nat.choose` und über `binom_eq_choose` auf `binom_rekursion` zurückgeführt. -/
theorem rekursionsformel (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nat.choose n k = Nat.choose (n - 1) k + Nat.choose (n - 1) (k - 1) := by
  -- Schreibe k = k' + 1 und n = n' + 1 (geht wegen 1 ≤ k ≤ n)
  -- ("obtain ⟨k', rfl⟩" ersetzt dabei k überall durch k' + 1)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]   -- (n'+1) - 1 = n' und (k'+1) - 1 = k'
  -- in unsere Definition übersetzen ...
  rw [← binom_eq_choose, ← binom_eq_choose, ← binom_eq_choose]
  exact binom_rekursion n' k'   -- ... und die Rekursion von oben anwenden

/-- Beispiel: `4! = 24`. -/
example : Nat.factorial 4 = 24 := by
  decide   -- ausrechnen

/-- Explizite Formel: Für `0 ≤ k ≤ n` gilt `(n über k) = n! / (k! · (n-k)!)`.
Das Skript gibt dafür keinen Beweis an; wir verwenden das Mathlib-Lemma.

**Abweichung vom Skript:** Kein Skriptbeweis vorhanden; Mathlib-Lemma `Nat.choose_eq_factorial_div_factorial`. Der Bruch ist eine Division in ℕ (sie geht hier immer auf). -/
theorem explizite_formel (n k : ℕ) (hk : k ≤ n) :
    Nat.choose n k = Nat.factorial n / (Nat.factorial k * Nat.factorial (n - k)) :=
  Nat.choose_eq_factorial_div_factorial hk

/-- Beispiel Lotto „6 aus 49“: `(49 über 6) = 13.983.816`. -/
example : Nat.choose 49 6 = 13983816 := by
  rw [explizite_formel 49 6 (by norm_num)]   -- explizite Formel benutzen (6 ≤ 49: "norm_num")
  rfl                                        -- und ausrechnen

end Maechtigkeiten

end Mengen
end DiskreteStrukturen
