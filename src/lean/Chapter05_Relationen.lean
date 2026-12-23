import Mathlib

/-!
# Kapitel 5: Relationen, Funktionen und Abzählbarkeit von Mengen

Diese Datei folgt dem Skriptkapitel `chapter-relationen.tex`.
Grundlagen zur Lean-Syntax (Spickzettel) stehen in `Chapter01_Einleitung.lean`.

## Darstellung von Relationen

Im Skript ist eine Relation zwischen `M` und `N` eine **Teilmenge von `M × N`**.
Genau so machen wir es auch in Lean:

`Relation α β := Set (α × β)`  (Menge von Paaren)

Statt `(x, y) ∈ R` schreiben wir (wie im Skript `x R y` bzw. `x ∼_R y`) auch

`x ~[R] y`   – das ist nur eine **Schreibweise** für `(x, y) ∈ R`.

Mathlib kennt dieselbe Darstellung unter dem Namen `SetRel α β` (ebenfalls `Set (α × β)`).
Daneben gibt es in Mathlib auch die Darstellung `α → β → Prop` (`Rel`, `Reflexive`,
`Symmetric`, `Transitive`, …). Um Verwechslungen zu vermeiden, verwenden wir hier
**deutsche Namen** (`reflexiv`, `symmetrisch`, `transitiv`, …).

Wichtig: In Lean beginnen die natürlichen Zahlen `ℕ` bei `0`, im Skript bei `1`.
Das spielt nur in Abschnitt 5.3 (Abzählbarkeit) eine kleine Rolle und wird dort erklärt.

## In diesem Kapitel neu verwendete Lean-Taktiken (je eine Zeile)

* `intro h`        – "Sei … gegeben" bzw. "Wir nehmen an, dass … (Annahme h)".
* `rintro ⟨a, b⟩`  – wie `intro`, packt dabei aber Paare / ∃ / ∧ gleich aus.
* `obtain ⟨k, hk⟩ := h` – packt eine Aussage `∃ k, …` (oder `A ∧ B`) aus: "Sei k mit …".
* `rcases h with h₁ | h₂` – Fallunterscheidung bei einer Oder-Aussage `A ∨ B`.
* `exact t`        – "Das ist genau `t`" (das Ziel wird direkt durch `t` bewiesen).
* `apply t`        – "Es genügt, die Voraussetzungen von `t` zu zeigen".
* `constructor`    – Ziel `A ∧ B` bzw. `A ↔ B` (oder Struktur) in Teilziele zerlegen.
* `left` / `right` – Bei `A ∨ B`: wir zeigen die linke bzw. rechte Seite.
* `use x`          – Bei `∃ x, …`: wir geben den Zeugen `x` an.
* `ext x`          – Mengengleichheit: "zeige für jedes `x`: `x ∈ A ↔ x ∈ B`".
* `rw [h]`         – "rewrite": Gleiches durch Gleiches ersetzen (mit Gleichung oder ↔).
* `show A`         – schreibt das Ziel in einer (gleichbedeutenden) lesbareren Form hin.
* `change A at h`  – wie `show`, aber für eine Annahme `h`.
* `have h : A := …`– Zwischenbehauptung `A` aufstellen (und beweisen).
* `calc`           – Gleichungskette `a = b = c = …` Schritt für Schritt.
* `by_cases h : A` – Fallunterscheidung: Fall `A` gilt / Fall `A` gilt nicht.
* `by_contra h`    – Widerspruchsbeweis: nimm das Gegenteil an (Annahme `h`).
* `exfalso`        – "Wir zeigen einen Widerspruch" (Ziel wird `False`).
* `induction h with …` – Induktion über den Aufbau (hier: über die Herleitung im Abschluss).
* `choose f hf using h` – aus "zu jedem x gibt es ein y …" eine Funktion `f` machen.
* `unfold f`       – Definition von `f` einsetzen.
* `rfl`            – Ziel der Form `a = a` (beide Seiten sind per Definition gleich).
* `simp`           – vereinfacht automatisch (nur für offensichtliche Kleinigkeiten).
* `decide`         – rechnet eine endliche/konkrete Aussage einfach aus.
* `norm_num`       – rechnet mit konkreten Zahlen.
* `ring`           – reine Termumformung (Ausmultiplizieren, Zusammenfassen).
* `linarith`       – folgert lineare Gleichungen/Ungleichungen aus den Annahmen.
* `linear_combination e` – Ziel-Gleichung ist "Ziel = Summe von Vielfachen der Gleichungen in e"
                     (Rest ist Ausrechnen).
* `omega`          – löst Aufgaben mit `+`, `-`, Konstanten-Multiplikation, `/`, `%` über ℕ und ℤ.

## Abweichungen vom Skript

* Relationen sind Mengen von Paaren über Typen `α`, `β` (`Set (α × β)`, wie Mathlibs `SetRel`), Schreibweise `x ~[R] y` – `Relation`
* Komposition wird `R ∘ᵣ S` geschrieben (`∘` ist für Funktionen reserviert) – `komp`
* Äquivalenzrelation als Struktur mit Feldern `refl`, `symm`, `trans` – `Aequivalenzrelation`
* Brüche als Paare (Zähler, Nenner ≠ 0) – `Bruch`
* Brüche, Transitivität: Multiplizieren mit `d` und Kürzen statt Teilen durch `d` – `bruchGleich_aequivalenz`
* Kongruenz für beliebiges `n : ℤ`; die Voraussetzung `n > 1` ist nicht nötig (Verallgemeinerung) – `kongruent`, `kongruent_aequivalenz`
* „a ≡ₙ b ⟺ a mod n = b mod n“ mit Mathlib-Lemmas zur Division mit Rest bewiesen – `kongruent_iff_mod`
* Satz über Äquivalenzklassen: in „⇐“ fällt der Umweg über die Symmetrie weg – `rel_iff_klasse_eq`
* „genau eine Klasse“ als `∃!` formuliert – `genau_eine_klasse`
* Partition von ganz `α`, Vereinigung als `⋃₀ P = Set.univ` – `istPartition`
* Transitiver Abschluss durch Herleitungsregeln definiert; „kleinste transitive Erweiterung“ ist ein Satz – `TransAbschluss`, `transHuelle_kleinste`
* Totale Ordnung als vierfaches ∧ ausgeschrieben – `Ordnung`
* Funktionen sind Lean-Funktionen; die Relation dazu ist ihr Graph – `graph`, `graph_istFunktion`, `existiert_funktion`
* „Umkehrrelation einer Bijektion ist eine Funktion“ als Satz statt als Teil einer Definition – `umkehr_graph_istFunktion`
* Umkehrfunktion per `Classical.choose` definiert – `umkehrfunktion`, `graph_umkehrfunktion`
* gleichmächtig für Typen; die Äquivalenzrelation als drei einzelne Sätze – `gleichmaechtig`, `gleichmaechtig_refl`, `gleichmaechtig_symm`, `gleichmaechtig_trans`
* ℕ beginnt in Lean bei 0: Die Bijektion ℤ → ℕ ist die Skript-Funktion minus 1 – `zNachN`, `int_gleichmaechtig_nat`
* „endlich“ ist Mathlibs `Finite` – `abzaehlbar`
* ℚ abzählbar über Mathlibs `Denumerable ℚ` statt Cantorschem Abzählschema – `rat_gleichmaechtig_nat`
* Cantor: nur Surjektivität benutzt (stärkere Aussage), kein eigener endlicher Fall – `cantor`
* „größere Mächtigkeit“ nur als „nicht gleichmächtig“ – `nicht_gleichmaechtig_potenzmenge`
* Überabzählbarkeit der Potenzmenge verallgemeinert auf alle `M`, die gleichmächtig zu ℕ sind – `potenzmenge_ueberabzaehlbar`
* Diagonalargument mit 0-1-Folgen `ℕ → Bool` statt Dezimalbrüchen – `diagonalargument`
* ℝ und `[0,1)` überabzählbar per Mathlib (`Cardinal.not_countable_real`, `Cardinal.Real.Ico_countable_iff`) – `reell_ueberabzaehlbar`, `intervall_ueberabzaehlbar`

## Nicht formalisiert

* n-stellige Relationen (5.1.1): bloße Definition, keine Sätze.
* Anwendung Datenbanksysteme (5.1.2): informeller Text ohne mathematische Aussagen.
* Algorithmus zur Berechnung des transitiven Abschlusses: informelle Beschreibung, kein Satz.
* Cantorsches Abzählschema für ℚ, Diagonalbeweis mit Dezimalbrüchen für `[0,1)`: Bildargument
  bzw. Dezimaldarstellung zu aufwendig. Die Aussagen sind trotzdem bewiesen (per Mathlib, siehe oben).
* Alltagsbeispiele (befreundet, verwandt, Schule, Mäntel/Haken, Vorfahre, …), Übungsaufgaben,
  Beispiel `≤_Obst` und Wort-Quasiordnung: informell, nicht formalisiert.

## Zusätze (nicht im Skript)

* Rechenregeln: `komp_assoc`, `umkehr_umkehr`, `umkehr_komp` (`(R ∘ S)⁻¹ = S⁻¹ ∘ R⁻¹`)
* `mem_umkehr`, `mem_komp`, `mem_klasse` (Definitionen auspacken)
* Brücken zu Mathlib: `injektiv_iff`, `surjektiv_iff`, `bijektiv_of_equiv`
* Relation ↔ Funktion: `graph_istFunktion`, `existiert_funktion`, `injektiv_iff_linkseindeutig`,
  `surjektiv_iff_rechtstotal`, `graph_umkehrfunktion`, `graph_comp`
* Hintereinanderausführung: `injektiv_comp`, `surjektiv_comp`, `bijektiv_comp`, `umkehrfunktion_bijektiv`
* `int_abzaehlbar`, Beispiel Hilberts Hotel (`i ↦ i + 1`)
-/

namespace DiskreteStrukturen
namespace Relationen

/-! ## 5.1 Relationen -/

/-- **Definition (Relation).** Eine *Relation* zwischen zwei Mengen `M` und `N` ist eine
Teilmenge des kartesischen Produkts `M × N`.
(In Lean: eine Menge von Paaren; dasselbe wie Mathlibs `SetRel α β`.)

**Abweichung vom Skript:** Das Skript spricht von Teilmengen von Mengen `M × N`; in Lean sind `M`, `N` Typen `α`, `β` und die Relation ist eine Menge von Paaren `Set (α × β)` (wie Mathlibs `SetRel`), nicht Mathlibs `α → β → Prop`. -/
abbrev Relation (α β : Type) := Set (α × β)

/-- Schreibweise: `x ~[R] y` bedeutet `(x, y) ∈ R` ("x steht in Relation R mit y"). -/
scoped notation:50 x:50 " ~[" R "] " y:50 => (x, y) ∈ R

variable {α β γ δ : Type}

/-! ### Beispiel: Personen, Tiere und Futter -/

/-- Die Personen aus dem Skript. (`inductive` zählt alle Elemente einer endlichen Menge auf.) -/
inductive Person | Anna | Bernd | Claus
  deriving DecidableEq

/-- Die Tiere aus dem Skript. -/
inductive Tier | Hund | Katze | Maus
  deriving DecidableEq

/-- Die Nahrungsmittel aus dem Skript. -/
inductive Futter | Fleisch | Getreide | Milch
  deriving DecidableEq

open Person Tier Futter

/-- Die Relation "mag" `R ⊆ P × T` aus dem Skript. -/
def mag : Relation Person Tier :=
  {(Anna, Katze), (Bernd, Hund), (Bernd, Katze), (Claus, Maus)}

/-- Die Relation "ernährt sich am liebsten von" `S ⊆ T × E` aus dem Skript. -/
def frisst : Relation Tier Futter :=
  {(Hund, Fleisch), (Katze, Milch), (Maus, Getreide)}

/-- Anna mag Katzen. -/
example : Anna ~[mag] Katze := by
  simp [mag]  -- Nachschauen in der (endlichen) Liste von Paaren; "simp" erledigt das

/-- Anna mag keine Hunde. -/
example : ¬ Anna ~[mag] Hund := by
  simp [mag]  -- (Anna, Hund) kommt in der Liste nicht vor

/-- Beispiel aus dem Skript: `R = {(x,y) ∈ ℤ × ℤ | x - y ist ungerade}`. -/
def ungeradeDifferenz : Relation ℤ ℤ := {p | Odd (p.1 - p.2)}
-- Hinweis: Für ein Paar `p` ist `p.1` die erste und `p.2` die zweite Komponente.

/-- `3 ~ 2`, denn `3 - 2 = 1 = 2·0 + 1` ist ungerade. -/
example : (3 : ℤ) ~[ungeradeDifferenz] 2 := by
  show Odd ((3 : ℤ) - 2)  -- Nach Definition: zu zeigen ist "3 - 2 ist ungerade"
  exact ⟨0, by norm_num⟩  -- Zeuge 0: 3 - 2 = 2·0 + 1. (⟨a, b⟩ = Zeuge a und Beweis b)

/-- `-10 ~ 5`, denn `-10 - 5 = -15 = 2·(-8) + 1`. -/
example : (-10 : ℤ) ~[ungeradeDifferenz] 5 := by
  show Odd ((-10 : ℤ) - 5)  -- zu zeigen: -10 - 5 ist ungerade
  exact ⟨-8, by norm_num⟩   -- Zeuge -8: -15 = 2·(-8) + 1

/-- `20 ≁ 10`, denn `20 - 10 = 10` ist gerade. -/
example : ¬ (20 : ℤ) ~[ungeradeDifferenz] 10 := by
  show ¬ Odd ((20 : ℤ) - 10)  -- zu zeigen: 20 - 10 ist nicht ungerade
  decide                       -- einfaches Nachrechnen ("decide" rechnet es aus)

/-! ### Umkehrrelation -/

/-- **Definition (Umkehrrelation).** Für `R ⊆ M × N` ist
`R⁻¹ = {(y,x) ∈ N × M | (x,y) ∈ R}` die *Umkehrrelation* von `R`. -/
def umkehr (R : Relation α β) : Relation β α := {p | (p.2, p.1) ∈ R}

/-- Nach Definition: `y R⁻¹ x` gilt genau dann, wenn `x R y` gilt. -/
theorem mem_umkehr (R : Relation α β) (x : α) (y : β) :
    y ~[umkehr R] x ↔ x ~[R] y :=
  Iff.rfl  -- gilt direkt nach Definition ("Iff.rfl": beide Seiten sind per Definition gleich)

/-- Beispiel aus dem Skript: Umkehrrelation von "ernährt sich am liebsten von". -/
example : umkehr frisst = {(Fleisch, Hund), (Milch, Katze), (Getreide, Maus)} := by
  ext ⟨e, t⟩  -- Mengengleichheit: für jedes Paar (e, t) zeigen wir "∈ links ↔ ∈ rechts"
  -- Fallunterscheidung über alle 3·3 Möglichkeiten für (e, t); jeweils Nachschauen per simp
  cases e <;> cases t <;> simp [umkehr, frisst]  -- Fallunterscheidung über alle 3·3 Paare ("cases" = alle Fälle eines Aufzählungstyps; "<;>" = Taktik auf alle entstehenden Fälle anwenden), jeweils Nachschauen per simp

/-! ### Komposition von Relationen -/

/-- **Definition (Komposition).** Für `R ⊆ M × N` und `S ⊆ N × O` ist
`R ∘ S := {(x,z) ∈ M × O | ∃ y ∈ N : x R y ∧ y S z}`.
(Wir schreiben `R ∘ᵣ S`, da `∘` in Lean schon die Hintereinanderausführung von Funktionen ist.
Achtung: wie im Skript wird **zuerst `R`, dann `S`** angewendet.)

**Abweichung vom Skript:** Wir schreiben `R ∘ᵣ S` statt `R ∘ S`, weil `∘` in Lean für Funktionen reserviert ist. Die Reihenfolge (erst `R`, dann `S`) ist wie im Skript. -/
def komp (R : Relation α β) (S : Relation β γ) : Relation α γ :=
  {p | ∃ y, p.1 ~[R] y ∧ y ~[S] p.2}

@[inherit_doc] scoped infixl:70 " ∘ᵣ " => komp

/-- Nach Definition: `x (R ∘ S) z` gilt genau dann, wenn es `y` gibt mit `x R y` und `y S z`. -/
theorem mem_komp (R : Relation α β) (S : Relation β γ) (x : α) (z : γ) :
    x ~[R ∘ᵣ S] z ↔ ∃ y, x ~[R] y ∧ y ~[S] z :=
  Iff.rfl  -- direkt nach Definition

/-- Beispiel aus dem Skript: `(Anna, Milch) ∈ R ∘ S` über das Zwischenelement Katze. -/
example : Anna ~[mag ∘ᵣ frisst] Milch := by
  rw [mem_komp]  -- Definition der Komposition einsetzen: zu zeigen ∃ y, Anna R y ∧ y S Milch
  use Katze      -- Zwischenelement y = Katze ("use" gibt den Zeugen für ∃ an)
  simp [mag, frisst]  -- (Anna, Katze) ∈ R und (Katze, Milch) ∈ S: Nachschauen

/-- Beispiel: `(Anna, Fleisch) ∉ R ∘ S`. -/
example : ¬ Anna ~[mag ∘ᵣ frisst] Fleisch := by
  rintro ⟨y, hR, hS⟩  -- Annahme: es gibt y mit Anna R y (hR) und y S Fleisch (hS)
  -- Fallunterscheidung über alle Tiere y; in jedem Fall ist hR oder hS falsch
  cases y <;> simp [mag, frisst] at hR hS  -- für jedes Tier y: Nachschauen zeigt, dass hR oder hS falsch ist

/-! #### Ergänzung (nicht im Skript): Rechenregeln für Komposition und Umkehrrelation -/

/-- Ergänzung: Die Komposition von Relationen ist assoziativ: `(R ∘ S) ∘ T = R ∘ (S ∘ T)`. -/
theorem komp_assoc (R : Relation α β) (S : Relation β γ) (T : Relation γ δ) :
    (R ∘ᵣ S) ∘ᵣ T = R ∘ᵣ (S ∘ᵣ T) := by
  ext ⟨w, z⟩  -- Sei (w, z) ein beliebiges Paar; zeige: (w,z) ∈ links ↔ (w,z) ∈ rechts
  constructor  -- "↔": wir zeigen beide Richtungen ("constructor" zerlegt das Ziel)
  · -- "⊆": Sei (w, z) ∈ (R ∘ S) ∘ T.  ("·" beginnt den Beweis eines Teilziels)
    rintro ⟨y₂, ⟨y₁, hR, hS⟩, hT⟩  -- es gibt y₂ mit w (R∘S) y₂, y₂ T z; und y₁ mit w R y₁, y₁ S y₂
    exact ⟨y₁, hR, ⟨y₂, hS, hT⟩⟩    -- w R y₁ und y₁ (S∘T) z (über y₂)
  · -- "⊇": Sei (w, z) ∈ R ∘ (S ∘ T).
    rintro ⟨y₁, hR, ⟨y₂, hS, hT⟩⟩  -- es gibt y₁ mit w R y₁ und y₁ (S∘T) z, also y₂ mit …
    exact ⟨y₂, ⟨y₁, hR, hS⟩, hT⟩    -- w (R∘S) y₂ (über y₁) und y₂ T z

/-- Ergänzung: `(R⁻¹)⁻¹ = R`. -/
theorem umkehr_umkehr (R : Relation α β) : umkehr (umkehr R) = R := by
  ext ⟨x, y⟩  -- Sei (x, y) beliebig
  rfl          -- (x,y) ∈ (R⁻¹)⁻¹ ⟺ (y,x) ∈ R⁻¹ ⟺ (x,y) ∈ R: alles direkt nach Definition

/-- Ergänzung: `(R ∘ S)⁻¹ = S⁻¹ ∘ R⁻¹` (die Reihenfolge dreht sich um). -/
theorem umkehr_komp (R : Relation α β) (S : Relation β γ) :
    umkehr (R ∘ᵣ S) = umkehr S ∘ᵣ umkehr R := by
  ext ⟨z, x⟩  -- Sei (z, x) ein beliebiges Paar
  constructor  -- beide Richtungen
  · -- "⊆": (z,x) ∈ (R ∘ S)⁻¹, d.h. (x,z) ∈ R ∘ S
    rintro ⟨y, hR, hS⟩  -- es gibt y mit x R y und y S z
    exact ⟨y, hS, hR⟩    -- z S⁻¹ y und y R⁻¹ x
  · -- "⊇"
    rintro ⟨y, hS, hR⟩  -- es gibt y mit z S⁻¹ y (d.h. y S z) und y R⁻¹ x (d.h. x R y)
    exact ⟨y, hR, hS⟩    -- also x R y und y S z, d.h. (x,z) ∈ R ∘ S

/-! ### 5.1.1 Mehrstellige Relationen

Skript: Definition der `n`-stelligen Relation (`R ⊆ M₁ × ⋯ × Mₙ`) – nicht weiter formalisiert,
weil das Skript dazu keine Sätze enthält. In Lean wäre z. B. eine 4-stellige Relation eine
Menge `Set (A × B × C × D)` von 4-Tupeln. -/

/-! ### 5.1.2 Anwendung: Datenbanksysteme

Skript: informeller Abschnitt über relationale Datenbanken und SQL – nicht formalisiert,
weil er keine mathematischen Aussagen enthält. -/

/-! ### 5.1.3 Äquivalenzrelationen und weitere Eigenschaften von Relationen -/

/-- **Definition.** `R` (auf `M`) ist *reflexiv*, falls für alle `x ∈ M` gilt: `x ∼ x`. -/
def reflexiv (R : Relation α α) : Prop := ∀ x, x ~[R] x

/-- **Definition.** `R` ist *symmetrisch*, falls für alle `x, y` gilt: aus `x ∼ y` folgt `y ∼ x`. -/
def symmetrisch (R : Relation α α) : Prop := ∀ x y, x ~[R] y → y ~[R] x

/-- **Definition.** `R` ist *transitiv*, falls für alle `x, y, z` gilt:
aus `x ∼ y` und `y ∼ z` folgt `x ∼ z`. -/
def transitiv (R : Relation α α) : Prop := ∀ x y z, x ~[R] y → y ~[R] z → x ~[R] z

/-- **Definition (Äquivalenzrelation).** Eine Relation, die reflexiv, symmetrisch und transitiv
ist, heißt *Äquivalenzrelation*.
(Ist `hR : Aequivalenzrelation R`, so sind `hR.refl`, `hR.symm`, `hR.trans` die drei Eigenschaften.)

**Abweichung vom Skript:** Die drei Eigenschaften werden als Struktur mit den Feldern `refl`, `symm`, `trans` gebündelt (statt „reflexiv ∧ symmetrisch ∧ transitiv“); inhaltlich gleich. -/
structure Aequivalenzrelation (R : Relation α α) : Prop where
  refl : reflexiv R
  symm : symmetrisch R
  trans : transitiv R

/-- Die Gleichheits-Relation `{(x,y) ∈ ℝ² | x = y}`. -/
def gleich : Relation ℝ ℝ := {p | p.1 = p.2}

/-- Beispiel aus dem Skript: Die Gleichheit auf `ℝ` ist eine Äquivalenzrelation. -/
example : Aequivalenzrelation gleich := by
  constructor  -- wir zeigen die drei Eigenschaften einzeln
  · -- Reflexivität
    intro x           -- Sei x ∈ ℝ. ("intro" = "Sei … gegeben")
    show x = x        -- nach Definition von "gleich" ist x = x zu zeigen
    rfl               -- x = x gilt trivialerweise ("rfl" = Reflexivität der Gleichheit)
  · -- Symmetrie
    intro x y hxy     -- Seien x, y mit x = y (Annahme hxy)
    show y = x        -- zu zeigen: y = x
    exact hxy.symm    -- aus x = y folgt y = x ("exact" = "genau das"; ".symm" dreht = um)
  · -- Transitivität
    intro x y z hxy hyz  -- Seien x, y, z mit x = y (hxy) und y = z (hyz)
    show x = z           -- zu zeigen: x = z
    exact hxy.trans hyz  -- Gleichungen verketten: x = y = z (".trans")

/-- Die Kleiner-Relation `{(x,y) ∈ ℝ² | x < y}`. -/
def kleiner : Relation ℝ ℝ := {p | p.1 < p.2}

/-- Beispiel aus dem Skript: `<` ist nicht reflexiv, nicht symmetrisch, aber transitiv. -/
example : ¬ reflexiv kleiner ∧ ¬ symmetrisch kleiner ∧ transitiv kleiner := by
  constructor  -- erster Teil: nicht reflexiv
  · intro hrefl                       -- Annahme (für Widerspruch): kleiner ist reflexiv
    have h11 : (1 : ℝ) < 1 := hrefl 1  -- dann wäre 1 < 1
    linarith                          -- Widerspruch: 1 < 1 ist falsch
  constructor  -- zweiter Teil: nicht symmetrisch
  · intro hsymm                              -- Annahme: kleiner ist symmetrisch
    have h21 : (2 : ℝ) < 1 := hsymm 1 2 (by norm_num : (1 : ℝ) < 2)  -- aus 1 < 2 folgte 2 < 1
    linarith                                 -- Widerspruch: 2 < 1 ist falsch
  · -- dritter Teil: transitiv
    intro x y z hxy hyz  -- Seien x < y (hxy) und y < z (hyz)
    show x < z           -- zu zeigen: x < z
    exact lt_trans hxy hyz  -- Transitivität von < (Mathlib-Satz "lt_trans")

/-- **Satz.** Eine Relation `R` ist genau dann symmetrisch, wenn `R⁻¹ = R` gilt. -/
theorem symmetrisch_iff_umkehr_eq (R : Relation α α) :
    symmetrisch R ↔ umkehr R = R := by
  constructor  -- Wir zeigen beide Richtungen.
  · -- "⇒": Sei R symmetrisch.
    intro hsymm  -- Annahme hsymm: R ist symmetrisch
    ext ⟨a, b⟩  -- Mengengleichheit: Sei (a, b) beliebig; zeige (a,b) ∈ R⁻¹ ↔ (a,b) ∈ R
    constructor  -- zwei Inklusionen
    · -- R⁻¹ ⊆ R: Sei (a, b) ∈ R⁻¹.
      intro hab  -- hab : (a, b) ∈ R⁻¹
      rw [mem_umkehr] at hab  -- Dann gilt (b, a) ∈ R. ("rw … at hab" formt hab um)
      exact hsymm b a hab     -- Wegen Symmetrie auch (a, b) ∈ R.
    · -- R ⊆ R⁻¹: Sei (a, b) ∈ R.
      intro hab  -- hab : (a, b) ∈ R
      rw [mem_umkehr]         -- zu zeigen: (a, b) ∈ R⁻¹, d.h. (b, a) ∈ R
      exact hsymm a b hab     -- Aufgrund der Symmetrie gilt (b, a) ∈ R.
  · -- "⇐": Sei R⁻¹ = R (Annahme hgleich) und (a, b) ∈ R.
    intro hgleich a b hab  -- Annahmen: R⁻¹ = R (hgleich), Paar (a, b) mit (a, b) ∈ R (hab)
    have hab' : a ~[umkehr R] b := by  -- Dann gilt (a, b) ∈ R⁻¹ (denn R⁻¹ = R).
      rw [hgleich]                     -- ersetze R⁻¹ durch R
      exact hab                        -- (a, b) ∈ R gilt nach Annahme
    rw [mem_umkehr] at hab'  -- (a, b) ∈ R⁻¹ heißt (b, a) ∈ R
    exact hab'               -- Damit ist R symmetrisch.

/-! #### Gleichheit von Brüchen -/

/-- Ein Bruch `a/b` mit `a ∈ ℤ`, `b ∈ ℤ \ {0}` (als Paar aus Zähler und Nenner).

**Abweichung vom Skript:** Ein Bruch wird als Paar (Zähler, Nenner) mit Beweis `Nenner ≠ 0` modelliert, nicht als rationale Zahl; sonst wäre die Gleichheit von Brüchen trivial. -/
structure Bruch where
  zaehler : ℤ
  nenner : ℤ
  nenner_ne_null : nenner ≠ 0

/-- Gleichheit von Brüchen: `a/b ∼ c/d :⟺ a·d = b·c`. -/
def bruchGleich : Relation Bruch Bruch :=
  {p | p.1.zaehler * p.2.nenner = p.1.nenner * p.2.zaehler}

/-- **Satz.** Die Gleichheit von Brüchen `∼` ist eine Äquivalenzrelation.

**Abweichung vom Skript:** Bei der Transitivität teilt das Skript durch `d` (`a = b·c/d`). Wir rechnen in ℤ ohne Division: wir zeigen `d·(a·f) = d·(b·e)` und kürzen `d` (Mathlib-Lemma `mul_left_cancel₀`, erlaubt wegen `d ≠ 0`). -/
theorem bruchGleich_aequivalenz : Aequivalenzrelation bruchGleich := by
  constructor  -- Wir prüfen alle drei Eigenschaften:
  · -- Reflexivität: Für jeden Bruch a/b gilt a/b ∼ a/b, da a·b = b·a.
    rintro ⟨a, b, _⟩         -- Sei a/b ein Bruch ("_": den Beweis b ≠ 0 brauchen wir nicht)
    show a * b = b * a       -- nach Definition zu zeigen: a·b = b·a
    exact mul_comm a b       -- Kommutativgesetz der Multiplikation
  · -- Symmetrie: Seien a/b ∼ c/d, also a·d = b·c.
    rintro ⟨a, b, _⟩ ⟨c, d, _⟩ h  -- Brüche a/b, c/d und Annahme h : a/b ∼ c/d
    change a * d = b * c at h  -- h ausgeschrieben: a·d = b·c
    show c * b = d * a         -- zu zeigen: c/d ∼ a/b, d.h. c·b = d·a
    calc c * b = b * c := mul_comm c b  -- Kommutativität
      _ = a * d := h.symm               -- Annahme h (rückwärts gelesen)
      _ = d * a := mul_comm a d         -- Kommutativität
  · -- Transitivität: Seien a/b ∼ c/d und c/d ∼ e/f.
    rintro ⟨a, b, _⟩ ⟨c, d, hd⟩ ⟨e, f, _⟩ h₁ h₂  -- Brüche a/b, c/d, e/f; Annahmen h₁ : a/b ∼ c/d, h₂ : c/d ∼ e/f (hd : d ≠ 0 brauchen wir zum Kürzen)
    change a * d = b * c at h₁  -- erste Gleichung: a·d = b·c
    change c * f = d * e at h₂  -- zweite Gleichung: c·f = d·e
    show a * f = b * e          -- zu zeigen: a/b ∼ e/f, d.h. a·f = b·e
    -- Das Skript teilt durch d. In ℤ ist Teilen unpraktisch; stattdessen zeigen wir
    -- d·(a·f) = d·(b·e) und kürzen danach d (erlaubt, weil d ≠ 0).
    have hdaf : d * (a * f) = d * (b * e) := by  -- Zwischenbehauptung ("have"): d·(a·f) = d·(b·e)
      calc d * (a * f) = (a * d) * f := by ring  -- umsortieren
        _ = (b * c) * f := by rw [h₁]            -- erste Gleichung einsetzen
        _ = b * (c * f) := by ring               -- umklammern
        _ = b * (d * e) := by rw [h₂]            -- zweite Gleichung einsetzen
        _ = d * (b * e) := by ring               -- umsortieren
    exact mul_left_cancel₀ hd hdaf  -- d kürzen (Mathlib-Satz: d ≠ 0 und d·u = d·v ⇒ u = v)

/-! #### Kongruenz modulo n -/

/-- **Definition (Kongruenz modulo `n`).**
`x ≡ₙ y :⟺ ∃ k ∈ ℤ : y - x = k · n`.
(Das Skript fordert `n > 1`; für die folgenden Sätze ist das nicht nötig.)

**Abweichung vom Skript:** Das Skript verlangt eine natürliche Zahl `n > 1`. Hier ist `n : ℤ` beliebig, weil die Sätze (Äquivalenzrelation, Zusammenhang mit `mod`) die Voraussetzung nicht brauchen; das ist eine Verallgemeinerung. -/
def kongruent (n : ℤ) : Relation ℤ ℤ := {p | ∃ k : ℤ, p.2 - p.1 = k * n}

/-- `6 ≡₃ 9`, denn `9 - 6 = 3 = 1 · 3`. -/
example : (6 : ℤ) ~[kongruent 3] 9 := ⟨1, by norm_num⟩  -- Zeuge k = 1

/-- `5 ≡₃ 11`, denn `11 - 5 = 6 = 2 · 3`. -/
example : (5 : ℤ) ~[kongruent 3] 11 := ⟨2, by norm_num⟩  -- Zeuge k = 2

/-- `42 ≡₃ 30`, denn `30 - 42 = -12 = (-4) · 3`. -/
example : (42 : ℤ) ~[kongruent 3] 30 := ⟨-4, by norm_num⟩  -- Zeuge k = -4

/-- **Satz.** Die Relation `≡ₙ` ist eine Äquivalenzrelation. -/
theorem kongruent_aequivalenz (n : ℤ) : Aequivalenzrelation (kongruent n) := by
  constructor  -- Wir prüfen alle drei Eigenschaften einer Äquivalenzrelation:
  · -- Reflexivität: x ≡ₙ x, denn x - x = 0 = 0 · n.
    intro x  -- Sei x ∈ ℤ
    use 0                      -- Zeuge k = 0
    show x - x = 0 * n         -- zu zeigen (ausgeschrieben)
    ring                       -- beide Seiten sind 0 (Ausrechnen)
  · -- Symmetrie: Sei x ≡ₙ y, also y - x = k · n.
    intro x y hxy  -- Seien x, y ∈ ℤ mit x ≡ₙ y (Annahme hxy)
    obtain ⟨k, hk⟩ := hxy      -- es gibt k mit y - x = k · n ("obtain" packt das ∃ aus)
    use -k                     -- -k bezeugt y ≡ₙ x
    show x - y = -k * n        -- zu zeigen: x - y = -k · n
    linarith                   -- folgt aus hk durch Multiplikation mit -1
  · -- Transitivität: Sei x ≡ₙ y und y ≡ₙ z.
    intro x y z hxy hyz  -- Seien x, y, z mit x ≡ₙ y (hxy) und y ≡ₙ z (hyz)
    obtain ⟨k₁, hk₁⟩ := hxy    -- y - x = k₁ · n
    obtain ⟨k₂, hk₂⟩ := hyz    -- z - y = k₂ · n
    change y - x = k₁ * n at hk₁  -- (ausgeschrieben)
    change z - y = k₂ * n at hk₂
    have hy : y = k₁ * n + x := by linarith  -- erste Gleichung umgeformt: y = k₁·n + x
    rw [hy] at hk₂             -- in die zweite einsetzen: z - (k₁·n + x) = k₂·n
    use k₁ + k₂                -- k₁ + k₂ bezeugt x ≡ₙ z
    show z - x = (k₁ + k₂) * n -- zu zeigen
    linear_combination hk₂     -- folgt aus hk₂ durch Umformen (Ausrechnen)

/-- **Definition.** `a mod n` (kleinster nicht-negativer Rest) ist in Lean `a % n`.
Beispiele aus dem Skript: -/
example : (6 : ℤ) % 3 = 0 ∧ (11 : ℤ) % 3 = 2 ∧ (-11 : ℤ) % 3 = 1 := by
  decide  -- Nachrechnen

/-- Skript ("offensichtlich"): `a ≡ₙ b` gilt genau dann, wenn `a mod n = b mod n`.

**Abweichung vom Skript:** Das Skript sagt nur „offensichtlich“. Der Beweis verwendet die Mathlib-Lemmas `Int.add_mul_emod_self_right` und `Int.mul_ediv_add_emod` (Division mit Rest). -/
theorem kongruent_iff_mod (n a b : ℤ) : a ~[kongruent n] b ↔ a % n = b % n := by
  constructor  -- beide Richtungen
  · -- "⇒": Sei b - a = k · n.
    rintro ⟨k, hk⟩  -- es gibt k mit b - a = k · n
    have hb : b = a + k * n := by linarith  -- also b = a + k · n
    rw [hb]                                  -- ersetze b
    exact (Int.add_mul_emod_self_right a k n).symm  -- (a + k·n) mod n = a mod n
  · -- "⇐": Sei a mod n = b mod n.
    intro h  -- Annahme h : a mod n = b mod n
    -- Division mit Rest: a = n·(a/n) + a mod n und b = n·(b/n) + b mod n
    have ha := Int.mul_ediv_add_emod a n  -- ha : n · (a/n) + a mod n = a  (Mathlib-Satz)
    have hb := Int.mul_ediv_add_emod b n  -- hb : n · (b/n) + b mod n = b
    use b / n - a / n          -- dann ist b - a = (b/n - a/n) · n
    show b - a = (b / n - a / n) * n  -- zu zeigen (ausgeschrieben)
    linear_combination ha - hb - h  -- Gleichungen ha, hb, h kombinieren (Ausrechnen)

/-- Zusammenhang mit Mathlib: dort heißt `a ≡ₙ b` `a ≡ b [ZMOD n]` und ist über `%` definiert. -/
example (n a b : ℤ) : a ~[kongruent n] b ↔ a ≡ b [ZMOD n] :=
  kongruent_iff_mod n a b  -- `a ≡ b [ZMOD n]` bedeutet per Definition `a % n = b % n`

/-! #### Äquivalenzklassen -/

/-- **Definition (Äquivalenzklasse).** `[x]_∼ := {y ∈ M | y ∼ x}`. -/
def klasse (R : Relation α α) (x : α) : Set α := {y | y ~[R] x}

/-- Nach Definition: `y ∈ [x]` genau dann, wenn `y ∼ x`. -/
theorem mem_klasse (R : Relation α α) (x y : α) : y ∈ klasse R x ↔ y ~[R] x :=
  Iff.rfl

/-- Beispiel aus dem Skript: `[0]_{≡₃}` sind genau die durch 3 teilbaren Zahlen. -/
example : klasse (kongruent 3) 0 = {y | (3 : ℤ) ∣ y} := by
  ext y  -- Sei y ∈ ℤ beliebig
  constructor  -- beide Richtungen ("⊆" und "⊇")
  · rintro ⟨k, hk⟩                 -- y ≡₃ 0, d.h. 0 - y = k · 3
    exact ⟨-k, by linear_combination -hk⟩  -- also y = 3 · (-k)
  · rintro ⟨c, hc⟩                 -- 3 ∣ y, d.h. y = 3 · c
    exact ⟨-c, by linear_combination -hc⟩  -- also 0 - y = (-c) · 3

/-- **Satz** (`satz-ueber-equiv-classes`). Äquivalente Elemente haben dieselbe Äquivalenzklasse:
Ist `∼` eine Äquivalenzrelation, so gilt `x ∼ y` genau dann, wenn `[x] = [y]`.

**Abweichung vom Skript:** In der Richtung „⇐“ geht das Skript von `x ∈ [y]` über `y ∼ x` und Symmetrie zu `x ∼ y`. Nach der Definition `[y] = {z | z ∼ y}` bedeutet `x ∈ [y]` aber direkt `x ∼ y`, deshalb fällt der Umweg weg. -/
theorem rel_iff_klasse_eq {R : Relation α α} (hR : Aequivalenzrelation R) (x y : α) :
    x ~[R] y ↔ klasse R x = klasse R y := by
  constructor  -- Wir zeigen beide Richtungen:
  · -- "⇒": Sei x ∼ y. Wir müssen zeigen [x] = [y].
    intro hxy  -- Annahme hxy : x ∼ y
    ext z  -- Sei z beliebig.
    constructor  -- zwei Inklusionen
    · -- [x] ⊆ [y]: Sei z ∈ [x], dann gilt z ∼ x.
      intro hz  -- hz : z ∈ [x]
      rw [mem_klasse] at hz ⊢  -- "⊢" = auch im Ziel: zu zeigen z ∼ y
      exact hR.trans z x y hz hxy  -- Transitivität mit z ∼ x und x ∼ y
    · -- [y] ⊆ [x]: Sei z ∈ [y]. Dann gilt z ∼ y.
      intro hz  -- hz : z ∈ [y]
      rw [mem_klasse] at hz ⊢        -- zu zeigen z ∼ x
      have hyz : y ~[R] z := hR.symm z y hz       -- mit Symmetrie y ∼ z
      have hxz : x ~[R] z := hR.trans x y z hxy hyz  -- aus x ∼ y und Transitivität x ∼ z
      exact hR.symm x z hxz          -- mit Symmetrie z ∼ x, also z ∈ [x]
  · -- "⇐": Sei [x] = [y].
    intro hgleich  -- Annahme hgleich : [x] = [y]
    have hx : x ∈ klasse R x := hR.refl x  -- Da ∼ reflexiv ist, gilt x ∈ [x]
    rw [hgleich] at hx  -- … = [y], also x ∈ [y]
    -- x ∈ [y] bedeutet nach Definition x ∼ y. (Das Skript macht hier noch einen
    -- Umweg über y ∼ x und Symmetrie; nach unserer Definition von [y] ist das nicht nötig.)
    exact hx  -- hx : x ∈ [y], das ist nach Definition x ∼ y

/-- **Satz.** Äquivalenzklassen sind gleich oder disjunkt. -/
theorem klassen_gleich_oder_disjunkt {R : Relation α α} (hR : Aequivalenzrelation R) (x y : α) :
    klasse R x = klasse R y ∨ klasse R x ∩ klasse R y = ∅ := by
  by_cases h : ∃ z, z ∈ klasse R x ∩ klasse R y  -- Fallunterscheidung: gibt es ein gemeinsames z?
  · -- Fall 1: Es gibt z ∈ [x] ∩ [y].
    left  -- dann zeigen wir die linke Seite: [x] = [y]
    obtain ⟨z, hzx, hzy⟩ := h  -- z ∼ x (hzx) und z ∼ y (hzy)
    have hxz : x ~[R] z := hR.symm z x hzx       -- Symmetrie: x ∼ z
    have hxy : x ~[R] y := hR.trans x z y hxz hzy  -- Transitivität: x ∼ y
    exact (rel_iff_klasse_eq hR x y).mp hxy  -- mit dem vorigen Satz: [x] = [y] (".mp" = Richtung ⇒)
  · -- Fall 2: Es gibt kein solches z.
    right  -- dann ist der Schnitt leer
    rw [Set.eq_empty_iff_forall_notMem]  -- zu zeigen: kein z liegt im Schnitt
    intro z hz        -- Angenommen, z liegt doch im Schnitt …
    exact h ⟨z, hz⟩  -- … das widerspricht Fall 2.

/-- Die Menge aller Äquivalenzklassen `M/∼ = {[m] | m ∈ M}` (Quotient). -/
def quotient (R : Relation α α) : Set (Set α) := {K | ∃ m, K = klasse R m}

/-- **Korollar.** Ist `∼` eine Äquivalenzrelation auf `M`, so liegt jedes Element von `M`
in genau einer Äquivalenzklasse. (`∃!` = "es gibt genau ein")

**Abweichung vom Skript:** „Genau eine Klasse“ wird als `∃! K, K ∈ M/∼ ∧ m ∈ K` formuliert. Das Skript gibt keinen Beweis; wir verwenden den vorigen Satz. -/
theorem genau_eine_klasse {R : Relation α α} (hR : Aequivalenzrelation R) (m : α) :
    ∃! K, K ∈ quotient R ∧ m ∈ K := by
  use klasse R m  -- Die Klasse ist [m].
  constructor  -- Existenz und Eindeutigkeit
  · -- Existenz: [m] ist eine Äquivalenzklasse und m ∈ [m] (Reflexivität).
    exact ⟨⟨m, rfl⟩, hR.refl m⟩  -- [m] = [m] (rfl) und m ∈ [m] (Reflexivität)
  · -- Eindeutigkeit: Ist m in einer Klasse [x], so ist [x] = [m].
    rintro K ⟨⟨x, rfl⟩, hm⟩  -- K = [x] ("rfl" ersetzt K durch [x]) und m ∈ [x], d.h. m ∼ x
    exact ((rel_iff_klasse_eq hR m x).mp hm).symm  -- Satz: [m] = [x], umgedreht [x] = [m]

/-- **Definition (Partition).** Eine *Partition* von `M` ist eine Menge nichtleerer Teilmengen,
die paarweise disjunkt sind und deren Vereinigung `M` ist.
(Mathlib hat dafür `Setoid.IsPartition`.)

**Abweichung vom Skript:** Das Skript sagt „Partition von `M`“; da `M` hier der ganze Typ `α` ist, lautet die Vereinigungsbedingung `⋃₀ P = Set.univ`. -/
def istPartition (P : Set (Set α)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = ∅) ∧
  ⋃₀ P = Set.univ

/-- Skript: Die Äquivalenzklassen `M/∼` bilden eine Partition von `M`. -/
theorem quotient_istPartition {R : Relation α α} (hR : Aequivalenzrelation R) :
    istPartition (quotient R) := by
  constructor  -- erster Teil: Klassen sind nichtleer; Rest folgt
  · -- Jede Klasse [m] ist nicht leer, denn m ∈ [m].
    rintro A ⟨m, rfl⟩     -- Sei A = [m]
    exact ⟨m, hR.refl m⟩  -- m ∈ [m] wegen Reflexivität
  constructor  -- zweiter Teil: disjunkt; dritter Teil: Vereinigung
  · -- Paarweise disjunkt: verschiedene Klassen [x] ≠ [y] haben leeren Schnitt.
    rintro A ⟨x, rfl⟩ B ⟨y, rfl⟩ hne  -- A = [x], B = [y], [x] ≠ [y]
    rcases klassen_gleich_oder_disjunkt hR x y with hgleich | hleer  -- Satz: gleich oder disjunkt
    · exact absurd hgleich hne  -- [x] = [y] widerspricht [x] ≠ [y] ("absurd")
    · exact hleer               -- Schnitt leer: fertig
  · -- Vereinigung ist ganz M: jedes m liegt in seiner Klasse [m].
    ext m  -- Sei m ∈ M beliebig
    constructor  -- beide Inklusionen
    · intro _                 -- "⊆": trivial, alles liegt in Set.univ (= ganz M)
      exact Set.mem_univ m  -- m ∈ M gilt immer
    · intro _                 -- "⊇": m liegt in der Vereinigung …
      rw [Set.mem_sUnion]     -- … d.h. es gibt eine Klasse, die m enthält
      exact ⟨klasse R m, ⟨m, rfl⟩, hR.refl m⟩  -- nämlich [m]

/-! #### Transitiver und reflexiv-transitiver Abschluss -/

/-- Herleitungsregeln für den transitiven Abschluss `R⁺`:
* jedes Paar aus `R` liegt in `R⁺` (`basis`),
* aus `a R⁺ b` und `b R⁺ c` folgt `a R⁺ c` (`schritt`).
(In Mathlib heißt das `Relation.TransGen`.)

**Abweichung vom Skript:** Das Skript definiert `R⁺` als „kleinste transitive Erweiterung“. Wir definieren `R⁺` durch zwei Herleitungsregeln und beweisen die Eigenschaft „kleinste transitive Erweiterung“ danach (`teilmenge_transHuelle`, `transHuelle_transitiv`, `transHuelle_kleinste`). Den Berechnungsalgorithmus aus dem Skript formalisieren wir nicht. -/
inductive TransAbschluss (R : Relation α α) : α → α → Prop
  | basis {a b : α} : a ~[R] b → TransAbschluss R a b
  | schritt {a b c : α} : TransAbschluss R a b → TransAbschluss R b c → TransAbschluss R a c

/-- **Definition.** Der *transitive Abschluss* `R⁺` (kleinste transitive Erweiterung von `R`). -/
def transHuelle (R : Relation α α) : Relation α α := {p | TransAbschluss R p.1 p.2}

/-- **Definition.** Der *reflexiv-transitive Abschluss* `R* := R⁺ ∪ {(a,a) | a ∈ M}`. -/
def reflTransHuelle (R : Relation α α) : Relation α α := transHuelle R ∪ {p | p.1 = p.2}

/-- `R⁺` ist eine Erweiterung von `R`: `R ⊆ R⁺`. -/
theorem teilmenge_transHuelle (R : Relation α α) : R ⊆ transHuelle R := by
  rintro ⟨a, b⟩ hab                -- Sei (a, b) ∈ R
  exact TransAbschluss.basis hab   -- dann (a, b) ∈ R⁺ nach Regel "basis"

/-- `R⁺` ist transitiv. -/
theorem transHuelle_transitiv (R : Relation α α) : transitiv (transHuelle R) := by
  intro a b c hab hbc                    -- Seien a R⁺ b und b R⁺ c
  exact TransAbschluss.schritt hab hbc   -- dann a R⁺ c nach Regel "schritt"

/-- `R⁺` ist die **kleinste** transitive Erweiterung: Ist `S ⊇ R` transitiv, so ist `R⁺ ⊆ S`. -/
theorem transHuelle_kleinste (R S : Relation α α) (hRS : R ⊆ S) (hS : transitiv S) :
    transHuelle R ⊆ S := by
  rintro ⟨a, b⟩ hab                     -- Sei (a, b) ∈ R⁺
  change TransAbschluss R a b at hab    -- d.h. (a, b) wurde mit den Regeln hergeleitet
  -- Induktion über die Herleitung von (a, b):
  induction hab with  -- Fälle: wie wurde (a, b) in R⁺ hergeleitet?
  | basis h =>
    -- Fall "basis": (a, b) ∈ R, also wegen R ⊆ S auch (a, b) ∈ S
    exact hRS h
  | schritt _ _ ih₁ ih₂ =>
    -- Fall "schritt": a R⁺ b, b R⁺ c; Induktionsannahmen: (a,b) ∈ S (ih₁), (b,c) ∈ S (ih₂)
    exact hS _ _ _ ih₁ ih₂  -- S transitiv ⇒ (a, c) ∈ S

/-- Beispiel aus dem Skript: Für `R = {(1,2),(2,3),(3,4)}` gilt `(1,4) ∈ R⁺`. -/
example : (1 : ℕ) ~[transHuelle {(1, 2), (2, 3), (3, 4)}] 4 := by
  -- 1 R⁺ 2 und 2 R⁺ 4, letzteres aus 2 R⁺ 3 und 3 R⁺ 4
  apply TransAbschluss.schritt (b := 2)                        -- Zwischenschritt über 2
  · exact TransAbschluss.basis (by simp)                       -- (1,2) ∈ R
  · apply TransAbschluss.schritt (b := 3)                      -- Zwischenschritt über 3
    · exact TransAbschluss.basis (by simp)                     -- (2,3) ∈ R
    · exact TransAbschluss.basis (by simp)                     -- (3,4) ∈ R

/-- Beispiel: `(4,4) ∈ R*` (reflexiver Anteil). -/
example : (4 : ℕ) ~[reflTransHuelle {(1, 2), (2, 3), (3, 4)}] 4 := by
  right   -- (4,4) liegt im zweiten Teil {(a,a) | a ∈ M} der Vereinigung
  rfl     -- denn 4 = 4

/-! #### Ordnungen -/

/-- **Definition.** `R` ist *irreflexiv*, falls für alle `x` gilt: `x ≁ x`. -/
def irreflexiv (R : Relation α α) : Prop := ∀ x, ¬ x ~[R] x

/-- **Definition.** `R` ist *antisymmetrisch*, falls aus `x ∼ y` und `y ∼ x` folgt `x = y`. -/
def antisymmetrisch (R : Relation α α) : Prop := ∀ x y, x ~[R] y → y ~[R] x → x = y

/-- **Definition.** `R` ist *asymmetrisch*, falls aus `x ∼ y` folgt `y ≁ x`. -/
def asymmetrisch (R : Relation α α) : Prop := ∀ x y, x ~[R] y → ¬ y ~[R] x

/-- **Definition.** `R` ist *total*, falls für alle `x, y` gilt: `x ∼ y` oder `y ∼ x`. -/
def total (R : Relation α α) : Prop := ∀ x y, x ~[R] y ∨ y ~[R] x

/-- **Definition.** *Quasiordnung*: transitiv und reflexiv. -/
def Quasiordnung (R : Relation α α) : Prop := transitiv R ∧ reflexiv R

/-- **Definition.** *Halbordnung* (partielle Ordnung): transitiv, reflexiv, antisymmetrisch. -/
def Halbordnung (R : Relation α α) : Prop := transitiv R ∧ reflexiv R ∧ antisymmetrisch R

/-- **Definition.** (*Totale*) *Ordnung*: transitiv, reflexiv, antisymmetrisch und total.

**Abweichung vom Skript:** Wir schreiben die Ordnung als `transitiv ∧ reflexiv ∧ antisymmetrisch ∧ total` aus, nicht als „Halbordnung ∧ total“; inhaltlich gleich. -/
def Ordnung (R : Relation α α) : Prop :=
  transitiv R ∧ reflexiv R ∧ antisymmetrisch R ∧ total R

/-- **Definition.** *Striktordnung*: transitiv, irreflexiv und asymmetrisch. -/
def Striktordnung (R : Relation α α) : Prop := transitiv R ∧ irreflexiv R ∧ asymmetrisch R

/-- Beispiel aus dem Skript: `≤` auf `ℕ` ist eine totale Ordnung. -/
example : Ordnung {p : ℕ × ℕ | p.1 ≤ p.2} := by
  refine ⟨?_, ?_, ?_, ?_⟩  -- vier Teile ("refine ⟨?_, …⟩": jedes ?_ wird ein eigenes Teilziel)
  · intro x y z hxy hyz         -- transitiv: x ≤ y, y ≤ z
    change x ≤ y at hxy         -- (Mengenschreibweise auflösen)
    change y ≤ z at hyz
    exact le_trans hxy hyz      -- ⇒ x ≤ z
  · intro x                     -- reflexiv
    exact le_refl x             -- x ≤ x
  · intro x y hxy hyx           -- antisymmetrisch: x ≤ y und y ≤ x
    exact le_antisymm hxy hyx   -- ⇒ x = y
  · intro x y                   -- total
    exact le_total x y          -- x ≤ y oder y ≤ x

/-- Beispiel aus dem Skript: `<` auf `ℕ` ist eine Striktordnung. -/
example : Striktordnung {p : ℕ × ℕ | p.1 < p.2} := by
  refine ⟨?_, ?_, ?_⟩  -- drei Teile
  · intro x y z hxy hyz         -- transitiv: x < y, y < z
    change x < y at hxy         -- (Mengenschreibweise auflösen)
    change y < z at hyz
    exact lt_trans hxy hyz      -- ⇒ x < z
  · intro x hxx                 -- irreflexiv: Annahme x < x …
    exact lt_irrefl x hxx       -- … ist unmöglich
  · intro x y hxy hyx           -- asymmetrisch: Annahme x < y und y < x …
    change x < y at hxy  -- (Mengenschreibweise auflösen)
    change y < x at hyx
    exact lt_asymm hxy hyx      -- … ist unmöglich

/-- Beispiel aus dem Skript: `⊆` auf `𝒫(ℕ)` ist eine Halbordnung … -/
example : Halbordnung {p : Set ℕ × Set ℕ | p.1 ⊆ p.2} := by
  refine ⟨?_, ?_, ?_⟩  -- drei Teile: transitiv, reflexiv, antisymmetrisch
  · intro A B C hAB hBC              -- transitiv: A ⊆ B, B ⊆ C
    exact Set.Subset.trans hAB hBC   -- ⇒ A ⊆ C
  · intro A                          -- reflexiv
    exact Set.Subset.refl A          -- A ⊆ A
  · intro A B hAB hBA                -- antisymmetrisch: A ⊆ B und B ⊆ A
    exact Set.Subset.antisymm hAB hBA  -- ⇒ A = B

/-- … aber nicht total: weder `{1,2} ⊆ {3,4}` noch `{3,4} ⊆ {1,2}`. -/
example : ¬ total {p : Set ℕ × Set ℕ | p.1 ⊆ p.2} := by
  intro htotal                              -- Annahme: ⊆ ist total
  rcases htotal {1, 2} {3, 4} with h | h    -- dann {1,2} ⊆ {3,4} oder {3,4} ⊆ {1,2}
  · have h1 : (1 : ℕ) ∈ ({3, 4} : Set ℕ) := h (by simp)  -- 1 ∈ {1,2}, also 1 ∈ {3,4}
    simp at h1                              -- 1 ∈ {3,4} ist falsch
  · have h3 : (3 : ℕ) ∈ ({1, 2} : Set ℕ) := h (by simp)  -- 3 ∈ {3,4}, also 3 ∈ {1,2}
    simp at h3                              -- 3 ∈ {1,2} ist falsch

/-! ## 5.2 Funktionen -/

/-- **Definition.** `R ⊆ M × N` ist *linkstotal*, wenn es zu jedem `x` mindestens ein `y` mit
`x R y` gibt. -/
def linkstotal (R : Relation α β) : Prop := ∀ x, ∃ y, x ~[R] y

/-- **Definition.** `R` ist *rechtstotal*, wenn es zu jedem `y` mindestens ein `x` mit `x R y` gibt. -/
def rechtstotal (R : Relation α β) : Prop := ∀ y, ∃ x, x ~[R] y

/-- **Definition.** `R` ist *linkseindeutig*, wenn es zu jedem `y` höchstens ein `x` mit `x R y`
gibt. -/
def linkseindeutig (R : Relation α β) : Prop := ∀ x₁ x₂ y, x₁ ~[R] y → x₂ ~[R] y → x₁ = x₂

/-- **Definition.** `R` ist *rechtseindeutig*, wenn es zu jedem `x` höchstens ein `y` mit `x R y`
gibt. -/
def rechtseindeutig (R : Relation α β) : Prop := ∀ x y₁ y₂, x ~[R] y₁ → x ~[R] y₂ → y₁ = y₂

/-- **Definition (Funktion).** Eine Relation `f ⊆ M × N` ist eine *Funktion*, wenn es zu jedem
`x` genau ein `y` mit `(x,y) ∈ f` gibt, d.h. `f` ist linkstotal und rechtseindeutig. -/
def istFunktion (R : Relation α β) : Prop := linkstotal R ∧ rechtseindeutig R

/-- In Lean ist eine Funktion `f : α → β` eine Vorschrift `x ↦ f x`. Die zugehörige Relation
(der *Graph* von `f`) ist `{(x, y) | f x = y}`. (Mathlib: `Function.graph`.)

**Abweichung vom Skript:** Im Skript *ist* eine Funktion eine Relation. In Lean ist eine Funktion `f : α → β` eine Rechenvorschrift; die Relation dazu ist ihr Graph. Den Zusammenhang zeigen `graph_istFunktion` und `existiert_funktion`. -/
def graph (f : α → β) : Relation α β := {p | f p.1 = p.2}

/-- Der Graph einer Lean-Funktion ist eine Funktion im Sinne des Skripts. -/
theorem graph_istFunktion (f : α → β) : istFunktion (graph f) := by
  constructor  -- zwei Teile: linkstotal und rechtseindeutig
  · -- linkstotal: zu x gibt es y, nämlich y = f x
    intro x  -- Sei x gegeben
    exact ⟨f x, rfl⟩   -- (x, f x) ∈ graph f, da f x = f x
  · -- rechtseindeutig: aus f x = y₁ und f x = y₂ folgt y₁ = y₂
    intro x y₁ y₂ h₁ h₂  -- Seien (x, y₁), (x, y₂) im Graphen: h₁ und h₂
    change f x = y₁ at h₁  -- ausgeschrieben
    change f x = y₂ at h₂  -- h₂ : f x = y₂
    rw [← h₁, ← h₂]        -- ersetze y₁ und y₂ durch f x ("←" = Gleichung rückwärts benutzen)

/-- Umgekehrt: Zu jeder Relation, die eine Funktion ist, gibt es eine Lean-Funktion `f` mit
diesem Graphen. Das rechtfertigt die Schreibweise `y = f(x)` aus dem Skript. -/
theorem existiert_funktion (R : Relation α β) (hR : istFunktion R) :
    ∃ f : α → β, graph f = R := by
  obtain ⟨hlinks, hrechts⟩ := hR  -- R linkstotal (hlinks) und rechtseindeutig (hrechts)
  -- Zu jedem x gibt es ein y mit x R y; "choose" macht daraus eine Funktion f mit x R f(x).
  choose f hf using hlinks  -- "choose": f x ist ein gewähltes y mit x R y; hf x : x R f(x)
  use f            -- diese Funktion f nehmen wir
  ext ⟨x, y⟩       -- Sei (x, y) beliebig
  constructor  -- beide Inklusionen
  · intro hxy      -- f x = y
    change f x = y at hxy  -- hxy ausgeschrieben
    rw [← hxy]     -- zu zeigen: (x, f x) ∈ R
    exact hf x     -- gilt nach Wahl von f
  · intro hxy      -- (x, y) ∈ R
    show f x = y   -- zu zeigen: f x = y
    exact hrechts x (f x) y (hf x) hxy  -- Rechtseindeutigkeit: x R f(x) und x R y

/-! ### Injektivität, Surjektivität, Bijektivität -/

/-- **Definition.** `f` heißt *injektiv*, wenn für alle `x₁, x₂` gilt:
aus `x₁ ≠ x₂` folgt `f(x₁) ≠ f(x₂)`.
(Mathlibs `Function.Injective` ist die Kontraposition davon, siehe `injektiv_iff`.) -/
def injektiv (f : α → β) : Prop := ∀ x₁ x₂, x₁ ≠ x₂ → f x₁ ≠ f x₂

/-- **Definition.** `f` heißt *surjektiv*, wenn es zu jedem `y` ein `x` gibt mit `f(x) = y`. -/
def surjektiv (f : α → β) : Prop := ∀ y, ∃ x, f x = y

/-- **Definition.** `f` heißt *bijektiv*, wenn `f` injektiv und surjektiv ist. -/
def bijektiv (f : α → β) : Prop := injektiv f ∧ surjektiv f

/-- Zusammenhang mit Mathlib: Dort ist injektiv als "`f x₁ = f x₂ → x₁ = x₂`" definiert
(Kontraposition unserer Definition). -/
theorem injektiv_iff (f : α → β) : injektiv f ↔ Function.Injective f := by
  constructor  -- beide Richtungen
  · intro hf x₁ x₂ hgleich  -- Sei f x₁ = f x₂
    by_contra hne           -- Annahme (für Widerspruch): x₁ ≠ x₂
    exact hf x₁ x₂ hne hgleich  -- dann f x₁ ≠ f x₂ – Widerspruch zu hgleich
  · intro hf x₁ x₂ hne hgleich  -- Sei x₁ ≠ x₂, und angenommen f x₁ = f x₂
    exact hne (hf hgleich)      -- dann x₁ = x₂ – Widerspruch zu hne

/-- Mathlibs `Function.Surjective` ist genau unsere Definition. -/
theorem surjektiv_iff (f : α → β) : surjektiv f ↔ Function.Surjective f :=
  Iff.rfl

/-- Injektiv heißt: der Graph ist linkseindeutig. -/
theorem injektiv_iff_linkseindeutig (f : α → β) : injektiv f ↔ linkseindeutig (graph f) := by
  constructor  -- beide Richtungen
  · intro hf x₁ x₂ y h₁ h₂     -- f x₁ = y und f x₂ = y
    change f x₁ = y at h₁  -- h₁ : f x₁ = y
    change f x₂ = y at h₂  -- h₂ : f x₂ = y
    by_contra hne              -- Annahme: x₁ ≠ x₂
    exact hf x₁ x₂ hne (h₁.trans h₂.symm)  -- dann f x₁ ≠ f x₂, aber f x₁ = y = f x₂
  · intro hlinks x₁ x₂ hne hgleich  -- x₁ ≠ x₂, angenommen f x₁ = f x₂
    exact hne (hlinks x₁ x₂ (f x₂) hgleich rfl)  -- linkseindeutig ⇒ x₁ = x₂, Widerspruch

/-- Surjektiv heißt: der Graph ist rechtstotal. -/
theorem surjektiv_iff_rechtstotal (f : α → β) : surjektiv f ↔ rechtstotal (graph f) :=
  Iff.rfl  -- beide sagen: zu jedem y gibt es x mit f x = y

/-- Beispiel: `f : ℝ → ℝ`, `f(x) = 2x + 3` ist bijektiv. -/
example : bijektiv (fun x : ℝ => 2 * x + 3) := by
  -- ("fun x => 2 * x + 3" ist die Funktion x ↦ 2x + 3)
  constructor  -- injektiv und surjektiv
  · -- injektiv: aus 2x₁ + 3 = 2x₂ + 3 folgt x₁ = x₂
    intro x₁ x₂ hne hgleich  -- x₁ ≠ x₂, angenommen 2x₁+3 = 2x₂+3
    apply hne                -- Widerspruch zu x₁ ≠ x₂: es genügt x₁ = x₂ zu zeigen
    linarith                 -- folgt aus hgleich durch Umformen
  · -- surjektiv: zu y wähle x = (y - 3)/2
    intro y  -- Sei y ∈ ℝ
    use (y - 3) / 2  -- wähle x = (y - 3)/2 (aus y = 2x + 3 nach x aufgelöst)
    ring                     -- 2 · (y-3)/2 + 3 = y (Ausrechnen)

/-- Beispiel: `f : ℝ → ℝ`, `f(x) = x²` ist weder injektiv noch surjektiv. -/
example : ¬ injektiv (fun x : ℝ => x ^ 2) ∧ ¬ surjektiv (fun x : ℝ => x ^ 2) := by
  constructor  -- zwei Teile
  · intro hinj   -- Annahme: injektiv
    exact hinj (-2) 2 (by norm_num) (by norm_num)  -- aber -2 ≠ 2 und (-2)² = 2² = 4
  · intro hsurj  -- Annahme: surjektiv
    obtain ⟨x, hx⟩ := hsurj (-1)  -- dann gäbe es x mit x² = -1
    have hpos : 0 ≤ x ^ 2 := sq_nonneg x  -- Quadrate sind ≥ 0
    simp only at hx    -- hx lesbar machen: x ^ 2 = -1
    linarith           -- Widerspruch: 0 ≤ x² = -1

/-- Beispiel: `f : ℕ → ℤ`, `f(x) = -x` ist injektiv, aber nicht surjektiv. -/
example : injektiv (fun x : ℕ => -(x : ℤ)) ∧ ¬ surjektiv (fun x : ℕ => -(x : ℤ)) := by
  -- "(x : ℤ)" wandelt die natürliche Zahl x in eine ganze Zahl um
  constructor  -- zwei Teile
  · intro a b hne hgleich  -- a ≠ b, angenommen -a = -b
    apply hne              -- es genügt a = b zu zeigen
    simp only at hgleich   -- hgleich lesbar machen: -↑a = -↑b
    omega                  -- aus -a = -b folgt a = b
  · intro hsurj  -- Annahme: f ist surjektiv
    obtain ⟨x, hx⟩ := hsurj 1  -- dann gäbe es x ∈ ℕ mit -x = 1
    simp only at hx            -- hx lesbar machen
    omega                      -- unmöglich, da -x ≤ 0

/-- Beispiel: Die Betragsfunktion `ℤ → ℕ` ist nicht injektiv, aber surjektiv. -/
example : ¬ injektiv Int.natAbs ∧ surjektiv Int.natAbs := by
  constructor  -- zwei Teile
  · intro hinj  -- Annahme: natAbs ist injektiv
    exact hinj (-1) 1 (by norm_num) (by decide)  -- -1 ≠ 1, aber |-1| = |1| = 1
  · intro y  -- Sei y ∈ ℕ; Urbild ist y selbst (als ganze Zahl)
    exact ⟨y, Int.natAbs_natCast y⟩  -- |y| = y für y ∈ ℕ

/-! ### Umkehrfunktion -/

/-- **Definition/Aussage (Umkehrfunktion).** Jede bijektive Funktion `f` ist umkehrbar,
d.h. die Umkehrrelation `f⁻¹` ist wieder eine Funktion.

**Abweichung vom Skript:** Im Skript steht das als Teil einer Definition („jede bijektive Funktion ist umkehrbar“). Hier ist es ein Satz mit Beweis. -/
theorem umkehr_graph_istFunktion (f : α → β) (hf : bijektiv f) :
    istFunktion (umkehr (graph f)) := by
  obtain ⟨hinj, hsurj⟩ := hf  -- f injektiv (hinj) und surjektiv (hsurj)
  constructor  -- linkstotal und rechtseindeutig
  · -- linkstotal: zu y gibt es x mit y f⁻¹ x, d.h. f x = y – das ist die Surjektivität
    intro y  -- Sei y ∈ N
    obtain ⟨x, hx⟩ := hsurj y  -- Surjektivität: es gibt x mit f x = y
    exact ⟨x, hx⟩  -- also (y, x) ∈ f⁻¹
  · -- rechtseindeutig: aus f x₁ = y und f x₂ = y folgt x₁ = x₂ – das ist die Injektivität
    intro y x₁ x₂ h₁ h₂  -- (y, x₁), (y, x₂) ∈ f⁻¹
    change f x₁ = y at h₁  -- h₁ : f x₁ = y
    change f x₂ = y at h₂  -- h₂ : f x₂ = y
    by_contra hne                              -- Annahme: x₁ ≠ x₂
    exact hinj x₁ x₂ hne (h₁.trans h₂.symm)   -- dann f x₁ ≠ f x₂, aber beide = y

/-- Die Umkehrfunktion `f⁻¹ : N → M` einer Bijektion: `f⁻¹(y)` ist "das" `x` mit `f(x) = y`
(gewählt mit `Classical.choose`; existiert wegen Surjektivität).

**Abweichung vom Skript:** Das Skript nimmt `f⁻¹` als Umkehrrelation. Wir definieren `f⁻¹` als Lean-Funktion, deren Wert per `Classical.choose` aus der Surjektivität gewählt wird. Dass das genau die Umkehrrelation ist, zeigt `graph_umkehrfunktion`. -/
noncomputable def umkehrfunktion (f : α → β) (hf : bijektiv f) : β → α :=
  fun y => Classical.choose (hf.2 y)

/-- Nach Wahl gilt `f(f⁻¹(y)) = y`. -/
theorem f_umkehrfunktion (f : α → β) (hf : bijektiv f) (y : β) :
    f (umkehrfunktion f hf y) = y :=
  Classical.choose_spec (hf.2 y)  -- genau die Eigenschaft des gewählten x

/-- **Satz.** Sei `f : M → N` eine Bijektion und `f⁻¹ : N → M`. Dann gilt `f⁻¹(f(x)) = x`
für alle `x ∈ M` und `f(f⁻¹(y)) = y` für alle `y ∈ N`. -/
theorem umkehrfunktion_eigenschaften (f : α → β) (hf : bijektiv f) :
    (∀ x, umkehrfunktion f hf (f x) = x) ∧ (∀ y, f (umkehrfunktion f hf y) = y) := by
  constructor  -- zwei Teile
  · -- f⁻¹(f(x)) = x
    intro x  -- Sei x ∈ M
    by_contra hne  -- Annahme: x' := f⁻¹(f(x)) ≠ x
    -- Injektivität: aus x' ≠ x folgt f(x') ≠ f(x); aber f(x') = f(x) (zweiter Teil für y = f x)
    exact hf.1 _ _ hne (f_umkehrfunktion f hf (f x))
  · -- f(f⁻¹(y)) = y
    exact f_umkehrfunktion f hf  -- das ist genau der Hilfssatz oben

/-- Der Graph der Umkehrfunktion ist genau die Umkehrrelation `f⁻¹` des Graphen von `f`. -/
theorem graph_umkehrfunktion (f : α → β) (hf : bijektiv f) :
    graph (umkehrfunktion f hf) = umkehr (graph f) := by
  ext ⟨y, x⟩  -- Sei (y, x) beliebig
  constructor  -- beide Inklusionen
  · intro h   -- f⁻¹(y) = x
    change umkehrfunktion f hf y = x at h  -- h : f⁻¹(y) = x
    show f x = y              -- zu zeigen: (x, y) ∈ graph f
    rw [← h]                  -- x durch f⁻¹(y) ersetzen
    exact f_umkehrfunktion f hf y  -- f(f⁻¹(y)) = y
  · intro h   -- f x = y
    change f x = y at h  -- h : f x = y
    show umkehrfunktion f hf y = x  -- zu zeigen: f⁻¹(y) = x
    rw [← h]                        -- y durch f x ersetzen
    exact (umkehrfunktion_eigenschaften f hf).1 x  -- f⁻¹(f(x)) = x

/-- Beispiel aus dem Skript: Celsius → Fahrenheit `f(x) = 9/5·x + 32`. -/
noncomputable def celsiusNachFahrenheit (x : ℝ) : ℝ := 9 / 5 * x + 32

/-- Die berechnete Umkehrfunktion `f⁻¹(x) = 5/9·x - 160/9`. -/
noncomputable def fahrenheitNachCelsius (x : ℝ) : ℝ := 5 / 9 * x - 160 / 9

/-- Die beiden Funktionen sind zueinander invers. -/
example (x : ℝ) : fahrenheitNachCelsius (celsiusNachFahrenheit x) = x ∧
    celsiusNachFahrenheit (fahrenheitNachCelsius x) = x := by
  unfold fahrenheitNachCelsius celsiusNachFahrenheit  -- Funktionsgleichungen einsetzen
  constructor <;> ring  -- beide Gleichungen: Ausrechnen ("<;>" = auf beide Teilziele anwenden)

/-! #### Ergänzung (nicht im Skript): Hintereinanderausführung -/

/-- Ergänzung: Der Graph von `g ∘ f` (erst `f`, dann `g`) ist die Komposition `graph f ∘ᵣ graph g`. -/
theorem graph_comp (f : α → β) (g : β → γ) : graph (g ∘ f) = graph f ∘ᵣ graph g := by
  ext ⟨x, z⟩  -- Sei (x, z) beliebig
  constructor  -- beide Inklusionen
  · intro h               -- g(f(x)) = z
    exact ⟨f x, rfl, h⟩   -- Zwischenelement y = f x
  · rintro ⟨y, hf, hg⟩    -- f x = y und g y = z
    change f x = y at hf  -- hf : f x = y
    change g y = z at hg  -- hg : g y = z
    show g (f x) = z  -- zu zeigen: g(f(x)) = z
    rw [hf]               -- f x durch y ersetzen
    exact hg  -- das ist hg

/-- Ergänzung: Hintereinanderausführung injektiver Funktionen ist injektiv. -/
theorem injektiv_comp {f : α → β} {g : β → γ} (hf : injektiv f) (hg : injektiv g) :
    injektiv (g ∘ f) := by
  intro x₁ x₂ hne               -- Sei x₁ ≠ x₂
  exact hg _ _ (hf x₁ x₂ hne)   -- dann f x₁ ≠ f x₂, also g(f x₁) ≠ g(f x₂)

/-- Ergänzung: Hintereinanderausführung surjektiver Funktionen ist surjektiv. -/
theorem surjektiv_comp {f : α → β} {g : β → γ} (hf : surjektiv f) (hg : surjektiv g) :
    surjektiv (g ∘ f) := by
  intro z                       -- Sei z gegeben
  obtain ⟨y, hy⟩ := hg z        -- g surjektiv: g y = z
  obtain ⟨x, hx⟩ := hf y        -- f surjektiv: f x = y
  use x                         -- dann ist g(f(x)) = z
  show g (f x) = z  -- zu zeigen (ausgeschrieben)
  rw [hx, hy]                   -- f x = y einsetzen, dann g y = z

/-- Ergänzung: Hintereinanderausführung bijektiver Funktionen ist bijektiv. -/
theorem bijektiv_comp {f : α → β} {g : β → γ} (hf : bijektiv f) (hg : bijektiv g) :
    bijektiv (g ∘ f) :=
  ⟨injektiv_comp hf.1 hg.1, surjektiv_comp hf.2 hg.2⟩  -- beide Teile von oben

/-- Ergänzung: Die Umkehrfunktion einer Bijektion ist wieder bijektiv. -/
theorem umkehrfunktion_bijektiv (f : α → β) (hf : bijektiv f) :
    bijektiv (umkehrfunktion f hf) := by
  constructor  -- injektiv und surjektiv
  · -- injektiv: aus y₁ ≠ y₂ folgt f⁻¹(y₁) ≠ f⁻¹(y₂)
    intro y₁ y₂ hne hgleich      -- angenommen f⁻¹(y₁) = f⁻¹(y₂)
    apply hne                    -- zeige y₁ = y₂
    calc y₁ = f (umkehrfunktion f hf y₁) := (f_umkehrfunktion f hf y₁).symm  -- y₁ = f(f⁻¹(y₁))
      _ = f (umkehrfunktion f hf y₂) := by rw [hgleich]  -- = f(f⁻¹(y₂)), da f⁻¹(y₁) = f⁻¹(y₂)
      _ = y₂ := f_umkehrfunktion f hf y₂  -- = y₂
  · -- surjektiv: x = f⁻¹(f(x))
    intro x  -- Sei x ∈ M
    exact ⟨f x, (umkehrfunktion_eigenschaften f hf).1 x⟩  -- x = f⁻¹(f(x)) wird von f(x) getroffen

/-! ## 5.3 Abzählbarkeit -/

/-- **Definition.** `M` und `N` heißen *gleichmächtig*, wenn es eine Bijektion `f : M → N` gibt.
(Wir arbeiten mit Typen `M`, `N` statt Mengen.)

**Abweichung vom Skript:** Wir arbeiten mit Typen `M`, `N` statt mit Mengen. Deshalb ist „gleichmächtig“ keine `Relation α α`, und die Bemerkung „Äquivalenzrelation“ wird als drei einzelne Sätze bewiesen. -/
def gleichmaechtig (M N : Type) : Prop := ∃ f : M → N, bijektiv f

/-! ### Bemerkung: "gleichmächtig" ist eine Äquivalenzrelation

(Da "gleichmächtig" eine Beziehung zwischen Typen ist, passt sie nicht in unser `Relation α α`;
wir zeigen die drei Eigenschaften daher einzeln.) -/

/-- Reflexivität: Die Identität `x ↦ x` ist eine Bijektion `M → M`. -/
theorem gleichmaechtig_refl (M : Type) : gleichmaechtig M M := by
  use fun x => x               -- die Identität
  constructor  -- injektiv und surjektiv
  · intro x₁ x₂ hne            -- injektiv: x₁ ≠ x₂ ⇒ x₁ ≠ x₂
    exact hne  -- genau die Annahme
  · intro y                    -- surjektiv: y wird von y getroffen
    exact ⟨y, rfl⟩  -- y ↦ y

/-- Symmetrie: Die Umkehrfunktion einer Bijektion ist eine Bijektion. -/
theorem gleichmaechtig_symm {M N : Type} (h : gleichmaechtig M N) : gleichmaechtig N M := by
  obtain ⟨f, hf⟩ := h                       -- Sei f : M → N bijektiv
  exact ⟨umkehrfunktion f hf, umkehrfunktion_bijektiv f hf⟩  -- f⁻¹ : N → M ist bijektiv

/-- Transitivität: Die Hintereinanderausführung zweier Bijektionen ist eine Bijektion. -/
theorem gleichmaechtig_trans {M N O : Type} (h₁ : gleichmaechtig M N) (h₂ : gleichmaechtig N O) :
    gleichmaechtig M O := by
  obtain ⟨f, hf⟩ := h₁              -- f : M → N bijektiv
  obtain ⟨g, hg⟩ := h₂              -- g : N → O bijektiv
  exact ⟨g ∘ f, bijektiv_comp hf hg⟩  -- g ∘ f : M → O bijektiv

/-! ### Hilberts Hotel (Beispiel)

Lean-Zimmernummern beginnen bei 0. Ein neuer Gast: jeder alte Gast zieht von Zimmer `i`
nach `i + 1`. Das ist injektiv (niemand teilt sich ein Zimmer), aber nicht surjektiv
(Zimmer 0 wird frei). -/
example : injektiv (fun i : ℕ => i + 1) ∧ ¬ surjektiv (fun i : ℕ => i + 1) := by
  constructor  -- zwei Teile
  · intro i j hne hgleich  -- i ≠ j, angenommen i + 1 = j + 1
    apply hne              -- zeige i = j
    simp only at hgleich   -- hgleich lesbar machen
    omega                  -- aus i + 1 = j + 1 folgt i = j
  · intro hsurj  -- Annahme: surjektiv
    obtain ⟨i, hi⟩ := hsurj 0  -- Zimmer 0 wäre belegt: i + 1 = 0
    simp only at hi  -- hi lesbar machen
    omega                      -- unmöglich

/-- **Definition.** `M` heißt *abzählbar*, wenn `M` endlich oder gleichmächtig zu `ℕ` ist.
(`Finite M` ist Mathlibs Begriff "M ist endlich".)

**Abweichung vom Skript:** „Endlich“ ist Mathlibs `Finite M`. Außerdem beginnt `ℕ` in Lean bei 0, im Skript bei 1; für „gleichmächtig zu ℕ“ macht das keinen Unterschied. -/
def abzaehlbar (M : Type) : Prop := Finite M ∨ gleichmaechtig M ℕ

/-- **Definition.** Eine Menge, die nicht abzählbar ist, heißt *überabzählbar*. -/
def ueberabzaehlbar (M : Type) : Prop := ¬ abzaehlbar M

/-- Die Abbildung `f : ℤ → ℕ` aus dem Beweis, angepasst daran, dass in Lean `0 ∈ ℕ` ist:
`f(x) = 2x` für `x ≥ 0` (gerade Zahlen) und `f(x) = -2x - 1` für `x < 0` (ungerade Zahlen).
(Das ist die Skript-Funktion minus 1.) `.toNat` wandelt die (nicht-negative) ganze Zahl in eine
natürliche Zahl um.

**Abweichung vom Skript:** Weil Leans `ℕ` bei 0 beginnt, nehmen wir die Skript-Funktion minus 1: `f(x) = 2x` für `x ≥ 0` und `f(x) = -2x - 1` für `x < 0` (Skript: `2x+1` bzw. `-2x`). -/
def zNachN (x : ℤ) : ℕ := if 0 ≤ x then (2 * x).toNat else (-2 * x - 1).toNat

/-- **Satz.** Die Mengen `ℕ` und `ℤ` sind gleichmächtig, d.h. `ℤ` ist abzählbar.

**Abweichung vom Skript:** Hier wird die verschobene Funktion `zNachN` verwendet (siehe dort). Die Beweisstruktur ist wie im Skript: Fallunterscheidung nach Vorzeichen bzw. gerade/ungerade. Die Rechenschritte erledigt `omega`. -/
theorem int_gleichmaechtig_nat : gleichmaechtig ℤ ℕ := by
  use zNachN  -- wir nehmen die Funktion f = zNachN
  constructor  -- injektiv und surjektiv
  · -- f ist injektiv: Sei a ≠ b und angenommen f(a) = f(b).
    intro a b hne hgleich  -- Annahmen: a ≠ b (hne), f(a) = f(b) (hgleich)
    apply hne    -- zu zeigen: a = b
    unfold zNachN at hgleich  -- Definition von f einsetzen
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b  -- vier Fälle nach Vorzeichen von a und b
    · -- beide nicht-negativ: 2a = 2b, also a = b
      rw [if_pos ha, if_pos hb] at hgleich  -- Definition einsetzen: (2a).toNat = (2b).toNat
      omega  -- also 2a = 2b, d.h. a = b
    · -- a ≥ 0, b < 0: 2a gerade, -2b-1 ungerade – unmöglich
      rw [if_pos ha, if_neg hb] at hgleich  -- (2a).toNat = (-2b-1).toNat
      omega  -- gerade = ungerade: Widerspruch
    · -- a < 0, b ≥ 0: ebenso unmöglich (ungerade = gerade)
      rw [if_neg ha, if_pos hb] at hgleich  -- (-2a-1).toNat = (2b).toNat
      omega  -- ungerade = gerade: Widerspruch
    · -- beide negativ: -2a-1 = -2b-1, also a = b
      rw [if_neg ha, if_neg hb] at hgleich  -- (-2a-1).toNat = (-2b-1).toNat
      omega  -- also a = b
  · -- f ist surjektiv: Sei c ∈ ℕ.
    intro c  -- Sei c ∈ ℕ
    by_cases hc : c % 2 = 0  -- Fall c gerade / c ungerade
    · -- c gerade: x = c/2 ≥ 0 und f(x) = c
      use (c : ℤ) / 2  -- Urbild x = c/2
      unfold zNachN  -- Definition von f einsetzen
      rw [if_pos (by omega)]  -- c/2 ≥ 0, also erster Fall der Definition
      omega                   -- (2 · (c/2)).toNat = c, da c gerade
    · -- c ungerade: x = -(c+1)/2 < 0 und f(x) = c
      use -(((c : ℤ) + 1) / 2)  -- Urbild x = -(c+1)/2
      unfold zNachN  -- Definition von f einsetzen
      rw [if_neg (by omega)]  -- x < 0, also zweiter Fall der Definition
      omega                   -- (-2x - 1).toNat = c, da c ungerade

/-- `ℤ` ist abzählbar. -/
theorem int_abzaehlbar : abzaehlbar ℤ :=
  Or.inr int_gleichmaechtig_nat  -- zweiter Fall der Definition: gleichmächtig zu ℕ

/-- Hilfssatz: Eine Mathlib-Bijektion (`≃`, "Equiv") ist bijektiv in unserem Sinn. -/
theorem bijektiv_of_equiv (e : α ≃ β) : bijektiv e := by
  constructor  -- injektiv und surjektiv
  · exact (injektiv_iff e).mpr e.injective  -- Mathlibs Injektivität übersetzen
  · exact e.surjective                      -- Surjektivität ist dieselbe Definition

/-- **Satz.** `ℚ` ist abzählbar, d.h. gleichmächtig zu `ℕ`.
Skript: Beweis mit dem Cantorschen Diagonal-Abzählschema (Bildargument) – nicht nachgebaut;
wir verwenden Mathlibs Abzählung von `ℚ` (`Denumerable ℚ`), die auf einer anderen
Kodierung beruht.

**Abweichung vom Skript:** Das Cantorsche Abzählschema (Bildargument) wird nicht nachgebaut. Der Beweis verwendet Mathlibs `Denumerable ℚ`. -/
theorem rat_gleichmaechtig_nat : gleichmaechtig ℚ ℕ :=
  ⟨Denumerable.eqv ℚ, bijektiv_of_equiv (Denumerable.eqv ℚ)⟩

/-- **Satz von Cantor** (`prop-potset-maechtiger`, Kern des Beweises): Es gibt keine surjektive
Abbildung `f : M → 𝒫(M)`. (Das Skript nimmt eine Bijektion an, benutzt aber nur die
Surjektivität. Mathlib: `Function.cantor_surjective`.)

**Abweichung vom Skript:** Das Skript nimmt eine *Bijektion* `f : M → 𝒫(M)` an, benutzt aber nur die Surjektivität. Wir zeigen die stärkere Aussage „keine Surjektion“. Der endliche Fall (`|𝒫(M)| = 2^|M|`) wird nicht gesondert behandelt, weil der Diagonalbeweis für alle Mengen funktioniert. -/
theorem cantor (M : Type) (f : M → Set M) : ¬ surjektiv f := by
  intro hsurj                        -- Annahme (für Widerspruch): f ist surjektiv
  let A : Set M := {x | x ∉ f x}     -- Definiere A := {x ∈ M | x ∉ f(x)}  ("let" = Abkürzung)
  obtain ⟨a, ha⟩ := hsurj A          -- f surjektiv: es gibt a mit f(a) = A
  by_cases h : a ∈ f a               -- Wir betrachten zwei Fälle:
  · -- Fall a ∈ f(a) = A: dann gilt nach Definition von A gerade a ∉ f(a). Widerspruch.
    have haA : a ∈ A := by  -- a ∈ A gilt:
      rw [← ha]   -- A durch f(a) ersetzen
      exact h  -- denn a ∈ f(a) (Fall-Annahme h)
    exact haA h   -- a ∈ A heißt a ∉ f(a), Widerspruch zu h
  · -- Fall a ∉ f(a): dann erfüllt a die Bedingung von A, also a ∈ A = f(a). Widerspruch.
    have haA : a ∈ A := h   -- a ∉ f(a) ist genau die Bedingung für a ∈ A
    rw [← ha] at haA        -- A durch f(a) ersetzen: a ∈ f(a)
    exact h haA             -- Widerspruch zu h

/-- **Satz von Cantor:** `𝒫(M)` hat eine größere Mächtigkeit als `M`, d.h. insbesondere sind
`M` und `𝒫(M)` nicht gleichmächtig. (Endliche Mengen behandelt das Skript separat per
`|𝒫(M)| = 2^|M| > |M|`; der Diagonalbeweis oben funktioniert aber für alle Mengen.)

**Abweichung vom Skript:** „Größere Mächtigkeit“ wird nur als „nicht gleichmächtig“ formalisiert (Kardinalzahlvergleich nicht definiert). -/
theorem nicht_gleichmaechtig_potenzmenge (M : Type) : ¬ gleichmaechtig M (Set M) := by
  rintro ⟨f, hf⟩       -- Annahme: es gibt eine Bijektion f : M → 𝒫(M)
  exact cantor M f hf.2  -- dann wäre f surjektiv – Widerspruch zum Satz von Cantor

/-- **Satz.** Ist `M` gleichmächtig zu `ℕ`, so ist `𝒫(M)` nicht abzählbar.
Insbesondere ist `𝒫(ℕ)` nicht abzählbar.

**Abweichung vom Skript:** Verallgemeinert auf jedes `M`, das gleichmächtig zu `ℕ` ist. Damit sind `𝒫(ℕ)`, `𝒫(ℤ)` und `𝒫(ℚ)` gleich mit erledigt. -/
theorem potenzmenge_ueberabzaehlbar (M : Type) (hM : gleichmaechtig M ℕ) :
    ueberabzaehlbar (Set M) := by
  rintro (hendlich | hgleich)  -- Annahme: 𝒫(M) ist abzählbar; zwei Fälle
  · -- Fall 1: 𝒫(M) ist endlich. Dann ist auch M endlich (x ↦ {x} ist injektiv) …
    have hMendlich : Finite M :=  -- Finite.of_injective: injektiv in endliche Menge ⇒ endlich
      Finite.of_injective (fun x => ({x} : Set M)) Set.singleton_injective
    obtain ⟨g, hg⟩ := hM         -- … und g : M → ℕ bijektiv
    have hNendlich : Finite ℕ := Finite.of_surjective g hg.2  -- also wäre ℕ endlich
    exact not_finite ℕ           -- Widerspruch: ℕ ist unendlich
  · -- Fall 2: 𝒫(M) gleichmächtig zu ℕ. Mit ℕ gleichmächtig zu M wäre 𝒫(M) gleichmächtig zu M …
    -- (benutzt Transitivität und Symmetrie von "gleichmächtig")
    have h : gleichmaechtig (Set M) M := gleichmaechtig_trans hgleich (gleichmaechtig_symm hM)
    -- … also M gleichmächtig zu 𝒫(M): Widerspruch zum Satz von Cantor.
    exact nicht_gleichmaechtig_potenzmenge M (gleichmaechtig_symm h)

/-- **Satz** (Diagonalargument, Version mit 0-1-Folgen statt Dezimalbrüchen):
Es gibt keine surjektive Abbildung `f : ℕ → (ℕ → Bool)`, d.h. die unendlichen 0-1-Folgen
lassen sich nicht abzählen. (`f n` ist die `n`-te Zeile der Tabelle, `f n i` ihre `i`-te Ziffer
`d_{n,i}`.)

**Abweichung vom Skript:** Das Skript arbeitet mit Dezimalbrüchen aus `[0,1)`. Wir verwenden unendliche 0-1-Folgen `ℕ → Bool`; damit fällt das Problem der Doppeldarstellung (0,0999… = 0,1) weg. Die Diagonalkonstruktion ist dieselbe. -/
theorem diagonalargument (f : ℕ → (ℕ → Bool)) : ¬ surjektiv f := by
  intro hsurj  -- Annahme (für Widerspruch): f ist surjektiv
  -- Konstruiere die Diagonalfolge b mit b_i ≠ d_{i,i}: b_i := nicht d_{i,i}
  let b : ℕ → Bool := fun i => !(f i i)
  obtain ⟨n, hn⟩ := hsurj b   -- f surjektiv: b kommt als Zeile n vor, f(n) = b
  have h₁ : f n n = b n := by rw [hn]  -- an der Stelle n: d_{n,n} = b_n
  have h₂ : b n = !(f n n) := rfl       -- nach Konstruktion: b_n = nicht d_{n,n}
  rw [h₂] at h₁                         -- also d_{n,n} = nicht d_{n,n}
  simp at h₁                            -- das ist unmöglich (kein Wahrheitswert ist seine Negation)

/-- **Satz.** Die Menge der reellen Zahlen ist nicht abzählbar.
Skript: Diagonalbeweis mit Dezimalbrüchen – die Dezimaldarstellung reeller Zahlen ist in Lean
aufwendig; das Diagonalargument selbst steht oben (`diagonalargument`). Hier nutzen wir Mathlibs
Ergebnis `Cardinal.not_countable_real`.

**Abweichung vom Skript:** Kein Diagonalbeweis über Dezimalbrüche. Der Beweis verwendet Mathlibs `Cardinal.not_countable_real` (siehe auch `diagonalargument`). -/
theorem reell_ueberabzaehlbar : ueberabzaehlbar ℝ := by
  rintro (hendlich | ⟨f, hf⟩)  -- Annahme: ℝ ist abzählbar; zwei Fälle
  · exact not_finite ℝ         -- Fall endlich: ℝ ist aber unendlich
  · -- Fall f : ℝ → ℕ bijektiv: dann wäre ℝ abzählbar im Sinne von Mathlib (`Countable`)
    have hcount : Countable ℝ := Function.Injective.countable ((injektiv_iff f).mp hf.1)
    exact Cardinal.not_countable_real Set.countable_univ  -- Widerspruch zu Mathlib

/-- **Satz.** Das reelle Intervall `[0,1)` ist nicht abzählbar. (Wieder mit Mathlib.)

**Abweichung vom Skript:** Der Beweis verwendet das Mathlib-Lemma `Cardinal.Real.Ico_countable_iff` statt des Diagonalbeweises aus dem Skript. -/
theorem intervall_ueberabzaehlbar : ueberabzaehlbar (Set.Ico (0 : ℝ) 1) := by
  -- Mathlib: ein Intervall [x, y) ist genau dann abzählbar, wenn y ≤ x
  have hnicht : ¬ (Set.Ico (0 : ℝ) 1).Countable := by
    rw [Cardinal.Real.Ico_countable_iff]  -- … also müsste 1 ≤ 0 gelten
    norm_num                              -- das ist falsch
  rintro (hendlich | ⟨f, hf⟩)  -- Annahme: [0,1) abzählbar; zwei Fälle
  · -- endlich ⇒ abzählbar (im Sinne von Mathlib), Widerspruch
    exact hnicht (Set.toFinite _).countable
  · -- bijektiv zu ℕ ⇒ abzählbar (im Sinne von Mathlib), Widerspruch
    have hcount : Countable (Set.Ico (0 : ℝ) 1) :=
      Function.Injective.countable ((injektiv_iff f).mp hf.1)
    exact hnicht (Set.countable_coe_iff.mp hcount)  -- Mathlibs zwei Countable-Begriffe übersetzen

/-- **Satz.** Die reellen Zahlen, das reelle Intervall `[0,1)`, sowie die Potenzmengen von `ℕ`,
`ℤ` und `ℚ` sind allesamt überabzählbar. -/
theorem ueberabzaehlbare_mengen :
    ueberabzaehlbar ℝ ∧ ueberabzaehlbar (Set.Ico (0 : ℝ) 1) ∧
    ueberabzaehlbar (Set ℕ) ∧ ueberabzaehlbar (Set ℤ) ∧ ueberabzaehlbar (Set ℚ) :=
  ⟨reell_ueberabzaehlbar,                            -- ℝ
   intervall_ueberabzaehlbar,                         -- [0,1)
   potenzmenge_ueberabzaehlbar ℕ (gleichmaechtig_refl ℕ),  -- 𝒫(ℕ), da ℕ gleichmächtig zu ℕ
   potenzmenge_ueberabzaehlbar ℤ int_gleichmaechtig_nat,   -- 𝒫(ℤ), da ℤ gleichmächtig zu ℕ
   potenzmenge_ueberabzaehlbar ℚ rat_gleichmaechtig_nat⟩   -- 𝒫(ℚ), da ℚ gleichmächtig zu ℕ

end Relationen
end DiskreteStrukturen
