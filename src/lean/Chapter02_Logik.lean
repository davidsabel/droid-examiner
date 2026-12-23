import Mathlib

/-!
# Kapitel 2 – Logik

Diese Datei folgt der Gliederung von `skript/chapter-logik.tex`.

* Abschnitt 2.1/2.2 (Aussagenlogik): Wie im Skript unterscheiden wir **Syntax** und **Semantik**.
  Aussagenlogische Formeln sind ein eigener Datentyp `Formel V` (Variablen vom Typ `V`).
  Damit Lean-Kernnotation (`¬`, `∧`, `∨`, `→`, `↔`) nicht überschrieben wird, schreiben wir die
  *syntaktischen* Junktoren mit einem kleinen `ₛ` („syntaktisch“), passend zu den Skript-Makros
  `\synneg`, `\synwedge`, …:

  | Skript            | Lean        | Name          |
  |-------------------|-------------|---------------|
  | `w`, `f`          | `wahr`, `falsch` | Wahrheitswerte als Formeln |
  | `¬F`              | `¬ₛ F`      | Negation      |
  | `F ∧ G`           | `F ∧ₛ G`    | Konjunktion   |
  | `F ∨ G`           | `F ∨ₛ G`    | Disjunktion   |
  | `F ⊕ G`           | `F ⊕ₛ G`    | xorvalenz  |
  | `F → G`           | `F →ₛ G`    | Implikation   |
  | `F ↔ G`           | `F ↔ₛ G`    | Äquivalenz    |
  | `F ≡ G`           | `F ≡ G`     | logische Äquivalenz (Semantik!) |

  Die Notation ist `scoped`, d. h. sie gilt nur nach `open DiskreteStrukturen.Logik.Formel`
  (bzw. innerhalb dieses Namensraums) und stört andere Dateien nicht.
  Die Prioritäten sind wie im Skript: `¬ₛ` bindet am stärksten, dann `∧ₛ`, `⊕ₛ`, `∨ₛ`, `→ₛ`, `↔ₛ`.
  Bei `→ₛ` und `↔ₛ` *müssen* (wie im Skript) Klammern gesetzt werden, wenn sie verkettet werden.
* Wahrheitswerte sind Lean-`Bool`: `true` entspricht `w`, `false` entspricht `f`.
* Abschnitt 2.4 (Prädikatenlogik): Hier arbeiten wir – wie das Skript, das diesen Teil informell
  behandelt – direkt mit Lean-Aussagen (`Prop`), Prädikaten `P : α → Prop` und den
  Lean-Quantoren `∀`, `∃`. Ein Universum ist ein Typ `α`. Logische Äquivalenz von Aussagen ist
  dort `↔`.

## Abweichungen vom Skript

* Formeln als Datentyp mit beliebigem Variablentyp `V` und `scoped` Notation `¬ₛ`, `∧ₛ`, … – `Formel`
* Belegungen sind Funktionen auf allen Variablen (nicht nur endlich vielen), Wahrheitswerte `Bool` – `Belegung`
* Tautologie- und xordiktionsbeispiel für beliebige Formeln statt Variablen – `example`s in 2.2.1
* Substitution vor dem Ersetzungssatz definiert, braucht `[DecidableEq V]` – `einsetzen`
* „offensichtlicher“ Hilfssatz `𝓑(F[H/A]) = 𝓑'(F)` explizit per Induktion bewiesen – `wert_einsetzen`
* Teilformel-Ersetzung über Schablone mit Platzhalter-Variable modelliert – `ersetzung`
* Wahrheitstabelle direkt über die Werte von `F`, `G` statt explizitem Zitat des Substitutionssatzes – `deMorgan_und` (und alle Rechengesetze)
* Dualität: duale Umformungsketten explizit ausgeschrieben – `absorption_oder`, `idempotenz_und`
* Vereinfachungsbeispiel für beliebige Formeln `A`, `B` – `example` nach `idempotenz_und`
* Boolesche Funktionen als `(Fin n → Bool) → Bool`, Variablen ab 0 nummeriert, Zeilen über Mathlibs `Finset.univ` – `dnf`, `dnf_berechnet`
* Vollständigkeit mit Zusatzvoraussetzung `[Inhabited V]`, formalisiert über Prädikate `nurNegUndOder` usw. – `vollstaendig_neg_und_oder`, `vollstaendig_neg_oder`, `vollstaendig_neg_und`
* 2-aus-3-Vereinfachung nur per Wahrheitstabelle statt Umformungskette – `zweiAusDrei_vereinfacht`
* Pfefferdieb-Vereinfachung per Wahrheitstabelle – `pfefferdieb`
* Prädikatenlogik: Universum = Typ, `≡` wird `↔`, endliche Universen als Listen (leere Liste erlaubt) – `alleUnd`, `alle_endlich`, `existiert_endlich`, `nicht_alle`, `nicht_existiert`, `alle_und`, `existiert_oder`, `alle_vertauschen`, `existiert_vertauschen`
* Gegenbeispiele zu den Nicht-Gesetzen über `ℕ` mit gerade/ungerade statt Autos (Mathlib-Lemmas) – `alle_oder_falsch`, `existiert_und_falsch`
* Mathlib-Lemmas in Beispielen: `Nat.Prime.eq_two_or_odd'`, `Real.sq_sqrt`, `Nat.pow_le_pow_left` – `example`s in 2.5

## Nicht formalisiert

* Abschnitt „Was sind Aussagen?“ (Beispiele natürlichsprachlicher Sätze, Lügner-Paradoxon) – informell.
* Beispiel zu mehrdeutigen Klammerungen von `¬A ∨ B ∧ C` – die Prioritäten sind in der Notation festgelegt,
  ein Lean-Satz darüber wäre nicht sinnvoll.
* Dualitätsprinzip als allgemeiner Metasatz – nur durch explizit ausgeschriebene duale Beweise ersetzt.
* Bemerkung „Boolesche Algebra“ – reine Begriffsbildung (Mathlib hat dafür `BooleanAlgebra`).
* Übungsaufgabe „`{⊕, ∨, w}` ist vollständig“ – Übungsaufgabe.
* Schaltkreis-Zeichnung, SAT-Solver-Bemerkungen – Bilder bzw. informell.
* Sprachliche Beispiele (Menschen, Autos, Klausuren, Studierende/Aufgaben) – nicht formal.
* Beispiel `∀ x, y ∈ ℝ: x ≥ y ∨ x < y` mit vertauschten Quantoren – direkter Spezialfall von `alle_vertauschen`.

## Zusätze (nicht im Skript)

* Konkrete Tabellen der Junktoren als Funktionen `semNeg`, `semUnd`, … und Hilfslemmas `semUnd_eq_true`, `semOder_eq_true`
* `Aequivalent.refl`, `Aequivalent.symm`, `Aequivalent.trans` und die `Trans`-Instanz für `calc`
* Kongruenzlemmas `kongruenz_neg`, `kongruenz_und`, `kongruenz_oder`, `kongruenz_xor`, `kongruenz_impl`, `kongruenz_aequiv`
* DNF-Hilfsbegriffe `grossesUnd`, `grossesOder`, `literal`, `zeilenformel` mit Lemmas `wert_grossesUnd`, `wert_grossesOder`, `wert_literal`, `wert_zeilenformel`
* Beweis, dass `{w, f, ∧, ∨}` nicht vollständig ist: `monoton`, `nicht_vollstaendig_wf_und_oder`
* Die gültigen Richtungen der Nicht-Gesetze: `alle_oder_eine_richtung`, `existiert_und_eine_richtung`, `existiert_alle_zu_alle_existiert`
* Lösungen der Übungsaufgaben: `kommutativ_xor`, `assoziativ_xor`, Belegung `𝓑₂` (Aufgabe in 2.1.3)

Ein allgemeiner Lean-Spickzettel steht in `Chapter01_Einleitung.lean`.

## In diesem Kapitel neu verwendete Lean-Taktiken

* `intro B`        – „Sei `B` beliebig“ (für `∀`) bzw. „Angenommen …“ (für `→`).
* `simp only [wert]` – setzt die Definition `wert` (die Semantik) ein, sonst nichts.
* `cases wert B F` – Fallunterscheidung: der Wert von `F` ist `true` oder `false`
  (eine Zeile der Wahrheitstabelle pro Fall).
* `t₁ <;> t₂`      – führe `t₂` in *allen* Fällen aus, die `t₁` erzeugt (ganze Wahrheitstabelle).
* `rfl`            – beide Seiten sind durch Ausrechnen gleich („Nachschauen in der Tabelle“).
* `decide`         – Lean prüft eine endliche Aussage durch Ausrechnen.
* `exact h`        – „das ist genau `h`“.
* `rw [h]`         – ersetze gemäß Gleichung/Äquivalenz `h` (rewrite).
* `calc`           – Umformungskette `F ≡ G ≡ H …` wie im Skript, jeder Schritt mit Begründung.
* `constructor`    – eine `↔`- oder `∧`-Aussage in ihre zwei Teile zerlegen.
* `obtain ⟨x, hx⟩ := h` – aus `h : ∃ x, …` (oder `h : A ∧ B`) die Bestandteile herausholen.
* `rcases h with h₁ | h₂` – Fallunterscheidung für `h : A ∨ B`.
* `left` / `right` – von `A ∨ B` die linke bzw. rechte Seite zeigen.
* `use x`          – für `∃ x, …`: „wähle `x`“.
* `by_cases h : A` – Fallunterscheidung: `A` gilt oder `A` gilt nicht.
* `by_contra h`    – Widerspruchsbeweis: nimm das Gegenteil des Ziels als `h` an.
* `induction F with …` – strukturelle Induktion über den Aufbau einer Formel (bzw. Liste).
* `have h : A := …` – Zwischenbehauptung.
* `show A`         – macht das Ziel explizit lesbar.
* `funext i`       – zwei Funktionen sind gleich, wenn sie an jeder Stelle `i` gleich sind.
* `apply h`        – rückwärts schließen: „wegen `h` genügt es zu zeigen …“.
* `refine ⟨a, ?_⟩` – wie `exact`, aber mit Lücken `?_`, die danach bewiesen werden.
* `absurd h₁ h₂`   – aus `h₁ : A` und `h₂ : ¬A` (Widerspruch) folgt alles.
* `hG.elim`        – aus `hG : False` folgt alles.
* `simp [..]`, `omega`, `norm_num`, `positivity` – nur für einfache Rechen- bzw. Aufräumschritte.
-/

namespace DiskreteStrukturen
namespace Logik

/-! ## 2.1 Aussagen und die Aussagenlogik -/

/-! ### 2.1.1 Was sind Aussagen?

Eine Aussage ist ein sprachlicher Satz, der entweder wahr oder falsch ist.
In Lean entsprechen Aussagen dem Typ `Prop`; das wird erst in Abschnitt 2.4 wichtig.
Für die Aussagenlogik abstrahieren wir von den Sätzen und verwenden Variablen.
-/

/-! ### 2.1.2 Syntax der Aussagenlogik -/

/-- **Definition (Aussagenlogische Formeln).** Atomare Aussagen (`w`, `f`, Variablen) sind Formeln.
Sind `F` und `G` Formeln, so auch `¬F`, `F ∧ G`, `F ∨ G`, `F ⊕ G`, `F → G`, `F ↔ G`.
Die Variablen haben einen beliebigen Typ `V` (z. B. Großbuchstaben `A`, `B`, `C`).

**Abweichung vom Skript:** Variablen haben einen beliebigen Typ `V` statt Großbuchstaben; die Junktoren sind Konstruktoren mit eigener, `scoped` Notation `¬ₛ`, `∧ₛ`, … (statt `¬`, `∧`, …), damit Lean-Kernnotation nicht überschrieben wird. Klammerregeln werden über Prioritäten der Notation umgesetzt. -/
inductive Formel (V : Type) where
  /-- der Wahrheitswert `w` als Formel -/
  | wahr : Formel V
  /-- der Wahrheitswert `f` als Formel -/
  | falsch : Formel V
  /-- eine aussagenlogische Variable `A` -/
  | var : V → Formel V
  /-- Negation `¬F` -/
  | neg : Formel V → Formel V
  /-- Konjunktion `F ∧ G` -/
  | und : Formel V → Formel V → Formel V
  /-- Disjunktion `F ∨ G` -/
  | oder : Formel V → Formel V → Formel V
  /-- xorvalenz (exklusives Oder) `F ⊕ G` -/
  | xor : Formel V → Formel V → Formel V
  /-- Implikation `F → G` -/
  | impl : Formel V → Formel V → Formel V
  /-- Äquivalenz (Biimplikation) `F ↔ G` -/
  | aequiv : Formel V → Formel V → Formel V
deriving Repr, DecidableEq

namespace Formel

variable {V : Type}

/-! Notation für die syntaktischen Junktoren (nur in diesem Namensraum gültig, siehe oben). -/
@[inherit_doc] scoped prefix:80 "¬ₛ " => Formel.neg
@[inherit_doc] scoped infixr:70 " ∧ₛ " => Formel.und
@[inherit_doc] scoped infixr:65 " ⊕ₛ " => Formel.xor
@[inherit_doc] scoped infixr:60 " ∨ₛ " => Formel.oder
-- `infix` (ohne l/r): verkettete Implikationen/Äquivalenzen müssen geklammert werden – wie im Skript.
@[inherit_doc] scoped infix:55 " →ₛ " => Formel.impl
@[inherit_doc] scoped infix:50 " ↔ₛ " => Formel.aequiv

/-- Variablen für die Beispiele des Skripts. -/
inductive ABC where
  | A | B | C
deriving DecidableEq, Repr

/-- Beispiel aus dem Skript: `(A ∨ (B ∧ ¬(C → w)))` ist eine aussagenlogische Formel.
(Lean prüft beim Übersetzen, dass der Ausdruck nach den Bildungsregeln aufgebaut ist.) -/
def beispielFormel : Formel ABC :=
  var .A ∨ₛ (var .B ∧ₛ ¬ₛ (var .C →ₛ wahr))

/-! ### 2.1.3 Semantik der Aussagenlogik

Die Junktoren sind Funktionen auf Wahrheitswerten, festgelegt durch Wahrheitstabellen.
Wir schreiben die Tabellen Zeile für Zeile ab (`true` = `w`, `false` = `f`).
-/

/-- **Definition (Semantik der Negation)** als Wahrheitstabelle. -/
def semNeg : Bool → Bool
  | true  => false
  | false => true

/-- **Definition (Semantik der Konjunktion)** als Wahrheitstabelle. -/
def semUnd : Bool → Bool → Bool
  | false, false => false
  | false, true  => false
  | true,  false => false
  | true,  true  => true

/-- **Definition (Semantik der Disjunktion)** als Wahrheitstabelle. -/
def semOder : Bool → Bool → Bool
  | false, false => false
  | false, true  => true
  | true,  false => true
  | true,  true  => true

/-- **Definition (Semantik von Xor)** als Wahrheitstabelle. -/
def semxor : Bool → Bool → Bool
  | false, false => false
  | false, true  => true
  | true,  false => true
  | true,  true  => false

/-- **Definition (Semantik der Implikation)** als Wahrheitstabelle. -/
def semImpl : Bool → Bool → Bool
  | false, false => true
  | false, true  => true
  | true,  false => false
  | true,  true  => true

/-- **Definition (Semantik der Äquivalenz)** als Wahrheitstabelle. -/
def semAequiv : Bool → Bool → Bool
  | false, false => true
  | false, true  => false
  | true,  false => false
  | true,  true  => true

/-- Eine **Belegung** `𝓑` weist jeder Variablen einen Wahrheitswert zu.

**Abweichung vom Skript:** Das Skript belegt nur endlich viele Variablen (mindestens die von `F`); in Lean ist eine Belegung eine Funktion auf *allen* Variablen. Wahrheitswerte sind `Bool` (`true` = `w`, `false` = `f`). -/
abbrev Belegung (V : Type) := V → Bool

/-- Der **Wahrheitswert `𝓑(F)`** einer Formel `F` unter der Belegung `𝓑`:
Variablen durch ihre Belegung ersetzen und von innen nach außen mit den Tabellen der
Junktoren ausrechnen. -/
def wert (B : Belegung V) : Formel V → Bool
  | wahr       => true
  | falsch     => false
  | var A      => B A
  | neg F      => semNeg (wert B F)
  | und F G    => semUnd (wert B F) (wert B G)
  | oder F G   => semOder (wert B F) (wert B G)
  | xor F G    => semxor (wert B F) (wert B G)
  | impl F G   => semImpl (wert B F) (wert B G)
  | aequiv F G => semAequiv (wert B F) (wert B G)

/-- Die Belegung `{A ↦ a, B ↦ b, C ↦ c}` für drei Variablen. -/
def belegung (a b c : Bool) : Belegung ABC
  | .A => a
  | .B => b
  | .C => c

/-- Die Formel `F = ((A ∧ ¬B) → ¬(C → A))` aus dem Beispiel des Skripts. -/
def F₁ : Formel ABC := (var .A ∧ₛ ¬ₛ var .B) →ₛ ¬ₛ (var .C →ₛ var .A)

/-- Beispiel: Für `𝓑₁ = {A ↦ f, B ↦ f, C ↦ w}` gilt `𝓑₁(F) = w`. -/
example : wert (belegung false false true) F₁ = true := by
  rfl  -- Ausrechnen von innen nach außen, genau wie die Rechnung im Skript ("rfl" = durch Ausrechnen gleich)

/-- Aufgabe: Für `𝓑₂ = {A ↦ w, B ↦ f, C ↦ w}` gilt `𝓑₂(F) = f`. -/
example : wert (belegung true false true) F₁ = false := by
  rfl  -- Ausrechnen

/-- Beispiel: Die Wahrheitstabelle für `(A ∧ ¬B) → ¬(A ∨ C)`.
Wir gehen die 8 Zeilen (Belegungen von `A, B, C`) in derselben Reihenfolge wie im Skript durch
und erhalten die letzte Spalte der Tabelle (Schritt 7). -/
example :
    [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
     (true, false, false),  (true, false, true),  (true, true, false),  (true, true, true)].map
      (fun (a, b, c) => wert (belegung a b c) ((var .A ∧ₛ ¬ₛ var .B) →ₛ ¬ₛ (var .A ∨ₛ var .C)))
    = [true, true, true, true, false, false, true, true] := by
  rfl  -- Lean rechnet alle 8 Zeilen der Tabelle aus

/-! ## 2.2 Gesetze der Logik -/

/-! ### 2.2.1 Tautologien und xordiktionen -/

/-- **Definition (Tautologie).** `F` ist für jede Belegung wahr. -/
def Tautologie (F : Formel V) : Prop := ∀ B : Belegung V, wert B F = true

/-- **Definition (Kontradiktion / Widerspruch).** `F` ist für jede Belegung falsch. -/
def Kontradiktion (F : Formel V) : Prop := ∀ B : Belegung V, wert B F = false

/-- **Definition (erfüllbar).** `F` ist für mindestens eine Belegung wahr. -/
def Erfuellbar (F : Formel V) : Prop := ∃ B : Belegung V, wert B F = true

/-- **Definition (widerlegbar).** `F` ist für mindestens eine Belegung falsch. -/
def Widerlegbar (F : Formel V) : Prop := ∃ B : Belegung V, wert B F = false

/-- Beispiel: `(A ∧ B) → A` ist eine Tautologie (hier sogar für beliebige Formeln `F`, `G`).

**Abweichung vom Skript:** verallgemeinert von Variablen `A`, `B` auf beliebige Formeln `F`, `G`. -/
example (F G : Formel V) : Tautologie ((F ∧ₛ G) →ₛ F) := by
  intro B             -- Sei B eine beliebige Belegung. ("intro" = "Sei … gegeben")
  simp only [wert]    -- Semantik einsetzen: Wert der Formel durch die Tabellen der Junktoren ausdrücken
                      -- ("simp only [wert]" = nur die Definition von `wert` auffalten)
  -- Wahrheitstabelle: "cases" unterscheidet die Fälle Wert = false / true,
  -- "<;>" wiederholt das für alle entstandenen Fälle; "rfl" schaut in der Tabelle nach.
  cases wert B F <;> cases wert B G <;> rfl  -- Wahrheitstabelle: alle 4 Zeilen nachrechnen

/-- Beispiel: `A ∧ ¬A` ist eine Kontradiktion.

**Abweichung vom Skript:** verallgemeinert von der Variablen `A` auf eine beliebige Formel `F`. -/
example (F : Formel V) : Kontradiktion (F ∧ₛ ¬ₛ F) := by
  intro B             -- Sei B eine beliebige Belegung.
  simp only [wert]    -- Semantik einsetzen
  cases wert B F <;> rfl  -- Wahrheitstabelle mit 2 Zeilen

/-! ### 2.2.2 Logische Äquivalenz -/

/-- **Definition (Logische Äquivalenz).** `F ≡ G`, wenn für jede Belegung `𝓑` gilt `𝓑(F) = 𝓑(G)`. -/
def Aequivalent (F G : Formel V) : Prop := ∀ B : Belegung V, wert B F = wert B G

@[inherit_doc] scoped infix:40 " ≡ " => Aequivalent

/-- `≡` ist reflexiv: `F ≡ F`. -/
theorem Aequivalent.refl (F : Formel V) : F ≡ F := by
  intro B   -- Sei B eine beliebige Belegung.
  rfl       -- 𝓑(F) = 𝓑(F)

/-- `≡` ist symmetrisch: aus `F ≡ G` folgt `G ≡ F`. -/
theorem Aequivalent.symm {F G : Formel V} (h : F ≡ G) : G ≡ F := by
  intro B             -- Sei B eine beliebige Belegung.
  exact (h B).symm    -- Aus 𝓑(F) = 𝓑(G) folgt 𝓑(G) = 𝓑(F). ("exact" = genau das ist schon gezeigt;
                      -- "(h B)" = Annahme h angewendet auf B; ".symm" = Gleichung umdrehen)

/-- `≡` ist transitiv: aus `F ≡ G` und `G ≡ H` folgt `F ≡ H`. -/
theorem Aequivalent.trans {F G H : Formel V} (h₁ : F ≡ G) (h₂ : G ≡ H) : F ≡ H := by
  intro B                        -- Sei B eine beliebige Belegung.
  exact (h₁ B).trans (h₂ B)      -- 𝓑(F) = 𝓑(G) = 𝓑(H) (".trans" = Gleichungen verketten)

/-- Damit können wir Umformungsketten `F ≡ G ≡ H ≡ …` mit `calc` schreiben (wie im Skript). -/
instance : Trans (@Aequivalent V) (@Aequivalent V) (@Aequivalent V) where
  trans := Aequivalent.trans

/-- Beispiel: `A → B ≡ ¬A ∨ B` (per Wahrheitstabelle). -/
theorem impl_aequiv (F G : Formel V) : F →ₛ G ≡ ¬ₛ F ∨ₛ G := by
  intro B             -- Sei B eine beliebige Belegung.
  simp only [wert]    -- Semantik einsetzen
  cases wert B F <;> cases wert B G <;> rfl  -- Spalten 4 und 5 der Tabelle sind identisch

/-- **Satz.** `F` und `G` sind genau dann logisch äquivalent, wenn `(F ↔ G)` eine Tautologie ist. -/
theorem aequivalent_iff_tautologie (F G : Formel V) : (F ≡ G) ↔ Tautologie (F ↔ₛ G) := by
  constructor  -- Wir zeigen beide Richtungen einzeln. ("constructor" zerlegt ↔ in zwei Teile)
  · -- "⇒": Seien F und G logisch äquivalent ("·" markiert den Beweis eines Teilziels).
    intro hFG B                        -- Annahme hFG : F ≡ G; sei B eine beliebige Belegung.
    have hB : wert B F = wert B G := hFG B  -- Da F ≡ G, gilt 𝓑(F) = 𝓑(G). ("have" = Zwischenbehauptung)
    show semAequiv (wert B F) (wert B G) = true  -- Zu zeigen: 𝓑(F ↔ G) = w ("show" = Ziel lesbar machen)
    rw [hB]                            -- Ersetze 𝓑(F) durch 𝓑(G). ("rw" = Gleiches durch Gleiches ersetzen)
    cases wert B G <;> rfl             -- Tabelle von ↔: gleiche Werte ergeben w
  · -- "⇐": Sei (F ↔ G) eine Tautologie.
    intro hT B                         -- Annahme hT; sei B eine beliebige Belegung.
    have hB : semAequiv (wert B F) (wert B G) = true := hT B  -- 𝓑(F ↔ G) = w
    -- Fallunterscheidung über die Werte von F und G ("cases h : …" merkt sich den Fall als h)
    cases hF : wert B F <;> cases hG : wert B G  -- 4 Fälle: Zeilen der Tabelle von ↔
    · rfl                              -- Fall 𝓑(F) = 𝓑(G) = f: fertig
    · rw [hF, hG] at hB                -- Fall 𝓑(F) = f, 𝓑(G) = w: dann wäre semAequiv f w = w …
      exact absurd hB (by decide)      -- … laut Tabelle ist das aber f: Widerspruch
                                       -- ("absurd": aus Widerspruch folgt alles; "decide" rechnet nach)
    · rw [hF, hG] at hB                -- Fall 𝓑(F) = w, 𝓑(G) = f: ebenso
      exact absurd hB (by decide)      -- Widerspruch
    · rfl                              -- Fall 𝓑(F) = 𝓑(G) = w: fertig

/-! #### Ersetzen von Teilformeln und Substitution

Das Skript definiert die Substitution `F[G/A]` erst nach dem Ersetzungssatz. Wir ziehen die
Definition vor, weil wir „`F` enthält `G` als Teilformel“ so ausdrücken: `F` entsteht aus einer
Schablone `K` mit einer Platzhalter-Variable `A`, also `F = K[G/A]` und `F' = K[H/A]`.
-/

/-- **Definition (Substitution).** `F.einsetzen G A` ist `F[G/A]`: alle Vorkommen der Variablen
`A` in `F` werden durch die Formel `G` ersetzt.

**Abweichung vom Skript:** Die Definition steht im Skript erst nach dem Ersetzungssatz; wir ziehen sie vor, weil wir damit „Teilformel ersetzen“ ausdrücken. `[DecidableEq V]` wird benötigt, damit Lean `X = A` entscheiden kann. -/
def einsetzen [DecidableEq V] : Formel V → Formel V → V → Formel V
  | wahr,       _, _ => wahr
  | falsch,     _, _ => falsch
  | var X,      G, A => if X = A then G else var X
  | neg F,      G, A => ¬ₛ (einsetzen F G A)
  | und F₁ F₂,    G, A => einsetzen F₁ G A ∧ₛ einsetzen F₂ G A
  | oder F₁ F₂,   G, A => einsetzen F₁ G A ∨ₛ einsetzen F₂ G A
  | xor F₁ F₂, G, A => einsetzen F₁ G A ⊕ₛ einsetzen F₂ G A
  | impl F₁ F₂,   G, A => einsetzen F₁ G A →ₛ einsetzen F₂ G A
  | aequiv F₁ F₂, G, A => einsetzen F₁ G A ↔ₛ einsetzen F₂ G A

/-- **Hilfssatz** (im Skript „offensichtlich“): `𝓑(F[H/A]) = 𝓑'(F)`, wobei
`𝓑'(X) = 𝓑(H)` für `X = A` und `𝓑'(X) = 𝓑(X)` sonst.

**Abweichung vom Skript:** Im Skript als „offensichtlich“ benutzt, hier per struktureller Induktion bewiesen. -/
theorem wert_einsetzen [DecidableEq V] (B : Belegung V) (H : Formel V) (A : V) (F : Formel V) :
    wert B (F.einsetzen H A) = wert (fun X => if X = A then wert B H else B X) F := by
  -- Strukturelle Induktion über den Aufbau von F ("induction F with" = ein Fall pro Bildungsregel;
  -- in den zusammengesetzten Fällen gibt es Induktionsannahmen ih für die Teilformeln)
  induction F with  -- strukturelle Induktion über den Aufbau von F (ein Fall pro Bildungsregel)
  | wahr => rfl    -- w bleibt w
  | falsch => rfl  -- f bleibt f
  | var X =>
    by_cases hX : X = A  -- Fall X = A oder X ≠ A ("by_cases" = Fallunterscheidung)
    · simp [einsetzen, wert, hX]  -- X = A: links steht 𝓑(H), rechts 𝓑'(A) = 𝓑(H) (Definitionen einsetzen)
    · simp [einsetzen, wert, hX]  -- X ≠ A: beide Seiten sind 𝓑(X)
  -- zusammengesetzte Formeln: Definitionen einsetzen und Induktionsannahmen verwenden
  | neg F ih => simp only [einsetzen, wert, ih]
  | und F G ihF ihG => simp only [einsetzen, wert, ihF, ihG]
  | oder F G ihF ihG => simp only [einsetzen, wert, ihF, ihG]
  | xor F G ihF ihG => simp only [einsetzen, wert, ihF, ihG]
  | impl F G ihF ihG => simp only [einsetzen, wert, ihF, ihG]
  | aequiv F G ihF ihG => simp only [einsetzen, wert, ihF, ihG]

/-- **Satz (Ersetzen von Teilformeln).** Enthält `F` die Teilformel `G` (an den Stellen der
Platzhalter-Variable `A` in der Schablone `K`) und gilt `G ≡ H`, so gilt `F ≡ F'`, wobei `F'` aus
`F` entsteht, indem `G` durch `H` ersetzt wird.

**Abweichung vom Skript:** „`F` enthält `G` als Teilformel“ wird über eine Schablone `K` mit Platzhalter-Variable `A` modelliert (`F = K[G/A]`, `F' = K[H/A]`; dabei werden *alle* Vorkommen von `A` ersetzt). Der Beweis nutzt den Hilfssatz `wert_einsetzen` statt der Wahrheitstabellen-Skizze des Skripts. -/
theorem ersetzung [DecidableEq V] (K G H : Formel V) (A : V) (hGH : G ≡ H) :
    K.einsetzen G A ≡ K.einsetzen H A := by
  intro B                                -- Sei B eine Belegung.
  rw [wert_einsetzen, wert_einsetzen]    -- Beide Seiten: 𝓑(G) bzw. 𝓑(H) wird als Wert für A benutzt.
  rw [hGH B]                             -- Da G ≡ H, ist 𝓑(G) = 𝓑(H) – damit sind beide Seiten gleich.

/-- **Satz (Substitution).** Wenn `F ≡ G`, dann gilt auch `F[H/A] ≡ G[H/A]`. -/
theorem substitution [DecidableEq V] (F G H : Formel V) (A : V) (hFG : F ≡ G) :
    F.einsetzen H A ≡ G.einsetzen H A := by
  intro B  -- Sei 𝓑 eine Belegung.
  -- Betrachte die Belegung 𝓑' mit 𝓑'(A) = 𝓑(H) und 𝓑'(X) = 𝓑(X) für X ≠ A.
  let B' : Belegung V := fun X => if X = A then wert B H else B X  -- ("let" = Abkürzung einführen)
  calc wert B (F.einsetzen H A)
      = wert B' F := wert_einsetzen B H A F            -- 𝓑(F[H/A]) = 𝓑'(F)
    _ = wert B' G := hFG B'                            -- da F ≡ G
    _ = wert B (G.einsetzen H A) := (wert_einsetzen B H A G).symm  -- 𝓑'(G) = 𝓑(G[H/A])

/-! Für die Umformungsketten brauchen wir den Ersetzungssatz in der folgenden handlichen Form:
Man darf in `¬F`, `F ∧ G`, … die Teilformeln durch äquivalente ersetzen. (Das sind Spezialfälle
des Ersetzungssatzes; wir beweisen sie direkt.) -/

/-- Ersetzen unter `¬`. -/
theorem kongruenz_neg {F F' : Formel V} (h : F ≡ F') : ¬ₛ F ≡ ¬ₛ F' := by
  intro B                 -- Sei B eine Belegung.
  simp only [wert, h B]   -- Semantik einsetzen und 𝓑(F) durch 𝓑(F') ersetzen

/-- Ersetzen unter `∧`. -/
theorem kongruenz_und {F F' G G' : Formel V} (hF : F ≡ F') (hG : G ≡ G') :
    F ∧ₛ G ≡ F' ∧ₛ G' := by
  intro B                         -- Sei B eine Belegung.
  simp only [wert, hF B, hG B]    -- Semantik einsetzen, 𝓑(F) = 𝓑(F') und 𝓑(G) = 𝓑(G') benutzen

/-- Ersetzen unter `∨`. -/
theorem kongruenz_oder {F F' G G' : Formel V} (hF : F ≡ F') (hG : G ≡ G') :
    F ∨ₛ G ≡ F' ∨ₛ G' := by
  intro B                         -- Sei B eine Belegung.
  simp only [wert, hF B, hG B]    -- wie oben

/-- Ersetzen unter `⊕`. -/
theorem kongruenz_xor {F F' G G' : Formel V} (hF : F ≡ F') (hG : G ≡ G') :
    F ⊕ₛ G ≡ F' ⊕ₛ G' := by
  intro B                         -- Sei B eine Belegung.
  simp only [wert, hF B, hG B]    -- wie oben

/-- Ersetzen unter `→`. -/
theorem kongruenz_impl {F F' G G' : Formel V} (hF : F ≡ F') (hG : G ≡ G') :
    F →ₛ G ≡ F' →ₛ G' := by
  intro B                         -- Sei B eine Belegung.
  simp only [wert, hF B, hG B]    -- wie oben

/-- Ersetzen unter `↔`. -/
theorem kongruenz_aequiv {F F' G G' : Formel V} (hF : F ≡ F') (hG : G ≡ G') :
    F ↔ₛ G ≡ F' ↔ₛ G' := by
  intro B                         -- Sei B eine Belegung.
  simp only [wert, hF B, hG B]    -- wie oben

/-! ### 2.2.3 Rechengesetze

Wie im Skript genügt es (wegen des Substitutionssatzes), die Teilformeln `F`, `G`, `H` wie
Variablen zu behandeln: Wir gehen in der Wahrheitstabelle alle Kombinationen der Werte
`𝓑(F)`, `𝓑(G)`, `𝓑(H)` durch. Jeder Beweis hat daher dieselbe Form:
`intro B` (Belegung wählen), `simp only [wert]` (Semantik einsetzen),
`cases … <;> rfl` (alle Zeilen der Tabelle nachrechnen).
-/

/-- **Satz von de Morgan**, erstes Gesetz: `¬(F ∧ G) ≡ ¬F ∨ ¬G`.

**Abweichung vom Skript:** Statt den Substitutionssatz explizit zu zitieren, unterscheiden wir direkt alle Fälle für die Werte `𝓑(F)`, `𝓑(G)` – das ist genau die Wahrheitstabelle mit `F`, `G` als „Variablen“. -/
theorem deMorgan_und (F G : Formel V) : ¬ₛ (F ∧ₛ G) ≡ ¬ₛ F ∨ₛ ¬ₛ G := by
  intro B             -- Sei B eine Belegung.
  simp only [wert]    -- Semantik einsetzen
  cases wert B F <;> cases wert B G <;> rfl  -- 4 Zeilen: Spalten 4 und 7 der Tabelle stimmen überein

/-- **Satz von de Morgan**, zweites Gesetz: `¬(F ∨ G) ≡ ¬F ∧ ¬G`. -/
theorem deMorgan_oder (F G : Formel V) : ¬ₛ (F ∨ₛ G) ≡ ¬ₛ F ∧ₛ ¬ₛ G := by
  intro B             -- Sei B eine Belegung.
  simp only [wert]    -- Semantik einsetzen
  cases wert B F <;> cases wert B G <;> rfl  -- Wahrheitstabelle (Übungsaufgabe im Skript)

/-- **Rechengesetze:** Kommutativgesetz für `∧`: `F ∧ G ≡ G ∧ F`. -/
theorem kommutativ_und (F G : Formel V) : F ∧ₛ G ≡ G ∧ₛ F := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> cases wert B G <;> rfl  -- Wahrheitstabelle

/-- **Rechengesetze:** Kommutativgesetz für `∨`: `F ∨ G ≡ G ∨ F`. -/
theorem kommutativ_oder (F G : Formel V) : F ∨ₛ G ≡ G ∨ₛ F := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> cases wert B G <;> rfl  -- Wahrheitstabelle

/-- **Rechengesetze:** Assoziativgesetz für `∧`: `(F ∧ G) ∧ H ≡ F ∧ (G ∧ H)`. -/
theorem assoziativ_und (F G H : Formel V) : (F ∧ₛ G) ∧ₛ H ≡ F ∧ₛ (G ∧ₛ H) := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> cases wert B G <;> cases wert B H <;> rfl  -- Wahrheitstabelle, 8 Zeilen

/-- **Rechengesetze:** Assoziativgesetz für `∨`: `(F ∨ G) ∨ H ≡ F ∨ (G ∨ H)`. -/
theorem assoziativ_oder (F G H : Formel V) : (F ∨ₛ G) ∨ₛ H ≡ F ∨ₛ (G ∨ₛ H) := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> cases wert B G <;> cases wert B H <;> rfl  -- Wahrheitstabelle, 8 Zeilen

/-- **Rechengesetze:** Distributivgesetz `F ∨ (G ∧ H) ≡ (F ∨ G) ∧ (F ∨ H)`
(im Skript exemplarisch per Wahrheitstabelle bewiesen). -/
theorem distributiv_oder_und (F G H : Formel V) :
    F ∨ₛ (G ∧ₛ H) ≡ (F ∨ₛ G) ∧ₛ (F ∨ₛ H) := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> cases wert B G <;> cases wert B H <;> rfl  -- 5. und letzte Spalte gleich

/-- **Rechengesetze:** Distributivgesetz `F ∧ (G ∨ H) ≡ (F ∧ G) ∨ (F ∧ H)`. -/
theorem distributiv_und_oder (F G H : Formel V) :
    F ∧ₛ (G ∨ₛ H) ≡ (F ∧ₛ G) ∨ₛ (F ∧ₛ H) := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> cases wert B G <;> cases wert B H <;> rfl  -- Wahrheitstabelle

/-- **Rechengesetze:** neutrales Element für `∧`: `F ∧ w ≡ F`. -/
theorem neutral_und (F : Formel V) : F ∧ₛ wahr ≡ F := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> rfl                     -- Wahrheitstabelle

/-- **Rechengesetze:** neutrales Element für `∨`: `F ∨ f ≡ F`. -/
theorem neutral_oder (F : Formel V) : F ∨ₛ falsch ≡ F := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> rfl                     -- Wahrheitstabelle

/-- **Rechengesetze:** Komplement für `∧`: `F ∧ ¬F ≡ f`. -/
theorem komplement_und (F : Formel V) : F ∧ₛ ¬ₛ F ≡ falsch := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> rfl                     -- Wahrheitstabelle

/-- **Rechengesetze:** Komplement für `∨`: `F ∨ ¬F ≡ w`. -/
theorem komplement_oder (F : Formel V) : F ∨ₛ ¬ₛ F ≡ wahr := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> rfl                     -- Wahrheitstabelle

/-- **Aufgabe:** `⊕` ist kommutativ.

**Abweichung vom Skript:** Im Skript eine Übungsaufgabe, hier per Wahrheitstabelle gelöst. -/
theorem kommutativ_xor (F G : Formel V) : F ⊕ₛ G ≡ G ⊕ₛ F := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> cases wert B G <;> rfl  -- Wahrheitstabelle

/-- **Aufgabe:** `⊕` ist assoziativ.

**Abweichung vom Skript:** Im Skript eine Übungsaufgabe, hier per Wahrheitstabelle gelöst. -/
theorem assoziativ_xor (F G H : Formel V) : (F ⊕ₛ G) ⊕ₛ H ≡ F ⊕ₛ (G ⊕ₛ H) := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> cases wert B G <;> cases wert B H <;> rfl  -- Wahrheitstabelle

/-! ### 2.2.4 Dualität und weitere Rechengesetze -/

/-- **Satz (weitere Gesetze):** Involutionsgesetz `¬(¬F) ≡ F` (per Wahrheitstabelle). -/
theorem involution (F : Formel V) : ¬ₛ (¬ₛ F) ≡ F := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> rfl                     -- Wahrheitstabelle

/-- **Satz (weitere Gesetze):** Extremalgesetz `F ∨ w ≡ w` (per Wahrheitstabelle). -/
theorem extremal_oder (F : Formel V) : F ∨ₛ wahr ≡ wahr := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> rfl                     -- Wahrheitstabelle

/-- **Satz (weitere Gesetze):** Extremalgesetz `F ∧ f ≡ f` (per Wahrheitstabelle). -/
theorem extremal_und (F : Formel V) : F ∧ₛ falsch ≡ falsch := by
  intro B; simp only [wert]                  -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> rfl                     -- Wahrheitstabelle

/-- **Satz (weitere Gesetze):** erstes Absorptionsgesetz `F ∧ (F ∨ G) ≡ F` –
bewiesen wie im Skript durch Umformen mit den Rechengesetzen. -/
theorem absorption_und (F G : Formel V) : F ∧ₛ (F ∨ₛ G) ≡ F := by
  -- "calc" schreibt die Umformungskette wie im Skript; hinter ":=" steht die Begründung.
  -- (Aequivalent.refl _ heißt: dieser Teil bleibt unverändert.)
  calc F ∧ₛ (F ∨ₛ G)
      ≡ (F ∨ₛ falsch) ∧ₛ (F ∨ₛ G) :=
        kongruenz_und (neutral_oder F).symm (Aequivalent.refl _)  -- Existenz neutraler Elemente
    _ ≡ F ∨ₛ (falsch ∧ₛ G) := (distributiv_oder_und F falsch G).symm  -- Distributivgesetz
    _ ≡ F ∨ₛ (G ∧ₛ falsch) :=
        kongruenz_oder (Aequivalent.refl _) (kommutativ_und falsch G)  -- Kommutativgesetz
    _ ≡ F ∨ₛ falsch := kongruenz_oder (Aequivalent.refl _) (extremal_und G)  -- Extremalgesetz
    _ ≡ F := neutral_oder F                                              -- neutrale Elemente

/-- **Satz (weitere Gesetze):** zweites Absorptionsgesetz `F ∨ (F ∧ G) ≡ F` –
die *duale* Umformungskette (`∧`↔`∨`, `w`↔`f` vertauscht).

**Abweichung vom Skript:** Das Skript beruft sich auf Dualität; Lean kennt kein Dualitätsprinzip, daher ist die duale Umformungskette explizit ausgeschrieben. -/
theorem absorption_oder (F G : Formel V) : F ∨ₛ (F ∧ₛ G) ≡ F := by
  calc F ∨ₛ (F ∧ₛ G)
      ≡ (F ∧ₛ wahr) ∨ₛ (F ∧ₛ G) :=
        kongruenz_oder (neutral_und F).symm (Aequivalent.refl _)  -- Existenz neutraler Elemente
    _ ≡ F ∧ₛ (wahr ∨ₛ G) := (distributiv_und_oder F wahr G).symm  -- Distributivgesetz
    _ ≡ F ∧ₛ (G ∨ₛ wahr) :=
        kongruenz_und (Aequivalent.refl _) (kommutativ_oder wahr G)  -- Kommutativgesetz
    _ ≡ F ∧ₛ wahr := kongruenz_und (Aequivalent.refl _) (extremal_oder G)  -- Extremalgesetz
    _ ≡ F := neutral_und F                                            -- neutrale Elemente

/-- **Satz (weitere Gesetze):** erstes Idempotenzgesetz `F ∨ F ≡ F`. -/
theorem idempotenz_oder (F : Formel V) : F ∨ₛ F ≡ F := by
  calc F ∨ₛ F
      ≡ F ∨ₛ (F ∧ₛ wahr) :=
        kongruenz_oder (Aequivalent.refl _) (neutral_und F).symm  -- Existenz neutraler Elemente
    _ ≡ F := absorption_oder F wahr                               -- Absorptionsgesetz

/-- **Satz (weitere Gesetze):** zweites Idempotenzgesetz `F ∧ F ≡ F` (dual zum ersten).

**Abweichung vom Skript:** Das Skript folgert dies per Dualität; hier ist die duale Kette (mit dem ersten Absorptionsgesetz) explizit ausgeschrieben. -/
theorem idempotenz_und (F : Formel V) : F ∧ₛ F ≡ F := by
  calc F ∧ₛ F
      ≡ F ∧ₛ (F ∨ₛ falsch) :=
        kongruenz_und (Aequivalent.refl _) (neutral_oder F).symm  -- Existenz neutraler Elemente
    _ ≡ F := absorption_und F falsch                              -- Absorptionsgesetz

/-- Beispiel: Vereinfachen von `¬(A ∨ ¬B) ∨ (A ∧ B)` zu `B` mit den Rechengesetzen.

**Abweichung vom Skript:** verallgemeinert: `A`, `B` sind beliebige Formeln statt Variablen. -/
example (A B : Formel V) : ¬ₛ (A ∨ₛ ¬ₛ B) ∨ₛ (A ∧ₛ B) ≡ B := by
  calc ¬ₛ (A ∨ₛ ¬ₛ B) ∨ₛ (A ∧ₛ B)
      ≡ (¬ₛ A ∧ₛ ¬ₛ ¬ₛ B) ∨ₛ (A ∧ₛ B) :=
        kongruenz_oder (deMorgan_oder A (¬ₛ B)) (Aequivalent.refl _)  -- De Morgansches Gesetz
    _ ≡ (¬ₛ A ∧ₛ B) ∨ₛ (A ∧ₛ B) :=
        kongruenz_oder (kongruenz_und (Aequivalent.refl _) (involution B))
          (Aequivalent.refl _)                                         -- Involutionsgesetz
    _ ≡ (B ∧ₛ ¬ₛ A) ∨ₛ (B ∧ₛ A) :=
        kongruenz_oder (kommutativ_und _ _) (kommutativ_und _ _)       -- Kommutativgesetz, 2 Mal
    _ ≡ B ∧ₛ (¬ₛ A ∨ₛ A) := (distributiv_und_oder B (¬ₛ A) A).symm     -- Distributivgesetz
    _ ≡ B ∧ₛ (A ∨ₛ ¬ₛ A) :=
        kongruenz_und (Aequivalent.refl _) (kommutativ_oder _ _)       -- Kommutativgesetz
    _ ≡ B ∧ₛ wahr := kongruenz_und (Aequivalent.refl _) (komplement_oder A)  -- Komplement
    _ ≡ B := neutral_und B                                             -- neutrale Elemente

/-! ## 2.3 Boolesche Funktionen und vollständige Mengen von Junktoren -/

/-! ### 2.3.1 Boolesche Funktionen

Eine `n`-stellige Boolesche Funktion ist eine Funktion `h : (Fin n → Bool) → Bool`
(eine Eingabe ist eine Zeile `b₁, …, bₙ` der Wahrheitstabelle; `Fin n` = `{0, …, n-1}`
nummeriert die Variablen `A₁, …, Aₙ`, Lean zählt ab 0).
Zuerst zwei Hilfsbegriffe für „lange“ Konjunktionen und Disjunktionen.
-/

/-- Lange Konjunktion `F₁ ∧ ⋯ ∧ Fₖ` einer Liste von Formeln (leere Liste: `w`). -/
def grossesUnd : List (Formel V) → Formel V
  | [] => wahr
  | F :: Fs => F ∧ₛ grossesUnd Fs

/-- Lange Disjunktion `F₁ ∨ ⋯ ∨ Fₖ` einer Liste von Formeln (leere Liste: `f`). -/
def grossesOder : List (Formel V) → Formel V
  | [] => falsch
  | F :: Fs => F ∨ₛ grossesOder Fs

/-- Tabelle von `∧`: `a ∧ b` ist genau dann `w`, wenn beide `w` sind. -/
theorem semUnd_eq_true (a b : Bool) : semUnd a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide  -- alle 4 Zeilen der Tabelle nachprüfen ("decide" rechnet nach)

/-- Tabelle von `∨`: `a ∨ b` ist genau dann `w`, wenn mindestens eins `w` ist. -/
theorem semOder_eq_true (a b : Bool) : semOder a b = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide  -- alle 4 Zeilen der Tabelle nachprüfen

/-- Eine lange Konjunktion ist genau dann wahr, wenn alle Glieder wahr sind. -/
theorem wert_grossesUnd (B : Belegung V) (Fs : List (Formel V)) :
    wert B (grossesUnd Fs) = true ↔ ∀ F ∈ Fs, wert B F = true := by
  induction Fs with   -- Induktion über die Liste
  | nil => simp [grossesUnd, wert]  -- leere Konjunktion: w, und "für alle F ∈ []" gilt trivial
  | cons F Fs ih =>
    -- Induktionsschritt: 𝓑(F ∧ ⋯) = w ⟺ 𝓑(F) = w und der Rest ist w (Induktionsannahme ih)
    simp only [grossesUnd, wert, semUnd_eq_true, ih, List.mem_cons, forall_eq_or_imp]  -- Definitionen + ih einsetzen

/-- Eine lange Disjunktion ist genau dann wahr, wenn mindestens ein Glied wahr ist. -/
theorem wert_grossesOder (B : Belegung V) (Fs : List (Formel V)) :
    wert B (grossesOder Fs) = true ↔ ∃ F ∈ Fs, wert B F = true := by
  induction Fs with   -- Induktion über die Liste
  | nil => simp [grossesOder, wert]  -- leere Disjunktion: f, und es gibt kein F ∈ []
  | cons F Fs ih =>
    -- Induktionsschritt: 𝓑(F ∨ ⋯) = w ⟺ 𝓑(F) = w oder der Rest ist w (Induktionsannahme ih)
    simp only [grossesOder, wert, semOder_eq_true, ih, List.mem_cons, exists_eq_or_imp]  -- Definitionen + ih einsetzen

/-- Das Literal `𝓛(Aᵢ)` zur Zeile `b`: `Aᵢ`, falls `bᵢ = w`, und `¬Aᵢ`, falls `bᵢ = f`. -/
def literal {n : ℕ} (b : Fin n → Bool) (i : Fin n) : Formel (Fin n) :=
  if b i then var i else ¬ₛ var i

/-- `𝓑(𝓛(Aᵢ)) = w` genau dann, wenn `𝓑(Aᵢ) = bᵢ`. -/
theorem wert_literal {n : ℕ} (B : Belegung (Fin n)) (b : Fin n → Bool) (i : Fin n) :
    wert B (literal b i) = true ↔ B i = b i := by
  -- Wahrheitstabelle über die Werte bᵢ und 𝓑(Aᵢ) (4 Fälle), dann Definitionen einsetzen
  cases hb : b i <;> cases hB : B i <;> simp [literal, hb, hB, wert, semNeg]  -- 4 Fälle nachrechnen

/-- Die Teilformel `F_k = 𝓛(A₁) ∧ ⋯ ∧ 𝓛(Aₙ)` zur Tabellenzeile `b`.
(`List.finRange n` ist die Liste `[0, 1, …, n-1]` der Variablennummern.) -/
def zeilenformel {n : ℕ} (b : Fin n → Bool) : Formel (Fin n) :=
  grossesUnd ((List.finRange n).map (literal b))

/-- `F_k` ist genau für die Belegung der Zeile `b` wahr (und für keine andere). -/
theorem wert_zeilenformel {n : ℕ} (B : Belegung (Fin n)) (b : Fin n → Bool) :
    wert B (zeilenformel b) = true ↔ B = b := by
  rw [zeilenformel, wert_grossesUnd]  -- lange Konjunktion: alle Literale müssen wahr sein
  constructor  -- zwei Richtungen einzeln zeigen
  · -- "⇒": alle Literale wahr ⟹ 𝓑(Aᵢ) = bᵢ für jedes i
    intro halle  -- Annahme: alle Literale sind wahr
    funext i  -- zwei Funktionen sind gleich, wenn sie an jeder Stelle i gleich sind ("funext")
    -- Das Literal 𝓛(Aᵢ) kommt in der Liste vor, also ist es wahr; daraus 𝓑(Aᵢ) = bᵢ.
    exact (wert_literal B b i).1 (halle _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))  -- 𝓛(Aᵢ) liegt in der Liste
  · -- "⇐": ist 𝓑 = b, so ist jedes Literal wahr
    intro hBb F hF  -- Annahme 𝓑 = b; sei F ein Glied der Konjunktion
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hF  -- F ist eines der Literale 𝓛(Aᵢ) ("obtain" packt ∃ aus)
    exact (wert_literal B b i).2 (by rw [hBb])  -- 𝓑(Aᵢ) = bᵢ wegen 𝓑 = b

/-- Die im Beweis konstruierte Formel: Disjunktion aller `F_k` über die Zeilen `b` mit `h(b) = w`
(gibt es keine solche Zeile, so ist das `f`). Das ist die **disjunktive Normalform** von `h`.

**Abweichung vom Skript:** Die Zeilen der Wahrheitstabelle werden über Mathlibs `Finset.univ` (alle Funktionen `Fin n → Bool`) aufgezählt; daher `noncomputable`. Variablen sind `Fin n`, also `A₀, …, Aₙ₋₁` (Lean zählt ab 0). -/
noncomputable def dnf {n : ℕ} (h : (Fin n → Bool) → Bool) : Formel (Fin n) :=
  grossesOder ((((Finset.univ : Finset (Fin n → Bool)).toList).filter (fun b => h b)).map zeilenformel)

/-- **Satz.** Für jede Boolesche Funktion `h` gibt es eine aussagenlogische Formel, welche `h`
berechnet – nämlich die disjunktive Normalform `dnf h`.
(Der Sonderfall `n = 0` aus dem Skript ist hier mit abgedeckt.)

**Abweichung vom Skript:** Eine Boolesche Funktion ist `h : (Fin n → Bool) → Bool` (Eingabe = Tabellenzeile), Variablennummerierung ab 0. Das Skript gibt nur eine Beweisskizze; hier ist der Beweis vollständig, und der Sonderfall `n = 0` muss nicht getrennt behandelt werden. -/
theorem dnf_berechnet {n : ℕ} (h : (Fin n → Bool) → Bool) (B : Belegung (Fin n)) :
    wert B (dnf h) = h B := by
  cases hB : h B  -- Fallunterscheidung: h(b₁,…,bₙ) = f oder = w
  · -- Fall h(𝓑) = f: jede Teilformel F_k ist falsch, also auch die Disjunktion.
    rw [Bool.eq_false_iff]          -- zu zeigen: 𝓑(F) ≠ w
    intro hwahr                     -- Annahme (für Widerspruch): 𝓑(F) = w
    rw [dnf, wert_grossesOder] at hwahr  -- dann ist ein F_k wahr
    obtain ⟨F, hF, hFwahr⟩ := hwahr       -- dieses F_k heiße F
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hF  -- F = F_k zur Zeile b mit h(b) = w
    have hBb : B = b := (wert_zeilenformel B b).1 hFwahr  -- F_k wahr ⟹ 𝓑 ist genau die Zeile b
    have hhb : h b = true := (List.mem_filter.1 hb).2     -- Zeile b wurde ausgewählt: h(b) = w
    rw [← hBb, hB] at hhb           -- also h(𝓑) = w, aber h(𝓑) = f
    exact absurd hhb (by decide)    -- Widerspruch f ≠ w
  · -- Fall h(𝓑) = w: die Zeile 𝓑 selbst liefert eine wahre Teilformel F_k.
    rw [dnf, wert_grossesOder]      -- zu zeigen: ein Glied der Disjunktion ist wahr
    -- Wähle F_k := zeilenformel B; sie gehört zur Liste, da h(𝓑) = w.
    refine ⟨zeilenformel B, List.mem_map.2 ⟨B, ?_, rfl⟩, (wert_zeilenformel B B).2 rfl⟩  -- F_k zur Zeile 𝓑 ist wahr
    -- ("refine" = wie exact, aber mit Lücken ?_, die danach gezeigt werden)
    exact List.mem_filter.2 ⟨Finset.mem_toList.2 (Finset.mem_univ B), hB⟩  -- 𝓑 ist eine Zeile mit h(𝓑) = w

/-! ### 2.3.2 Vollständige Mengen an Junktoren -/

/-- `F → G ≡ ¬F ∨ G` haben wir oben als `impl_aequiv` gezeigt. Weiter: `w ≡ A ∨ ¬A`. -/
theorem wahr_aequiv (A : Formel V) : wahr ≡ A ∨ₛ ¬ₛ A := by
  intro B; simp only [wert]       -- Belegung wählen, Semantik einsetzen
  cases wert B A <;> rfl          -- Wahrheitstabelle

/-- `f ≡ A ∧ ¬A`. -/
theorem falsch_aequiv (A : Formel V) : falsch ≡ A ∧ₛ ¬ₛ A := by
  intro B; simp only [wert]       -- Belegung wählen, Semantik einsetzen
  cases wert B A <;> rfl          -- Wahrheitstabelle

/-- `F ↔ G ≡ (F → G) ∧ (G → F)`. -/
theorem aequiv_aequiv (F G : Formel V) : F ↔ₛ G ≡ (F →ₛ G) ∧ₛ (G →ₛ F) := by
  intro B; simp only [wert]       -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> cases wert B G <;> rfl  -- Wahrheitstabelle

/-- `F ⊕ G ≡ (F ∨ G) ∧ ¬(F ∧ G)`. -/
theorem xor_aequiv (F G : Formel V) : F ⊕ₛ G ≡ (F ∨ₛ G) ∧ₛ ¬ₛ (F ∧ₛ G) := by
  intro B; simp only [wert]       -- Belegung wählen, Semantik einsetzen
  cases wert B F <;> cases wert B G <;> rfl  -- Wahrheitstabelle

/-- Die Formel benutzt nur die Junktoren `¬`, `∧`, `∨`. -/
def nurNegUndOder : Formel V → Prop
  | var _    => True
  | neg F    => nurNegUndOder F
  | und F G  => nurNegUndOder F ∧ nurNegUndOder G
  | oder F G => nurNegUndOder F ∧ nurNegUndOder G
  | _        => False

/-- **`{¬, ∧, ∨}` ist vollständig:** Zu jeder Formel gibt es eine logisch äquivalente Formel,
die nur `¬`, `∧`, `∨` benutzt. (Wir brauchen mindestens eine Variable `A`, um `w` und `f`
auszudrücken; `[Inhabited V]` liefert eine solche Variable `default`.)

**Abweichung vom Skript:** Zusätzliche Voraussetzung `[Inhabited V]` (es gibt mindestens eine Variable), weil `w ≡ A ∨ ¬A` eine Variable `A` braucht – im Skript stillschweigend. „Nur Junktoren aus `M` benutzen“ ist als Prädikat `nurNegUndOder` formalisiert. Das Skript nennt nur die Äquivalenzen; hier wird die Vollständigkeit per Induktion über die Formel bewiesen. -/
theorem vollstaendig_neg_und_oder [Inhabited V] (F : Formel V) :
    ∃ G, nurNegUndOder G ∧ F ≡ G := by
  -- Induktion über den Aufbau von F: jeden Junktor durch ¬, ∧, ∨ ausdrücken
  induction F with  -- strukturelle Induktion über den Aufbau von F (ein Fall pro Bildungsregel)
  | wahr =>      -- w ≡ A ∨ ¬A
    exact ⟨var default ∨ₛ ¬ₛ var default, ⟨trivial, trivial⟩, wahr_aequiv _⟩  -- G := A ∨ ¬A
    -- (⟨G, h₁, h₂⟩ beweist "∃ G, … ∧ …": Zeuge G und die beiden Teilbeweise)
  | falsch =>    -- f ≡ A ∧ ¬A
    exact ⟨var default ∧ₛ ¬ₛ var default, ⟨trivial, trivial⟩, falsch_aequiv _⟩  -- G := A ∧ ¬A
  | var A =>     -- Variablen bleiben unverändert
    exact ⟨var A, trivial, Aequivalent.refl _⟩  -- G := A
  | neg F ih =>
    obtain ⟨G, hG, hFG⟩ := ih   -- Induktionsannahme: F ≡ G mit G aus ¬, ∧, ∨
    exact ⟨¬ₛ G, hG, kongruenz_neg hFG⟩  -- dann ¬F ≡ ¬G
  | und F₁ F₂ ih₁ ih₂ =>
    obtain ⟨G₁, hG₁, h₁⟩ := ih₁  -- Induktionsannahmen für beide Teilformeln
    obtain ⟨G₂, hG₂, h₂⟩ := ih₂  -- Induktionsannahme: F₂ ≡ G₂ mit G₂ aus ¬, ∧, ∨
    exact ⟨G₁ ∧ₛ G₂, ⟨hG₁, hG₂⟩, kongruenz_und h₁ h₂⟩  -- F₁ ∧ F₂ ≡ G₁ ∧ G₂
  | oder F₁ F₂ ih₁ ih₂ =>
    obtain ⟨G₁, hG₁, h₁⟩ := ih₁  -- Induktionsannahme: F₁ ≡ G₁ mit G₁ aus ¬, ∧, ∨
    obtain ⟨G₂, hG₂, h₂⟩ := ih₂  -- Induktionsannahme: F₂ ≡ G₂ mit G₂ aus ¬, ∧, ∨
    exact ⟨G₁ ∨ₛ G₂, ⟨hG₁, hG₂⟩, kongruenz_oder h₁ h₂⟩  -- F₁ ∨ F₂ ≡ G₁ ∨ G₂
  | xor F₁ F₂ ih₁ ih₂ =>     -- F ⊕ G ≡ (F ∨ G) ∧ ¬(F ∧ G)
    obtain ⟨G₁, hG₁, h₁⟩ := ih₁  -- Induktionsannahme: F₁ ≡ G₁ mit G₁ aus ¬, ∧, ∨
    obtain ⟨G₂, hG₂, h₂⟩ := ih₂  -- Induktionsannahme: F₂ ≡ G₂ mit G₂ aus ¬, ∧, ∨
    refine ⟨(G₁ ∨ₛ G₂) ∧ₛ ¬ₛ (G₁ ∧ₛ G₂), ⟨⟨hG₁, hG₂⟩, ⟨hG₁, hG₂⟩⟩, ?_⟩  -- Kandidat; ≡ bleibt zu zeigen
    calc F₁ ⊕ₛ F₂ ≡ G₁ ⊕ₛ G₂ := kongruenz_xor h₁ h₂        -- Induktionsannahmen einsetzen
      _ ≡ (G₁ ∨ₛ G₂) ∧ₛ ¬ₛ (G₁ ∧ₛ G₂) := xor_aequiv G₁ G₂   -- ⊕ ausdrücken
  | impl F₁ F₂ ih₁ ih₂ =>       -- F → G ≡ ¬F ∨ G
    obtain ⟨G₁, hG₁, h₁⟩ := ih₁  -- Induktionsannahme: F₁ ≡ G₁ mit G₁ aus ¬, ∧, ∨
    obtain ⟨G₂, hG₂, h₂⟩ := ih₂  -- Induktionsannahme: F₂ ≡ G₂ mit G₂ aus ¬, ∧, ∨
    refine ⟨¬ₛ G₁ ∨ₛ G₂, ⟨hG₁, hG₂⟩, ?_⟩  -- Kandidat; ≡ bleibt zu zeigen
    calc F₁ →ₛ F₂ ≡ G₁ →ₛ G₂ := kongruenz_impl h₁ h₂          -- Induktionsannahmen einsetzen
      _ ≡ ¬ₛ G₁ ∨ₛ G₂ := impl_aequiv G₁ G₂                     -- → ausdrücken
  | aequiv F₁ F₂ ih₁ ih₂ =>     -- F ↔ G ≡ (F → G) ∧ (G → F) ≡ (¬F ∨ G) ∧ (¬G ∨ F)
    obtain ⟨G₁, hG₁, h₁⟩ := ih₁  -- Induktionsannahme: F₁ ≡ G₁ mit G₁ aus ¬, ∧, ∨
    obtain ⟨G₂, hG₂, h₂⟩ := ih₂  -- Induktionsannahme: F₂ ≡ G₂ mit G₂ aus ¬, ∧, ∨
    refine ⟨(¬ₛ G₁ ∨ₛ G₂) ∧ₛ (¬ₛ G₂ ∨ₛ G₁), ⟨⟨hG₁, hG₂⟩, ⟨hG₂, hG₁⟩⟩, ?_⟩  -- Kandidat; ≡ bleibt zu zeigen
    calc F₁ ↔ₛ F₂ ≡ G₁ ↔ₛ G₂ := kongruenz_aequiv h₁ h₂        -- Induktionsannahmen einsetzen
      _ ≡ (G₁ →ₛ G₂) ∧ₛ (G₂ →ₛ G₁) := aequiv_aequiv G₁ G₂      -- ↔ ausdrücken
      _ ≡ (¬ₛ G₁ ∨ₛ G₂) ∧ₛ (¬ₛ G₂ ∨ₛ G₁) :=
          kongruenz_und (impl_aequiv G₁ G₂) (impl_aequiv G₂ G₁)  -- → ausdrücken

/-- Beispiel: `F ∧ G ≡ ¬(¬F ∨ ¬G)` (mit De Morgan und Involutionsgesetz). -/
theorem und_durch_neg_oder (F G : Formel V) : F ∧ₛ G ≡ ¬ₛ (¬ₛ F ∨ₛ ¬ₛ G) := by
  calc F ∧ₛ G
      ≡ ¬ₛ ¬ₛ F ∧ₛ ¬ₛ ¬ₛ G := kongruenz_und (involution F).symm (involution G).symm  -- Involution
    _ ≡ ¬ₛ (¬ₛ F ∨ₛ ¬ₛ G) := (deMorgan_oder (¬ₛ F) (¬ₛ G)).symm                   -- De Morgan

/-- Beispiel (dual): `F ∨ G ≡ ¬(¬F ∧ ¬G)`. -/
theorem oder_durch_neg_und (F G : Formel V) : F ∨ₛ G ≡ ¬ₛ (¬ₛ F ∧ₛ ¬ₛ G) := by
  calc F ∨ₛ G
      ≡ ¬ₛ ¬ₛ F ∨ₛ ¬ₛ ¬ₛ G := kongruenz_oder (involution F).symm (involution G).symm  -- Involution
    _ ≡ ¬ₛ (¬ₛ F ∧ₛ ¬ₛ G) := (deMorgan_und (¬ₛ F) (¬ₛ G)).symm                     -- De Morgan

/-- Die Formel benutzt nur die Junktoren `¬`, `∨`. -/
def nurNegOder : Formel V → Prop
  | var _    => True
  | neg F    => nurNegOder F
  | oder F G => nurNegOder F ∧ nurNegOder G
  | _        => False

/-- Die Formel benutzt nur die Junktoren `¬`, `∧`. -/
def nurNegUnd : Formel V → Prop
  | var _    => True
  | neg F    => nurNegUnd F
  | und F G  => nurNegUnd F ∧ nurNegUnd G
  | _        => False

/-- **Beispiel: `{¬, ∨}` ist vollständig.** Es genügt, `∧` durch `¬`, `∨` auszudrücken:
Wir übersetzen eine `{¬, ∧, ∨}`-Formel (die es nach `vollstaendig_neg_und_oder` gibt).

**Abweichung vom Skript:** Im Skript ein Beispiel mit Begründung, hier ein vollständig bewiesener Satz; wie oben mit `[Inhabited V]`. -/
theorem vollstaendig_neg_oder [Inhabited V] (F : Formel V) : ∃ G, nurNegOder G ∧ F ≡ G := by
  -- Schritt 1: Übersetze eine {¬, ∧, ∨}-Formel in eine {¬, ∨}-Formel (Induktion über G).
  have uebersetze : ∀ G : Formel V, nurNegUndOder G → ∃ G', nurNegOder G' ∧ G ≡ G' := by  -- Zwischenbehauptung
    intro G  -- Sei G eine Formel.
    induction G with  -- Induktion über den Aufbau von G
    | var A => intro _; exact ⟨var A, trivial, Aequivalent.refl _⟩  -- Variable bleibt
    | neg G ih =>
      intro hG                               -- G benutzt nur ¬, ∧, ∨
      obtain ⟨G', hG', h⟩ := ih hG           -- Induktionsannahme
      exact ⟨¬ₛ G', hG', kongruenz_neg h⟩  -- ¬G ≡ ¬G'
    | und G₁ G₂ ih₁ ih₂ =>
      intro hG  -- G benutzt nur ¬, ∧, ∨
      obtain ⟨G₁', hG₁', h₁⟩ := ih₁ hG.1     -- hG.1, hG.2: die beiden Teile von hG (∧)
      obtain ⟨G₂', hG₂', h₂⟩ := ih₂ hG.2  -- Induktionsannahme rechts (hG.2 = rechter Teil von hG)
      refine ⟨¬ₛ (¬ₛ G₁' ∨ₛ ¬ₛ G₂'), ⟨hG₁', hG₂'⟩, ?_⟩  -- Kandidat ¬(¬G₁' ∨ ¬G₂')
      calc G₁ ∧ₛ G₂ ≡ G₁' ∧ₛ G₂' := kongruenz_und h₁ h₂    -- Induktionsannahmen
        _ ≡ ¬ₛ (¬ₛ G₁' ∨ₛ ¬ₛ G₂') := und_durch_neg_oder G₁' G₂'  -- ∧ ausdrücken
    | oder G₁ G₂ ih₁ ih₂ =>
      intro hG  -- G benutzt nur ¬, ∧, ∨
      obtain ⟨G₁', hG₁', h₁⟩ := ih₁ hG.1  -- Induktionsannahme links (hG.1 = linker Teil von hG)
      obtain ⟨G₂', hG₂', h₂⟩ := ih₂ hG.2  -- Induktionsannahme rechts (hG.2 = rechter Teil von hG)
      exact ⟨G₁' ∨ₛ G₂', ⟨hG₁', hG₂'⟩, kongruenz_oder h₁ h₂⟩  -- ∨ bleibt
    -- alle anderen Junktoren kommen in G nicht vor (Annahme ist `False`)
    | wahr => intro hG; exact hG.elim
    | falsch => intro hG; exact hG.elim
    | xor _ _ _ _ => intro hG; exact hG.elim
    | impl _ _ _ _ => intro hG; exact hG.elim
    | aequiv _ _ _ _ => intro hG; exact hG.elim
  -- Schritt 2: F ≡ G mit G aus {¬, ∧, ∨}, und G ≡ G' mit G' aus {¬, ∨}.
  obtain ⟨G, hG, hFG⟩ := vollstaendig_neg_und_oder F  -- F ≡ G mit G aus ¬, ∧, ∨
  obtain ⟨G', hG', hGG'⟩ := uebersetze G hG  -- G ≡ G' mit G' aus der kleineren Menge
  exact ⟨G', hG', hFG.trans hGG'⟩  -- Transitivität von ≡

/-- **Beispiel: `{¬, ∧}` ist vollständig** (dual: `∨` durch `¬`, `∧` ausdrücken).

**Abweichung vom Skript:** wie bei `vollstaendig_neg_oder` (Satz statt Beispiel, `[Inhabited V]`). -/
theorem vollstaendig_neg_und [Inhabited V] (F : Formel V) : ∃ G, nurNegUnd G ∧ F ≡ G := by
  have uebersetze : ∀ G : Formel V, nurNegUndOder G → ∃ G', nurNegUnd G' ∧ G ≡ G' := by  -- Zwischenbehauptung
    intro G  -- Sei G eine Formel.
    induction G with  -- Induktion über den Aufbau von G
    | var A => intro _; exact ⟨var A, trivial, Aequivalent.refl _⟩  -- Variable bleibt
    | neg G ih =>
      intro hG  -- G benutzt nur ¬, ∧, ∨
      obtain ⟨G', hG', h⟩ := ih hG  -- Induktionsannahme
      exact ⟨¬ₛ G', hG', kongruenz_neg h⟩  -- ¬G ≡ ¬G'
    | und G₁ G₂ ih₁ ih₂ =>
      intro hG  -- G benutzt nur ¬, ∧, ∨
      obtain ⟨G₁', hG₁', h₁⟩ := ih₁ hG.1  -- Induktionsannahme links (hG.1 = linker Teil von hG)
      obtain ⟨G₂', hG₂', h₂⟩ := ih₂ hG.2  -- Induktionsannahme rechts (hG.2 = rechter Teil von hG)
      exact ⟨G₁' ∧ₛ G₂', ⟨hG₁', hG₂'⟩, kongruenz_und h₁ h₂⟩  -- ∧ bleibt
    | oder G₁ G₂ ih₁ ih₂ =>
      intro hG  -- G benutzt nur ¬, ∧, ∨
      obtain ⟨G₁', hG₁', h₁⟩ := ih₁ hG.1  -- Induktionsannahme links (hG.1 = linker Teil von hG)
      obtain ⟨G₂', hG₂', h₂⟩ := ih₂ hG.2  -- Induktionsannahme rechts (hG.2 = rechter Teil von hG)
      refine ⟨¬ₛ (¬ₛ G₁' ∧ₛ ¬ₛ G₂'), ⟨hG₁', hG₂'⟩, ?_⟩  -- Kandidat ¬(¬G₁' ∧ ¬G₂')
      calc G₁ ∨ₛ G₂ ≡ G₁' ∨ₛ G₂' := kongruenz_oder h₁ h₂    -- Induktionsannahmen
        _ ≡ ¬ₛ (¬ₛ G₁' ∧ₛ ¬ₛ G₂') := oder_durch_neg_und G₁' G₂'  -- ∨ ausdrücken
    | wahr => intro hG; exact hG.elim
    | falsch => intro hG; exact hG.elim
    | xor _ _ _ _ => intro hG; exact hG.elim
    | impl _ _ _ _ => intro hG; exact hG.elim
    | aequiv _ _ _ _ => intro hG; exact hG.elim
  obtain ⟨G, hG, hFG⟩ := vollstaendig_neg_und_oder F  -- F ≡ G mit G aus ¬, ∧, ∨
  obtain ⟨G', hG', hGG'⟩ := uebersetze G hG  -- G ≡ G' mit G' aus der kleineren Menge
  exact ⟨G', hG', hFG.trans hGG'⟩  -- Transitivität von ≡

/-- Die Formel benutzt nur die Junktoren `w`, `f`, `∧`, `∨`. -/
def nurWFUndOder : Formel V → Prop
  | wahr     => True
  | falsch   => True
  | var _    => True
  | und F G  => nurWFUndOder F ∧ nurWFUndOder G
  | oder F G => nurWFUndOder F ∧ nurWFUndOder G
  | _        => False

/-- Hilfssatz: Eine Formel aus `w`, `f`, `∧`, `∨`, die bei der Belegung „alles falsch“ wahr ist,
ist auch bei der Belegung „alles wahr“ wahr. -/
theorem monoton (F : Formel V) (hF : nurWFUndOder F)
    (h : wert (fun _ => false) F = true) : wert (fun _ => true) F = true := by
  induction F with  -- strukturelle Induktion über den Aufbau von F (ein Fall pro Bildungsregel)
  | wahr => rfl                         -- w ist immer wahr
  | falsch => exact h                   -- Annahme h : f = w, also h selbst
  | var _ => rfl                        -- "alles wahr" macht die Variable wahr
  | und F G ihF ihG =>
    simp only [wert, semUnd_eq_true] at h ⊢   -- beide Teile müssen wahr sein
    exact ⟨ihF hF.1 h.1, ihG hF.2 h.2⟩         -- Induktionsannahmen
  | oder F G ihF ihG =>
    simp only [wert, semOder_eq_true] at h ⊢  -- ein Teil muss wahr sein
    rcases h with hl | hr                     -- Fallunterscheidung: linker oder rechter Teil
    · exact Or.inl (ihF hF.1 hl)              -- links wahr (Or.inl = "linke Seite des Oder")
    · exact Or.inr (ihG hF.2 hr)              -- rechts wahr
  | neg _ _ => exact hF.elim                  -- kommt nicht vor
  | xor _ _ _ _ => exact hF.elim
  | impl _ _ _ _ => exact hF.elim
  | aequiv _ _ _ _ => exact hF.elim

/-- **`{w, f, ∨, ∧}` ist nicht vollständig:** Zu `¬A` gibt es keine logisch äquivalente Formel
aus `w`, `f`, `∨`, `∧`.

**Abweichung vom Skript:** Das Skript behauptet dies nur; der Beweis (über den Monotonie-Hilfssatz `monoton`) ist ergänzt. -/
theorem nicht_vollstaendig_wf_und_oder (A : V) :
    ¬ ∃ G, nurWFUndOder G ∧ ¬ₛ var A ≡ G := by
  intro ⟨G, hG, hAG⟩  -- Annahme (für Widerspruch): es gibt so ein G
  -- Unter "alles falsch" ist ¬A wahr, also auch G …
  have h₁ : wert (fun _ => false) G = true := by rw [← hAG]; rfl  -- 𝓑(¬A) = w für 𝓑 = alles falsch
  -- … also ist G nach dem Hilfssatz auch unter "alles wahr" wahr …
  have h₂ : wert (fun _ => true) G = true := monoton G hG h₁  -- Hilfssatz
  -- … aber unter "alles wahr" ist ¬A falsch: Widerspruch.
  rw [← hAG] at h₂  -- G durch ¬A ersetzen: 𝓑(¬A) = f für 𝓑 = alles wahr
  exact absurd h₂ Bool.false_ne_true  -- h₂ sagt f = w

/-! ## 2.4 Anwendungen der Aussagenlogik -/

/-! ### 2.4.1 Schaltungsentwurf -/

/-- Die 2-aus-3-Funktion als Wahrheitstabelle. -/
def zweiAusDrei : Bool → Bool → Bool → Bool
  | false, false, false => false
  | false, false, true  => false
  | false, true,  false => false
  | false, true,  true  => true
  | true,  false, false => false
  | true,  false, true  => true
  | true,  true,  false => true
  | true,  true,  true  => true

/-- Die disjunktive Normalform `F` der 2-aus-3-Schaltung berechnet `h`. -/
example (B : Belegung ABC) :
    wert B ((¬ₛ var .A ∧ₛ var .B ∧ₛ var .C) ∨ₛ (var .A ∧ₛ ¬ₛ var .B ∧ₛ var .C) ∨ₛ
            (var .A ∧ₛ var .B ∧ₛ ¬ₛ var .C) ∨ₛ (var .A ∧ₛ var .B ∧ₛ var .C))
      = zweiAusDrei (B .A) (B .B) (B .C) := by
  simp only [wert]  -- Semantik einsetzen
  cases B .A <;> cases B .B <;> cases B .C <;> rfl  -- alle 8 Zeilen der Tabelle

/-- Die DNF lässt sich zu `(A ∧ B) ∨ (A ∧ C) ∨ (B ∧ C)` vereinfachen.
Das Skript rechnet dies mit den Rechengesetzen nach (und wendet dabei Kommutativ- und
Assoziativgesetze stillschweigend an); wir prüfen das Ergebnis per Wahrheitstabelle.

**Abweichung vom Skript:** Nur per Wahrheitstabelle geprüft statt mit der Umformungskette des Skripts (die Kommutativ- und Assoziativgesetze stillschweigend anwendet); verallgemeinert auf beliebige Formeln `A`, `B`, `C`. -/
theorem zweiAusDrei_vereinfacht (A B C : Formel V) :
    (¬ₛ A ∧ₛ B ∧ₛ C) ∨ₛ (A ∧ₛ ¬ₛ B ∧ₛ C) ∨ₛ (A ∧ₛ B ∧ₛ ¬ₛ C) ∨ₛ (A ∧ₛ B ∧ₛ C)
      ≡ (A ∧ₛ B) ∨ₛ (A ∧ₛ C) ∨ₛ (B ∧ₛ C) := by
  intro 𝓑; simp only [wert]  -- Belegung wählen, Semantik einsetzen
  cases wert 𝓑 A <;> cases wert 𝓑 B <;> cases wert 𝓑 C <;> rfl  -- Wahrheitstabelle, 8 Zeilen

/-! ### 2.4.2 Modelle suchen: der Pfefferdieb -/

/-- Die Fakten des Rätsels (`H`, `S`, `M`: Hutmacher, Schnapphase, Haselmaus ist schuldig)
vereinfachen sich zu `¬H ∧ ¬M ∧ S`. Einziges Modell: `{H ↦ f, M ↦ f, S ↦ w}` –
der Schnapphase war der Dieb.

**Abweichung vom Skript:** Das Skript vereinfacht „z. B. mit Software“ ohne Rechnung; hier wird die Äquivalenz per Wahrheitstabelle geprüft, für beliebige Formeln `H`, `S`, `M`. -/
theorem pfefferdieb (H S M : Formel V) :
    ((H ∨ₛ S ∨ₛ M) ∧ₛ ¬ₛ (H ∧ₛ S) ∧ₛ ¬ₛ (H ∧ₛ M) ∧ₛ ¬ₛ (S ∧ₛ M))  -- 1. genau einer ist der Dieb
      ∧ₛ (¬ₛ S →ₛ ¬ₛ H)                                            -- 2. und 3.
      ∧ₛ (¬ₛ H →ₛ ¬ₛ M)                                            -- 2. und 4.
    ≡ ¬ₛ H ∧ₛ ¬ₛ M ∧ₛ S := by
  intro B; simp only [wert]  -- Belegung wählen, Semantik einsetzen
  cases wert B H <;> cases wert B S <;> cases wert B M <;> rfl  -- Wahrheitstabelle, 8 Zeilen

end Formel

/-! ## 2.5 Prädikatenlogische Formeln: Formeln mit Quantoren

Ab hier arbeiten wir direkt mit Lean-Aussagen (`Prop`):
* Ein **Universum** `U` ist ein Typ `α` (z. B. `ℕ`, `ℝ`).
* Eine **Aussageform** `P(x)` ist ein Prädikat `P : α → Prop`; `P a` ist dann eine Aussage.
* `∀ x, P x` und `∃ x, P x` sind All- und Existenzaussagen über das Universum `α`
  (das Skript schreibt `∀ x ∈ U: P(x)`).
* Logische Äquivalenz zweier Aussagen ist `↔`.
-/

/-! ### 2.5.1 Aussageformen -/

/-- Aussageform `Q(x, y, z) := "x + y = z"`. -/
def Q (x y z : ℕ) : Prop := x + y = z

example : Q 1 2 3 := by
  rfl  -- 1 + 2 = 3 durch Ausrechnen

example : ¬ Q 2 2 3 := by
  unfold Q  -- Definition von Q einsetzen: zu zeigen ist ¬(2 + 2 = 3) ("unfold" = Definition auffalten)
  decide    -- 2 + 2 ≠ 3, Lean rechnet nach

/-! ### 2.5.2 All- und Existenzaussagen -/

/-- Lange Und-Aussage `P₁ ∧ ⋯ ∧ Pₙ` einer Liste von Aussagen.

**Abweichung vom Skript:** Die leere Liste ergibt `True`; das Skript betrachtet nur nichtleere Universen. -/
def alleUnd : List Prop → Prop
  | [] => True
  | p :: ps => p ∧ alleUnd ps

/-- Lange Oder-Aussage `P₁ ∨ ⋯ ∨ Pₙ` einer Liste von Aussagen. -/
def alleOder : List Prop → Prop
  | [] => False
  | p :: ps => p ∨ alleOder ps

/-- **Satz.** Für ein endliches Universum `U = {u₁, …, uₙ}` gilt
`∀ u ∈ U: P(u) ≡ P(u₁) ∧ ⋯ ∧ P(uₙ)`.

**Abweichung vom Skript:** Das endliche Universum ist eine Liste `[u₁, …, uₙ]`, logische Äquivalenz ist `↔`. Im Skript ohne Beweis, hier per Induktion über die Liste. -/
theorem alle_endlich {α : Type} (P : α → Prop) (U : List α) :
    (∀ u ∈ U, P u) ↔ alleUnd (U.map P) := by
  induction U with  -- Induktion über die Liste der Elemente
  | nil => simp [alleUnd]  -- leeres Universum: beide Seiten wahr
  | cons u U ih =>
    -- ∀ über u :: U  ⟺  P(u) ∧ (∀ über U)  ⟺  P(u) ∧ (lange Und-Aussage für U)
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, alleUnd, ih]  -- Definitionen + ih einsetzen

/-- **Satz.** Für ein endliches Universum `U = {u₁, …, uₙ}` gilt
`∃ u ∈ U: P(u) ≡ P(u₁) ∨ ⋯ ∨ P(uₙ)`.

**Abweichung vom Skript:** wie bei `alle_endlich` (Liste, `↔`, Induktionsbeweis ergänzt). -/
theorem existiert_endlich {α : Type} (P : α → Prop) (U : List α) :
    (∃ u ∈ U, P u) ↔ alleOder (U.map P) := by
  induction U with  -- Induktion über die Liste der Elemente
  | nil => simp [alleOder]  -- leeres Universum: beide Seiten falsch
  | cons u U ih =>
    -- ∃ über u :: U  ⟺  P(u) ∨ (∃ über U)  ⟺  P(u) ∨ (lange Oder-Aussage für U)
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, alleOder, ih]  -- Definitionen + ih einsetzen

/-- Beispiel: `∀ x ∈ {2,3,4,5}: gerade(x) ≡ gerade(2) ∧ gerade(3) ∧ gerade(4) ∧ gerade(5)`
(und diese Aussage ist falsch). -/
example : (∀ x ∈ [2, 3, 4, 5], Even x) ↔ alleUnd [Even 2, Even 3, Even 4, Even 5] :=
  alle_endlich Even [2, 3, 4, 5]  -- direkt der Satz

example : ¬ ∀ x ∈ [2, 3, 4, 5], Even x := by
  decide  -- gerade(3) ist falsch; Lean prüft die 4 Fälle

/-- Beispiel: `∃ x ∈ {2,4,5,9}: gerade(x)` ist wahr. -/
example : ∃ x ∈ [2, 4, 5, 9], Even x := by
  decide  -- gerade(2) ist wahr

/-- Beispiel: `∀ x ∈ ℝ: x² ≥ 0`. -/
example : ∀ x : ℝ, x ^ 2 ≥ 0 := by
  intro x              -- Sei x ∈ ℝ beliebig.
  positivity           -- ein Quadrat ist nie negativ ("positivity" zeigt solche Ungleichungen)

/-- Beispiel: `∃ x ∈ ℝ: x² = 2`, denn `√2² = 2`.

**Abweichung vom Skript:** `√2² = 2` per Mathlib-Lemma `Real.sq_sqrt`. -/
example : ∃ x : ℝ, x ^ 2 = 2 := by
  use Real.sqrt 2                       -- Wähle x = √2 ("use" = Zeuge angeben)
  exact Real.sq_sqrt (by norm_num)      -- √2² = 2, da 2 ≥ 0

/-- Beispiel: `∃ x ∈ ℕ: x² = 2` ist falsch.

**Abweichung vom Skript:** Das Skript behauptet dies ohne Beweis; der Beweis (Fallunterscheidung `x ≤ 1` / `x ≥ 2`) nutzt das Mathlib-Lemma `Nat.pow_le_pow_left`. -/
example : ¬ ∃ x : ℕ, x ^ 2 = 2 := by
  intro ⟨x, hx⟩                         -- Annahme: es gibt x mit x² = 2
  by_cases hx1 : x ≤ 1                  -- Fall x ≤ 1 oder x ≥ 2
  · have hq : x ^ 2 ≤ 1 := by  -- Fall x ≤ 1: dann x² ≤ 1
      calc x ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hx1 2  -- x ≤ 1 ⟹ x² ≤ 1
        _ = 1 := by norm_num  -- 1² = 1 ("norm_num" rechnet Zahlen aus)
    omega                               -- x² ≤ 1 widerspricht x² = 2
  · have hq : 2 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) 2  -- x ≥ 2 ⟹ x² ≥ 4
    omega                               -- x² ≥ 4 widerspricht x² = 2

/-! ### 2.5.3 Rechenregeln für Quantoren: Negation von All- und Existenzaussagen -/

section Quantoren

variable {α β : Type}

/-- **Satz.** `¬ ∀ x ∈ U: P(x) ≡ ∃ x ∈ U: ¬P(x)`.

**Abweichung vom Skript:** Das Universum ist ein Typ `α`, `≡` wird zu `↔`. Das Skript begründet nur sprachlich; hier steht ein Beweis (die Richtung „⇒“ braucht einen Widerspruchsbeweis). -/
theorem nicht_alle (P : α → Prop) : (¬ ∀ x, P x) ↔ ∃ x, ¬ P x := by
  constructor  -- zwei Richtungen einzeln zeigen
  · -- "⇒": Wenn P(x) nicht für alle x gilt, muss es ein u geben, für das P(u) falsch ist.
    intro hnicht  -- Annahme: nicht ∀ x, P x
    by_contra hkein                    -- Annahme (für Widerspruch): es gibt kein solches u
    apply hnicht                       -- dann zeigen wir doch ∀ x, P x ("apply" = rückwärts schließen)
    intro x                            -- Sei x beliebig.
    by_contra hPx                      -- Angenommen ¬P(x) …
    exact hkein ⟨x, hPx⟩               -- … dann wäre x so ein u – Widerspruch.
  · -- "⇐": Gibt es u mit ¬P(u), so gilt P nicht für alle x.
    intro ⟨u, hu⟩ halle                -- u mit ¬P(u); Annahme: ∀ x, P x
    exact hu (halle u)                 -- dann P(u), Widerspruch zu ¬P(u)

/-- **Satz.** `¬ ∃ x ∈ U: P(x) ≡ ∀ x ∈ U: ¬P(x)`.

**Abweichung vom Skript:** wie bei `nicht_alle` (Typ als Universum, `↔`, Beweis ergänzt). -/
theorem nicht_existiert (P : α → Prop) : (¬ ∃ x, P x) ↔ ∀ x, ¬ P x := by
  constructor  -- zwei Richtungen einzeln zeigen
  · -- "⇒": Gibt es kein u mit P(u), so ist P(x) für alle x falsch.
    intro hkein x hPx                  -- Sei x beliebig, angenommen P(x).
    exact hkein ⟨x, hPx⟩               -- Dann gäbe es doch so ein u – Widerspruch.
  · -- "⇐"
    intro halle ⟨u, hu⟩                -- ∀ x, ¬P(x); angenommen u mit P(u)
    exact halle u hu                   -- Widerspruch zu ¬P(u)

/-- Beispiel: `¬(∃ x ∈ ℕ: x² = 2) ≡ ∀ x ∈ ℕ: x² ≠ 2`. -/
example : (¬ ∃ x : ℕ, x ^ 2 = 2) ↔ ∀ x : ℕ, x ^ 2 ≠ 2 :=
  nicht_existiert _   -- Spezialfall des Satzes

/-! ### 2.5.4 Quantorregeln -/

/-- **Satz.** `(∀ x: P(x)) ∧ (∀ x: Q(x)) ≡ ∀ x: (P(x) ∧ Q(x))`.

**Abweichung vom Skript:** Typ als Universum, `↔` statt `≡`; im Skript ohne Beweis. -/
theorem alle_und (P Q : α → Prop) : ((∀ x, P x) ∧ (∀ x, Q x)) ↔ ∀ x, P x ∧ Q x := by
  constructor  -- zwei Richtungen einzeln zeigen
  · intro ⟨hP, hQ⟩ x                  -- "⇒": ∀P und ∀Q gegeben; sei x beliebig
    exact ⟨hP x, hQ x⟩                -- P(x) und Q(x) (⟨a, b⟩ = Beweis einer ∧-Aussage)
  · intro hPQ                          -- "⇐": ∀ x, P(x) ∧ Q(x)
    exact ⟨fun x => (hPQ x).1, fun x => (hPQ x).2⟩  -- ∀P und ∀Q
    -- "fun x => …" = für jedes x; ".1"/".2" = linker/rechter Teil von ∧

/-- **Satz.** `(∃ x: P(x)) ∨ (∃ x: Q(x)) ≡ ∃ x: (P(x) ∨ Q(x))`.

**Abweichung vom Skript:** Typ als Universum, `↔` statt `≡`; im Skript ohne Beweis. -/
theorem existiert_oder (P Q : α → Prop) : ((∃ x, P x) ∨ (∃ x, Q x)) ↔ ∃ x, P x ∨ Q x := by
  constructor  -- zwei Richtungen einzeln zeigen
  · intro h                            -- "⇒"
    rcases h with ⟨x, hP⟩ | ⟨x, hQ⟩    -- Fall 1: x mit P(x); Fall 2: x mit Q(x)
    · exact ⟨x, Or.inl hP⟩             -- dasselbe x erfüllt P(x) ∨ Q(x) (links)
    · exact ⟨x, Or.inr hQ⟩             -- dasselbe x erfüllt P(x) ∨ Q(x) (rechts)
  · intro ⟨x, hx⟩                      -- "⇐": x mit P(x) ∨ Q(x)
    rcases hx with hP | hQ             -- Fallunterscheidung
    · left; exact ⟨x, hP⟩              -- linke Seite: ∃ x, P(x) ("left" = linke Seite zeigen)
    · right; exact ⟨x, hQ⟩             -- rechte Seite: ∃ x, Q(x)

/-- Beispiel: `(∃ x ∈ ℕ: x > 10) ∨ (∃ x ∈ ℕ: x < 5) ≡ ∃ x ∈ ℕ: x > 10 ∨ x < 5`. -/
example : ((∃ x : ℕ, x > 10) ∨ (∃ x : ℕ, x < 5)) ↔ ∃ x : ℕ, x > 10 ∨ x < 5 :=
  existiert_oder _ _   -- Spezialfall des Satzes

/-- Nicht-Gesetz: `∀` lässt sich **nicht** über `∨` ziehen. Gegenbeispiel über `ℕ`:
jede Zahl ist gerade oder ungerade, aber weder sind alle Zahlen gerade noch alle ungerade.

**Abweichung vom Skript:** Das Skript argumentiert mit Primzahlen bzw. Autos; hier ein formales Gegenbeispiel über `ℕ` mit gerade/ungerade (Mathlib-Lemmas `Nat.even_or_odd`, `Nat.not_even_one`, `Nat.not_odd_zero`). -/
theorem alle_oder_falsch :
    ¬ ∀ P Q : ℕ → Prop, (∀ x, P x ∨ Q x) → (∀ x, P x) ∨ (∀ x, Q x) := by
  intro h                                       -- Annahme (für Widerspruch): das Gesetz gälte
  -- Wende es an auf P = gerade, Q = ungerade; jede Zahl ist gerade oder ungerade:
  have hgu := h Even Odd (fun x => Nat.even_or_odd x)  -- Nat.even_or_odd: jede Zahl gerade oder ungerade
  rcases hgu with hgerade | hungerade           -- Fallunterscheidung
  · exact Nat.not_even_one (hgerade 1)          -- "alle gerade": aber 1 ist nicht gerade
  · exact Nat.not_odd_zero (hungerade 0)        -- "alle ungerade": aber 0 ist nicht ungerade

/-- Die Richtung `(∀ x: P(x)) ∨ (∀ x: Q(x)) → ∀ x: P(x) ∨ Q(x)` gilt aber. -/
theorem alle_oder_eine_richtung (P Q : α → Prop) :
    ((∀ x, P x) ∨ (∀ x, Q x)) → ∀ x, P x ∨ Q x := by
  intro h x                                     -- Sei x beliebig.
  rcases h with hP | hQ                         -- Fallunterscheidung
  · exact Or.inl (hP x)                         -- P gilt für alle, also für x
  · exact Or.inr (hQ x)                         -- Q gilt für alle, also für x

/-- Nicht-Gesetz: `∃` lässt sich **nicht** über `∧` ziehen. Gegenbeispiel über `ℕ`:
es gibt eine gerade und es gibt eine ungerade Zahl, aber keine Zahl ist beides.

**Abweichung vom Skript:** Das Skript argumentiert mit Autos; hier ein formales Gegenbeispiel über `ℕ` mit gerade/ungerade (Mathlib-Lemma `Nat.not_even_iff_odd`). -/
theorem existiert_und_falsch :
    ¬ ∀ P Q : ℕ → Prop, ((∃ x, P x) ∧ (∃ x, Q x)) → ∃ x, P x ∧ Q x := by
  intro h                                       -- Annahme (für Widerspruch): das Gesetz gälte
  -- 0 ist gerade, 1 ist ungerade:
  have hbeide := h Even Odd ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩  -- 0 gerade, 1 ungerade
  obtain ⟨x, hgerade, hungerade⟩ := hbeide      -- dann gäbe es x, gerade und ungerade
  exact (Nat.not_even_iff_odd.2 hungerade) hgerade  -- ungerade heißt nicht gerade: Widerspruch

/-- Die Richtung `∃ x: (P(x) ∧ Q(x)) → (∃ x: P(x)) ∧ (∃ x: Q(x))` gilt aber. -/
theorem existiert_und_eine_richtung (P Q : α → Prop) :
    (∃ x, P x ∧ Q x) → (∃ x, P x) ∧ (∃ x, Q x) := by
  intro ⟨x, hP, hQ⟩                             -- x mit P(x) und Q(x)
  exact ⟨⟨x, hP⟩, ⟨x, hQ⟩⟩                      -- dasselbe x bezeugt beide Existenzaussagen

/-- Beispiel aus dem Skript: „Für alle Primzahlen `p`: `p` ungerade oder `p = 2`“ ist wahr, …

**Abweichung vom Skript:** Der Beweis benutzt das Mathlib-Lemma `Nat.Prime.eq_two_or_odd'`. -/
example : ∀ p : ℕ, p.Prime → Odd p ∨ p = 2 := by
  intro p hp                                    -- Sei p eine Primzahl.
  rcases hp.eq_two_or_odd' with h2 | hodd       -- bekannter Satz: p = 2 oder p ungerade
  · right; exact h2  -- Fall p = 2: rechte Seite
  · left; exact hodd  -- Fall p ungerade: linke Seite

/-- … aber „(alle Primzahlen sind ungerade) oder (alle Primzahlen sind 2)“ ist falsch. -/
example : ¬ ((∀ p : ℕ, p.Prime → Odd p) ∨ (∀ p : ℕ, p.Prime → p = 2)) := by
  intro h  -- Annahme (für Widerspruch)
  rcases h with hodd | h2                       -- Fallunterscheidung
  · exact Nat.not_odd_iff_even.2 (by decide) (hodd 2 Nat.prime_two)  -- 2 ist prim, aber gerade
  · exact absurd (h2 3 Nat.prime_three) (by decide)                 -- 3 ist prim, aber 3 ≠ 2

/-! ### 2.5.5 Vertauschungsregeln -/

/-- **Satz.** `∀ x ∈ U₁: ∀ y ∈ U₂: F ≡ ∀ y ∈ U₂: ∀ x ∈ U₁: F`.

**Abweichung vom Skript:** Universen sind Typen `α`, `β`, die Formel `F` ist ein zweistelliges Prädikat, `↔` statt `≡`; im Skript ohne Beweis. -/
theorem alle_vertauschen (F : α → β → Prop) : (∀ x, ∀ y, F x y) ↔ ∀ y, ∀ x, F x y := by
  constructor  -- zwei Richtungen einzeln zeigen
  · intro h y x; exact h x y   -- "⇒": seien y, x beliebig; benutze h für x, y
  · intro h x y; exact h y x   -- "⇐": ebenso

/-- **Satz.** `∃ x ∈ U₁: ∃ y ∈ U₂: F ≡ ∃ y ∈ U₂: ∃ x ∈ U₁: F`.

**Abweichung vom Skript:** wie bei `alle_vertauschen`. -/
theorem existiert_vertauschen (F : α → β → Prop) : (∃ x, ∃ y, F x y) ↔ ∃ y, ∃ x, F x y := by
  constructor  -- zwei Richtungen einzeln zeigen
  · intro ⟨x, y, h⟩; exact ⟨y, x, h⟩   -- "⇒": dieselben Zeugen in anderer Reihenfolge
  · intro ⟨y, x, h⟩; exact ⟨x, y, h⟩   -- "⇐": ebenso

/-- Beispiel: Unterschiedliche Quantoren darf man **nicht** vertauschen:
`∀ x ∈ ℕ: ∃ y ∈ ℕ: x² = y` ist wahr, … -/
example : ∀ x : ℕ, ∃ y : ℕ, x ^ 2 = y := by
  intro x          -- Sei x beliebig.
  use x ^ 2        -- Wähle y = x².

/-- … aber `∃ y ∈ ℕ: ∀ x ∈ ℕ: x² = y` ist falsch. -/
example : ¬ ∃ y : ℕ, ∀ x : ℕ, x ^ 2 = y := by
  intro ⟨y, hy⟩    -- Annahme: es gibt so ein y.
  have h0 := hy 0  -- 0² = y, also y = 0
  have h1 := hy 1  -- 1² = y, also y = 1
  norm_num at h0 h1  -- ausrechnen: 0 = y und 1 = y
  omega            -- Widerspruch: 0 = y = 1

/-- Die Richtung `∃ y: ∀ x: F(x, y) → ∀ x: ∃ y: F(x, y)` gilt aber. -/
theorem existiert_alle_zu_alle_existiert (F : α → β → Prop) :
    (∃ y, ∀ x, F x y) → ∀ x, ∃ y, F x y := by
  intro ⟨y, hy⟩ x  -- y mit ∀ x, F(x, y); sei x beliebig
  exact ⟨y, hy x⟩  -- dasselbe y passt für x

end Quantoren

/-! ## 2.6 Schlussbemerkungen

Implizite Allquantifizierung: `(a + b)² = a² + b² + 2ab` meint „für alle `a, b ∈ ℝ`“.
In Lean schreibt man den Allquantor (bzw. die Variablen als Argumente) immer aus.
-/

example : ∀ a b : ℝ, (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by
  intro a b  -- Seien a, b ∈ ℝ beliebig.
  ring       -- Ausmultiplizieren ("ring" erledigt reine Rechnungen)

end Logik
end DiskreteStrukturen
