import Mathlib

/-!
# Kapitel 7: Algebraische Grundstrukturen

Formalisierung von `skript/chapter-algebra.tex`: Gruppen, `ℤ_n` und `ℤ_n^*`, Lemma von Bézout,
(erweiterter) Euklidischer Algorithmus, Eulersche Funktion, RSA, Körper.

Wie im Skript definieren wir Gruppen und Körper selbst (`IstGruppe`, `IstAbelscheGruppe`,
`IstKoerper`) – als Eigenschaften einer Menge `G` mit einer Verknüpfung `op`. Rechnen modulo `n`
erfolgt mit natürlichen Zahlen und dem Rest-Operator `%` (`x % n` = `x mod n`).
Für die Grundlagen (wie liest man einen Lean-Beweis?) siehe den Spickzettel in
`Chapter01_Einleitung.lean`.

## In diesem Kapitel neu verwendete Lean-Taktiken

* `refine { G0 := ?_, … }` / `refine ⟨a, ?_⟩`: Beweis teilweise angeben, die Lücken `?_` sind
  die noch zu zeigenden Teile (z. B. die einzelnen Gruppenaxiome).
* `show A`: schreibt hin, was zu zeigen ist (macht z. B. `addMod n x y` als `(x + y) % n` sichtbar).
* `rintro ⟨h1, h2⟩`: wie `intro`, packt die Annahme (∧, ∃) dabei gleich aus.
* `set y := … with h`: gibt einem Ausdruck einen Namen.
* `subst h`: Variable gemäß Gleichung `h : y = 0` überall ersetzen.
* `induction y using Nat.strong_induction_on`: starke Induktion (Aussage für alle kleineren
  Werte darf benutzt werden).
* `exact_mod_cast`, `push_cast`: Umgang mit Umwandlungen `ℕ → ℤ` (Casts, geschrieben `(x : ℤ)` bzw. `↑x`).
* `congr 1`: Gleichheit `f a = f b` auf `a = b` zurückführen.
* `decide`, `decide +kernel`: konkrete Rechnung von Lean ausführen lassen.
* `omega`, `ring`, `norm_num`, `simp`, `simpa`: Automatisierung für einfache Rechenschritte
  (lineare Arithmetik, Ausmultiplizieren, Zahlenrechnung, Vereinfachen).
* Notation: `a ≡ b [MOD n]` heißt `a ≡ b mod n`; `h.1`/`h.2` sind die Teile einer ∧-Aussage;
  `p.1`, `p.2.1`, `p.2.2` die Komponenten eines Tripels.

## Abweichungen vom Skript

* Gruppen/Körper als Prädikate über einer Teilmenge `G` eines Typs; (G2) und (G3) in einem Feld
  (`IstGruppe`, `IstKoerper` in der „alternativen“ Form über Gruppen).
* `ℕ` beginnt in Lean bei 0; `ℕ = {1,2,…}` des Skripts ist `{n | 1 ≤ n}` (`nat_pos_add_keine_gruppe`).
* `(ℤ_n, +)`: zusätzlich Kommutativität mitbewiesen; `n ≥ 1` explizit (`zn_add_gruppe`).
* `(ℤ_n^*, ·)`: Voraussetzung `n ≥ 2` (`ZnStern_mul_abelsche_gruppe`), ebenso `n > 1` in
  `ZnStern_add_keine_gruppe`, `null_nicht_in_ZnStern`.
* Lemma von Bézout: Beweis (statt Literaturverweis) per Induktion im Stil des Euklidischen
  Algorithmus, zuerst für `ℕ` (`bezout_nat`), dann für `ℤ` (`bezout`).
* Euklidischer Algorithmus / erweiterter Euklid: Fall `y = 0` mitdefiniert; erweiterter Euklid
  mit den letzten zwei Tabellenzeilen als Argumente (`ggtEuklid`, `erwEuklid`).
* `φ(p) = p − 1`, `φ(pq) = (p−1)(q−1)`, Satz von Euler: Beweise über Mathlib
  (`phi_prim`, `phi_prim_mul`, `satz_von_euler`).
* RSA: Schritt (2) über Potenzieren einer Kongruenz statt Ausmultiplizieren; `x < n` nur für
  `rsa_entschluesseln` nötig (`rsa_fall2`, `rsa_korrekt`).
* `ℤ_p` Körper ⟺ `p` prim: Voraussetzung `p ≥ 2` (`zp_koerper_iff`).

## Nicht formalisiert

* Satz „Es gibt genau dann einen endlichen Körper mit `q` Elementen, wenn `q = pⁿ`“ – Beweis
  geht weit über das Skript hinaus (auch dort ohne Beweis); in Mathlib: `GaloisField`, `FiniteField.card`.
* Abschnitte „Einführendes“, „Ausblick“, „Schlussbemerkungen“ und die Sicherheitsdiskussion zu
  RSA – rein beschreibend.

## Zusätze (nicht im Skript)

* `IstNeutral` (Hilfsdefinition), `ZnSternFin` und `mem_ZnSternFin` (berechenbare Fassung von `ℤ_n^*`).
* `gemeinsame_teiler`, `ggt_schritt` (Kern des Euklid-Arguments als eigene Lemmas),
  `ggtEuklid_korrekt`, `erwEuklid_invariante`, `erweiterter_euklid` (Korrektheit der Algorithmen).
* `phi_eq_totient` (Zusammenhang mit Mathlibs `Nat.totient`), `euler_allg` (Euler für `x ≥ n`),
  `rsa_entschluesseln`, RSA-Zahlenbeispiel, `Field (ZMod p)`.
-/

namespace DiskreteStrukturen
namespace Algebra

/-! ## 7.1 Einführendes

Keine Sätze – nur Motivation. -/

/-! ## 7.2 Gruppen -/

/-- `e` ist ein *neutrales Element* von `(G, ∘)`: `e ∘ x = x ∘ e = x` für alle `x ∈ G`. -/
def IstNeutral {α : Type} (G : Set α) (op : α → α → α) (e : α) : Prop :=
  ∀ x ∈ G, op e x = x ∧ op x e = x

/-- **Definition (Gruppe).** `(G, ∘)` ist eine Gruppe, wenn die Gruppenaxiome gelten:

* (G0) Abgeschlossenheit: `x, y ∈ G ⟹ x ∘ y ∈ G`,
* (G1) Assoziativität: `(x ∘ y) ∘ z = x ∘ (y ∘ z)`,
* (G2) es gibt ein neutrales Element `e ∈ G`,
* (G3) zu jedem `x ∈ G` gibt es ein inverses Element `x⁻¹ ∈ G` mit `x ∘ x⁻¹ = x⁻¹ ∘ x = e`.

**Abweichung vom Skript:** Wie im Skript ist `G` eine Menge, hier aber als Teilmenge einer größeren Grundmenge `α` (z. B. `G = ℝ \ {0} ⊆ ℝ`)
und `op : α → α → α` die Verknüpfung. Deshalb ist (G0) eine echte Bedingung.
Da (G3) sich auf das neutrale Element `e` aus (G2) bezieht, stehen (G2) und (G3) in einem
gemeinsamen Feld `G2_G3`.

(Mathlib hat stattdessen die Typklasse `Group`, bei der die Grundmenge ein ganzer Typ ist.) -/
structure IstGruppe {α : Type} (G : Set α) (op : α → α → α) : Prop where
  /-- (G0) Abgeschlossenheit -/
  G0 : ∀ x ∈ G, ∀ y ∈ G, op x y ∈ G
  /-- (G1) Assoziativität -/
  G1 : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, op (op x y) z = op x (op y z)
  /-- (G2) neutrales Element `e` und (G3) inverse Elemente bzgl. `e` -/
  G2_G3 : ∃ e ∈ G, IstNeutral G op e ∧ ∀ x ∈ G, ∃ y ∈ G, op x y = e ∧ op y x = e

/-- **Definition (abelsche Gruppe).** Eine Gruppe, in der zusätzlich gilt:
(G4) Kommutativität: `x ∘ y = y ∘ x` für alle `x, y ∈ G`. -/
structure IstAbelscheGruppe {α : Type} (G : Set α) (op : α → α → α) : Prop
    extends IstGruppe G op where
  /-- (G4) Kommutativität -/
  G4 : ∀ x ∈ G, ∀ y ∈ G, op x y = op y x

/-- **Satz.** `(ℤ, +)` ist eine abelsche Gruppe. (Grundmenge: alle ganzen Zahlen, `Set.univ`.) -/
theorem int_add_abelsche_gruppe : IstAbelscheGruppe (Set.univ : Set ℤ) (· + ·) := by
  -- Wir prüfen die Gruppenaxiome einzeln. Die Notation `{ G0 := …, … }` füllt die
  -- Felder der Struktur `IstAbelscheGruppe` – also genau die Punkte (G0)–(G4) im Skript.
  refine { G0 := ?_, G1 := ?_, G2_G3 := ?_, G4 := ?_ }
  -- (G0): ℤ ist abgeschlossen bezüglich +.
  · intro x _ y _       -- Seien x, y ∈ ℤ. ("intro" = "Sei … gegeben"; `_` = Annahme ohne Namen)
    exact Set.mem_univ (x + y)  -- x + y liegt in ℤ (= Set.univ, die Menge aller ganzen Zahlen).
                                 -- ("exact" = "genau das ist zu zeigen")
  -- (G1): (x + y) + z = x + (y + z).
  · intro x _ y _ z _   -- Seien x, y, z ∈ ℤ.
    exact add_assoc x y z  -- Assoziativgesetz der Addition auf ℤ.
  -- (G2) und (G3): neutrales Element e = 0, Inverses −x.
  · refine ⟨0, Set.mem_univ 0, ?_, ?_⟩
    -- ⟨0, …, ?_, ?_⟩: "Wähle e = 0"; e ∈ ℤ ist klar; die beiden `?_` sind die noch
    -- zu zeigenden Teile (Neutralität und Inverse). ("refine" = "teilweise angeben, Rest später")
    · intro x _                -- (G2) Sei x ∈ ℤ.
      exact ⟨zero_add x, add_zero x⟩  -- 0 + x = x und x + 0 = x.
                                      -- (⟨a, b⟩ = Beweis einer ∧-Aussage aus beiden Teilen)
    · intro x _                -- (G3) Sei x ∈ ℤ.
      refine ⟨-x, Set.mem_univ (-x), ?_, ?_⟩  -- Wähle x⁻¹ = −x.
      · exact add_neg_cancel x   -- x + (−x) = 0
      · exact neg_add_cancel x   -- (−x) + x = 0
  -- (G4): x + y = y + x.
  · intro x _ y _       -- Seien x, y ∈ ℤ.
    exact add_comm x y  -- Kommutativgesetz der Addition.

/-! ### Bemerkung: Strukturen, die keine Gruppen sind -/

/-- **Bemerkung.** `(ℕ, +)` mit `ℕ = {1, 2, 3, …}` ist keine Gruppe: es gibt kein neutrales Element.

**Abweichung vom Skript:** In Lean beginnt `ℕ` bei 0; die Menge `{1, 2, 3, …}` des Skripts ist daher `{n : ℕ | 1 ≤ n}`. -/
theorem nat_pos_add_keine_gruppe : ¬ IstGruppe {n : ℕ | 1 ≤ n} (· + ·) := by
  intro hG                                  -- Angenommen, es wäre eine Gruppe (Annahme hG).
                                            -- (Um ¬A zu zeigen, nimmt man A an und folgert False.)
  obtain ⟨e, he, hneutral, _⟩ := hG.G2_G3   -- (G2) liefert ein neutrales Element e ≥ 1.
                                            -- ("obtain" packt das ∃ und ∧ aus)
  have h1 : e + 1 = 1 := (hneutral 1 (by simp)).1  -- Neutralität für x = 1: e + 1 = 1.
                                            -- (`h.1` = linker Teil einer ∧-Aussage)
  have he1 : 1 ≤ e := he                    -- e ∈ {n | 1 ≤ n} heißt 1 ≤ e.
  omega                                     -- e + 1 = 1 und e ≥ 1 widersprechen sich.
                                            -- ("omega" löst lineare Rechnungen in ℕ/ℤ)

/-- **Bemerkung.** `(ℕ₀, +)` ist keine Gruppe: `1` hat kein inverses Element. -/
theorem nat_add_keine_gruppe : ¬ IstGruppe (Set.univ : Set ℕ) (· + ·) := by
  intro hG                                  -- Angenommen, es wäre eine Gruppe.
  obtain ⟨e, _, hneutral, hinv⟩ := hG.G2_G3  -- neutrales Element e und Inverse bzgl. e
  have he : e = 0 := by                     -- Zuerst: e muss 0 sein.
    have h0 := (hneutral 0 (Set.mem_univ 0)).1  -- e + 0 = 0
    omega                                   -- also e = 0
  obtain ⟨y, _, hy, _⟩ := hinv 1 (Set.mem_univ 1)  -- (G3) für x = 1: es gibt y mit 1 + y = e.
  omega                                     -- 1 + y = e = 0 ist in ℕ₀ unmöglich.

/-- **Bemerkung.** `(ℤ \ {0}, ·)` ist keine Gruppe: `3` hat kein inverses Element in `ℤ`. -/
theorem int_mul_keine_gruppe : ¬ IstGruppe ({0}ᶜ : Set ℤ) (· * ·) := by
  intro hG                                  -- Angenommen, es wäre eine Gruppe.
  obtain ⟨e, he, hneutral, hinv⟩ := hG.G2_G3  -- neutrales Element e und Inverse bzgl. e
  have he1 : e = 1 := by                    -- Zuerst: e muss 1 sein.
    have h1 := (hneutral 1 (by simp)).1     -- e · 1 = 1
    simpa using h1                          -- also e = 1 ("simpa" vereinfacht und schließt ab)
  obtain ⟨y, _, hy, _⟩ := hinv 3 (by simp)  -- (G3) für x = 3: es gibt y mit 3 · y = e = 1.
  rw [he1] at hy                            -- also 3 · y = 1 ("rw … at" ersetzt in einer Annahme)
  omega                                     -- 3 · y = 1 hat keine ganzzahlige Lösung.

/-- **Bemerkung.** `({-2, -1, 0, 1, 2}, +)` ist keine Gruppe: `+` ist nicht abgeschlossen. -/
theorem klein_add_keine_gruppe : ¬ IstGruppe ({-2, -1, 0, 1, 2} : Set ℤ) (· + ·) := by
  intro hG                                  -- Angenommen, es wäre eine Gruppe.
  have h := hG.G0 2 (by simp) 2 (by simp)   -- (G0) für x = y = 2: 2 + 2 = 4 läge in der Menge.
  norm_num at h                             -- 4 ∉ {-2, …, 2}: Widerspruch. ("norm_num" rechnet nach)

/-- **Satz.** `(ℝ \ {0}, ·)` ist eine abelsche Gruppe. -/
theorem real_mul_abelsche_gruppe : IstAbelscheGruppe ({0}ᶜ : Set ℝ) (· * ·) := by
  refine { G0 := ?_, G1 := ?_, G2_G3 := ?_, G4 := ?_ }  -- Gruppenaxiome einzeln prüfen
  -- (G0): x ≠ 0 und y ≠ 0 ⟹ x · y ≠ 0.
  · intro x hx y hy                         -- Seien x, y ∈ ℝ \ {0}.
    exact mul_ne_zero hx hy                 -- Produkt zweier Zahlen ≠ 0 ist ≠ 0.
  -- (G1): Assoziativität der Multiplikation.
  · intro x _ y _ z _
    exact mul_assoc x y z  -- Assoziativgesetz der Multiplikation
  -- (G2)/(G3): e = 1, x⁻¹ = 1/x.
  · refine ⟨1, by simp, ?_, ?_⟩             -- Wähle e = 1 (und 1 ≠ 0).
    · intro x _                             -- (G2) Sei x ≠ 0.
      exact ⟨one_mul x, mul_one x⟩          -- 1 · x = x = x · 1
    · intro x hx                            -- (G3) Sei x ≠ 0 (Annahme hx).
      have hx' : x ≠ 0 := hx                -- x ∈ ℝ \ {0} heißt x ≠ 0
      refine ⟨1 / x, by simpa using hx', ?_, ?_⟩  -- Wähle x⁻¹ = 1/x (≠ 0, da x ≠ 0)
      · exact mul_one_div_cancel hx'        -- x · (1/x) = 1
      · exact one_div_mul_cancel hx'        -- (1/x) · x = 1
  -- (G4): Kommutativität.
  · intro x _ y _
    exact mul_comm x y  -- Kommutativgesetz der Multiplikation

/-- **Bemerkung.** `(ℝ, ·)` ist keine Gruppe: `0` hat kein inverses Element. -/
theorem real_mul_keine_gruppe : ¬ IstGruppe (Set.univ : Set ℝ) (· * ·) := by
  intro hG                                  -- Angenommen, es wäre eine Gruppe.
  obtain ⟨e, _, hneutral, hinv⟩ := hG.G2_G3  -- neutrales Element e und Inverse bzgl. e
  have he1 : e = 1 := by                    -- e muss 1 sein:
    have h1 := (hneutral 1 (Set.mem_univ 1)).1  -- e · 1 = 1
    simpa using h1  -- also e = 1
  obtain ⟨y, _, hy, _⟩ := hinv 0 (Set.mem_univ 0)  -- (G3) für x = 0: 0 · y = e = 1
  rw [he1, zero_mul] at hy                  -- also 0 = 1
  exact zero_ne_one hy                      -- Widerspruch: 0 ≠ 1


/-! ### Die Restklassenmenge `ℤ_n` -/

/-- **Definition.** `ℤ_n := {0, 1, …, n-1}` (Restklassenmenge modulo `n`), als Teilmenge von `ℕ`. -/
def Zn (n : ℕ) : Set ℕ := {x | x < n}

/-- Addition modulo `n`: `x + y` in `ℤ_n` ist `(x + y) mod n` (in Lean: `%`). -/
def addMod (n : ℕ) (x y : ℕ) : ℕ := (x + y) % n

/-- Multiplikation modulo `n`: `(x · y) mod n`. -/
def mulMod (n : ℕ) (x y : ℕ) : ℕ := (x * y) % n

/-- **Beispiel.** Einige Einträge der Additionstafeln von `ℤ_3`, `ℤ_4`, `ℤ_5`
(`decide` rechnet alles aus). -/
example : addMod 3 2 2 = 1 ∧ addMod 4 3 2 = 1 ∧ addMod 5 4 4 = 3 := by decide

/-- **Satz.** Für alle `n ∈ ℕ` ist `(ℤ_n, +)` eine Gruppe.

**Abweichung vom Skript:** Da Leans `ℕ` bei 0 beginnt, steht `n ≥ 1` als Voraussetzung da.
Zusätzlich beweisen wir (G4), also dass `(ℤ_n, +)` sogar abelsch ist (wird für Körper gebraucht). -/
theorem zn_add_gruppe (n : ℕ) (hn : 1 ≤ n) : IstAbelscheGruppe (Zn n) (addMod n) := by
  refine { G0 := ?_, G1 := ?_, G2_G3 := ?_, G4 := ?_ }  -- Gruppenaxiome einzeln prüfen
  -- (G0): Der Rest modulo n liegt zwischen 0 und n-1, also in ℤ_n.
  · intro x _ y _                           -- Seien x, y ∈ ℤ_n.
    show (x + y) % n < n                    -- Zu zeigen: (x+y) mod n < n.
                                            -- ("show" schreibt das Ziel in lesbarer Form hin)
    exact Nat.mod_lt _ (by omega)           -- Ein Rest ist kleiner als der Teiler n > 0.
  -- (G1): ((x+y) mod n + z) mod n = (x + (y+z) mod n) mod n.
  · intro x _ y _ z _                       -- Seien x, y, z ∈ ℤ_n.
    show ((x + y) % n + z) % n = (x + (y + z) % n) % n  -- Zu zeigen, ausgeschrieben
    -- Wie im Skript: ((a mod n) + b) mod n = (a + b) mod n; dann Assoziativität.
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  -- (G2)/(G3): neutrales Element 0, Inverses (n - x) mod n.
  · refine ⟨0, show 0 < n by omega, ?_, ?_⟩  -- Wähle e = 0 ∈ ℤ_n.
    · intro x hx                            -- (G2) Sei x ∈ ℤ_n, d.h. hx : x < n.
      have hx' : x < n := hx  -- x ∈ ℤ_n heißt x < n
      constructor                           -- Zwei Teile: 0 + x = x und x + 0 = x.
                                            -- ("constructor" = eine ∧-Aussage in ihre Teile zerlegen)
      · show (0 + x) % n = x
        rw [Nat.zero_add, Nat.mod_eq_of_lt hx']  -- 0 + x = x, und x mod n = x wegen x < n
      · show (x + 0) % n = x  -- Zu zeigen: (x + 0) mod n = x
        rw [Nat.add_zero, Nat.mod_eq_of_lt hx']  -- x + 0 = x, und x mod n = x
    · intro x hx                            -- (G3) Sei x ∈ ℤ_n.
      have hx' : x < n := hx  -- x ∈ ℤ_n heißt x < n
      refine ⟨(n - x) % n, Nat.mod_lt _ (by omega), ?_, ?_⟩  -- Wähle x⁻¹ = (n - x) mod n ∈ ℤ_n.
      · -- x + (n - x) ≡ n ≡ 0 (mod n)
        show (x + (n - x) % n) % n = 0  -- Zu zeigen, ausgeschrieben
        rw [Nat.add_mod_mod]                -- den inneren Rest dürfen wir weglassen
        rw [Nat.add_sub_cancel' (Nat.le_of_lt hx')]  -- x + (n - x) = n
        exact Nat.mod_self n                -- n mod n = 0
      · -- (n - x) + x ≡ n ≡ 0 (mod n)
        show ((n - x) % n + x) % n = 0  -- Zu zeigen, ausgeschrieben
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt hx')]  -- (n - x) + x = n
        exact Nat.mod_self n                -- n mod n = 0
  -- (G4): (x + y) mod n = (y + x) mod n.
  · intro x _ y _
    show (x + y) % n = (y + x) % n  -- Zu zeigen, ausgeschrieben
    rw [Nat.add_comm]                       -- Kommutativität der Addition

/-- **Bemerkung.** `(ℤ_n, ·)` ist keine Gruppe; z. B. hat in `ℤ_4` das Element `2` kein
multiplikatives Inverses: Wir probieren alle `y ∈ ℤ_4` durch (`decide` testet alle 4 Fälle). -/
theorem zwei_kein_inverses_in_Z4 : ¬ ∃ y < 4, mulMod 4 2 y = 1 := by
  decide  -- 2·0 ≡ 0, 2·1 ≡ 2, 2·2 ≡ 0, 2·3 ≡ 2 (mod 4) – nie 1.

/-! ### Größter gemeinsamer Teiler und `ℤ_n^*`

Den größten gemeinsamen Teiler setzen wir als Schulstoff voraus und verwenden Mathlibs
`Nat.gcd x y` (bzw. `Int.gcd` für ganze Zahlen). `Nat.gcd 0 0 = 0` wie im Skript.
„`x` und `y` teilerfremd“ heißt `Nat.gcd x y = 1`. -/

example : Nat.gcd 15 6 = 3 ∧ Nat.gcd 0 0 = 0 ∧ Nat.gcd 0 7 = 7 := by decide

/-- **Definition.** `ℤ_n^* = {x ∈ ℤ_n | x und n sind teilerfremd}`. -/
def ZnStern (n : ℕ) : Set ℕ := {x | x < n ∧ Nat.gcd x n = 1}

/-- Zusatz: Dieselbe Menge als *endliche* Menge (`Finset`), damit Lean sie ausrechnen kann:
alle `x` aus `{0, …, n-1}` (= `Finset.range n`), die teilerfremd zu `n` sind. -/
def ZnSternFin (n : ℕ) : Finset ℕ := (Finset.range n).filter (fun x => Nat.gcd x n = 1)

/-- Zusatz: Beide Fassungen stimmen überein. -/
theorem mem_ZnSternFin (n x : ℕ) : x ∈ ZnSternFin n ↔ x ∈ ZnStern n := by
  simp [ZnSternFin, ZnStern]  -- nur Definitionen einsetzen ("simp" vereinfacht automatisch)

/-- **Beispiele.** `ℤ_4^* = {1, 3}` und `ℤ_15^* = {1, 2, 4, 7, 8, 11, 13, 14}`. -/
example : ZnSternFin 4 = {1, 3} := by decide
example : ZnSternFin 15 = {1, 2, 4, 7, 8, 11, 13, 14} := by decide

/-- **Aufgabe.** `ℤ_7^*`, `ℤ_16^*`, `ℤ_21^*`. -/
example : ZnSternFin 7 = {1, 2, 3, 4, 5, 6} := by decide
example : ZnSternFin 16 = {1, 3, 5, 7, 9, 11, 13, 15} := by decide
example : ZnSternFin 21 = {1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20} := by decide

/-- **Bemerkung.** Für `n > 1` ist `0 ∉ ℤ_n^*` (denn `ggT(0, n) = n ≠ 1`). -/
theorem null_nicht_in_ZnStern (n : ℕ) (hn : 1 < n) : 0 ∉ ZnStern n := by
  intro h0                                  -- Angenommen 0 ∈ ℤ_n^*.
  have hggt : Nat.gcd 0 n = 1 := h0.2       -- dann ggT(0, n) = 1
  rw [Nat.gcd_zero_left] at hggt            -- aber ggT(0, n) = n, also n = 1
  omega                                     -- Widerspruch zu n > 1

/-- **Bemerkung.** Ist `p` eine Primzahl, so ist `ℤ_p^* = ℤ_p \ {0}`. -/
theorem ZnStern_prim (p : ℕ) (hp : p.Prime) : ZnStern p = Zn p \ {0} := by
  ext x                                     -- Mengengleichheit: für jedes x gilt x ∈ links ↔ x ∈ rechts
  constructor                               -- zwei Richtungen ("constructor" bei ↔)
  · -- "⊆": aus x < p und ggT(x, p) = 1 folgt x ≠ 0.
    rintro ⟨hx, hggt⟩                       -- ("rintro" = intro + Auspacken des ∧)
    refine ⟨hx, ?_⟩                         -- x < p haben wir schon
    intro hx0                               -- Angenommen x = 0 …
    rw [Set.mem_singleton_iff] at hx0  -- hx0 : x = 0
    rw [hx0, Nat.gcd_zero_left] at hggt     -- … dann ggT(0, p) = p = 1,
    exact hp.one_lt.ne' hggt                -- aber eine Primzahl ist > 1. Widerspruch.
  · -- "⊇": aus 0 < x < p folgt ggT(x, p) = 1.
    rintro ⟨hx, hx0⟩  -- Sei x < p und x ≠ 0.
    have hx' : x < p := hx  -- x ∈ ℤ_p heißt x < p
    have hx0' : x ≠ 0 := hx0  -- x ∉ {0} heißt x ≠ 0
    refine ⟨hx', ?_⟩  -- x < p haben wir; zu zeigen bleibt ggT(x, p) = 1
    -- p teilt x nicht (denn 0 < x < p), also sind p und x teilerfremd.
    have hndvd : ¬ p ∣ x := fun hdvd => absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    rw [Nat.gcd_comm]                       -- ggT(x, p) = ggT(p, x)
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hndvd  -- p prim und p ∤ x ⟹ ggT(p, x) = 1

/-- **Bemerkung.** `(ℤ_n^*, +)` ist keine Gruppe: das neutrale Element `0` fehlt.

**Abweichung vom Skript:** Voraussetzung `n > 1` ergänzt (für `n = 1` ist `ℤ_1^* = {0}` eine
Gruppe). Wir zeigen außerdem, dass ein neutrales Element zwangsläufig `0` sein müsste. -/
theorem ZnStern_add_keine_gruppe (n : ℕ) (hn : 1 < n) : ¬ IstGruppe (ZnStern n) (addMod n) := by
  intro hG                                  -- Angenommen, es wäre eine Gruppe.
  obtain ⟨e, he, hneutral, _⟩ := hG.G2_G3   -- neutrales Element e ∈ ℤ_n^*
  have h1 : (1 : ℕ) ∈ ZnStern n := ⟨hn, Nat.gcd_one_left n⟩  -- 1 ∈ ℤ_n^*
  have he1 : (e + 1) % n = 1 := (hneutral 1 h1).1  -- e + 1 ≡ 1 (mod n)
  have hen : e < n := he.1                  -- e < n
  -- Aus e < n und (e + 1) mod n = 1 folgt e = 0:
  have he0 : e = 0 := by
    by_cases hlt : e + 1 < n                -- Fallunterscheidung ("by_cases")
    · rw [Nat.mod_eq_of_lt hlt] at he1      -- Fall e + 1 < n: dann e + 1 = 1
      omega  -- e + 1 = 1 ⟹ e = 0
    · have heq : e + 1 = n := by omega      -- Fall e + 1 = n: dann (e+1) mod n = 0 ≠ 1
      rw [heq, Nat.mod_self] at he1  -- (e+1) mod n = n mod n = 0
      omega  -- 0 = 1 ist falsch – dieser Fall kann nicht eintreten
  rw [he0] at he                            -- also 0 ∈ ℤ_n^* …
  exact null_nicht_in_ZnStern n hn he       -- … Widerspruch zur vorigen Bemerkung.


/-! ### Lemma von Bézout

Das Skript verweist für den Beweis auf die Literatur und erklärt später mit dem
(erweiterten) Euklidischen Algorithmus, wie man `a` und `b` findet. Genau diese Idee
(„Rechnung des Euklidischen Algorithmus rückwärts einsetzen“) verwenden wir hier als Beweis:
Induktion über `y`, wobei `ggT(x, y) = ggT(y, x mod y)` der Schritt des Euklidischen Algorithmus ist. -/

/-- **Lemma von Bézout** (für natürliche Zahlen): Für `x, y ∈ ℕ₀` und `d = ggT(x, y)`
gibt es ganze Zahlen `a, b` mit `d = a·x + b·y`.

(`(x : ℤ)` ist die natürliche Zahl `x`, aufgefasst als ganze Zahl – nötig, weil `a, b`
negativ sein dürfen.)

**Abweichung vom Skript:** Das Skript verweist für den Beweis auf die Literatur. Wir beweisen das
Lemma per starker Induktion mit der Idee des (erweiterten) Euklidischen Algorithmus aus 7.2.1,
zunächst für `x, y ∈ ℕ₀`. -/
theorem bezout_nat (x y : ℕ) : ∃ a b : ℤ, (Nat.gcd x y : ℤ) = a * x + b * y := by
  -- Starke Induktion über y ("induction … using Nat.strong_induction_on": wir dürfen die
  -- Aussage für alle kleineren y' < y benutzen). `generalizing x`: x darf sich dabei ändern.
  induction y using Nat.strong_induction_on generalizing x with
  | _ y ih =>
    by_cases hy : y = 0  -- Fallunterscheidung: y = 0 oder y > 0
    · -- Fall y = 0: ggT(x, 0) = x = 1·x + 0·0.
      subst hy                              -- ersetze y überall durch 0 ("subst")
      refine ⟨1, 0, ?_⟩                     -- Wähle a = 1, b = 0.
      simp                                  -- ggT(x, 0) = x und 1·x + 0·0 = x
    · -- Fall y > 0: Euklid-Schritt x = q·y + r mit q = x / y, r = x mod y.
      -- Nach Induktionsannahme (r < y) gibt es a', b' mit ggT(y, r) = a'·y + b'·r.
      obtain ⟨a', b', hab⟩ := ih (x % y) (Nat.mod_lt x (by omega)) y
      -- Einsetzen von r = x − q·y ("Rückwärtsrechnung" im Skript):
      -- ggT(x, y) = ggT(y, r) = a'·y + b'·(x − q·y) = b'·x + (a' − b'·q)·y.
      refine ⟨b', a' - b' * (x / y : ℕ), ?_⟩
      -- Division mit Rest: r + y·q = x (als ganze Zahlen).
      have hdiv : ((x % y : ℕ) : ℤ) + (y : ℤ) * ((x / y : ℕ) : ℤ) = x := by
        exact_mod_cast Nat.mod_add_div x y  -- ("exact_mod_cast": wie exact, nur über ℕ→ℤ hinweg)
      -- ggT(x, y) = ggT(y, x mod y) (Euklid-Schritt, `Nat.gcd_rec` mit vertauschten Argumenten)
      have hggt : Nat.gcd x y = Nat.gcd y (x % y) := by
        rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec y x, Nat.gcd_comm]  -- Kommutativität des ggT und Euklid-Schritt
      calc (Nat.gcd x y : ℤ)  -- Gleichungskette wie im Skript
          = (Nat.gcd y (x % y) : ℤ) := by rw [hggt]
        _ = a' * y + b' * (x % y : ℕ) := hab
        _ = a' * y + b' * (x - y * (x / y : ℕ)) := by rw [← hdiv]; ring  -- r = x − y·q
        _ = b' * x + (a' - b' * (x / y : ℕ)) * y := by ring             -- umsortieren

/-- **Lemma von Bézout** (wie im Skript für ganze Zahlen): Seien `x, y ∈ ℤ` und `d = ggT(x, y)`.
Dann gibt es ganze Zahlen `a, b` mit `d = a·x + b·y`.

**Abweichung vom Skript:** Rückführung auf `bezout_nat` über die Beträge `|x|, |y|`
(wie in der Fußnote zum Euklidischen Algorithmus: „mit den Beträgen rechnen, Vorzeichen anpassen“). -/
theorem bezout (x y : ℤ) : ∃ a b : ℤ, (Int.gcd x y : ℤ) = a * x + b * y := by
  -- Wir wenden die ℕ-Version auf die Beträge |x|, |y| an (`Int.natAbs` = Betrag als nat. Zahl).
  obtain ⟨a, b, hab⟩ := bezout_nat x.natAbs y.natAbs
  -- Vorzeichen anpassen: |x| = sign(x)·x, also a·|x| = (a·sign(x))·x.
  refine ⟨a * x.sign, b * y.sign, ?_⟩
  rw [Int.gcd_eq_natAbs, hab, ← Int.sign_mul_self x, ← Int.sign_mul_self y]  -- ggT(x,y) = ggT(|x|,|y|) = a·|x| + b·|y|, und |x| = sign(x)·x
  ring                                      -- Umsortieren der Faktoren

/-- **Beispiel.** `ggT(15, 6) = 3 = 1·15 + (−2)·6`. -/
example : Int.gcd 15 6 = 3 ∧ (3 : ℤ) = 1 * 15 + (-2) * 6 := by decide

/-- **Beispiel.** `ggT(132, 123) = 3 = 14·132 + (−15)·123`. -/
example : Int.gcd 132 123 = 3 ∧ (3 : ℤ) = 14 * 132 + (-15) * 123 := by decide

/-! ### `(ℤ_n^*, ·)` ist eine abelsche Gruppe -/

/-- **Satz.** `(ℤ_n^*, ·)` mit der Multiplikation modulo `n` ist eine abelsche Gruppe.

**Abweichung vom Skript:** Wir setzen `n ≥ 2` voraus: für `n = 1` ist `ℤ_1 = {0}`, und das
Element `1` des Skripts liegt gar nicht in `ℤ_1`. Das Inverse `a mod n` ist zunächst eine ganze
Zahl und wird mit `Int.toNat` in `ℕ` zurückgeholt. -/
theorem ZnStern_mul_abelsche_gruppe (n : ℕ) (hn : 2 ≤ n) :
    IstAbelscheGruppe (ZnStern n) (mulMod n) := by
  refine { G0 := ?_, G1 := ?_, G2_G3 := ?_, G4 := ?_ }  -- Gruppenaxiome einzeln prüfen
  -- (G0): x, y teilerfremd zu n ⟹ x·y (und damit (x·y) mod n) teilerfremd zu n.
  · rintro x ⟨_, hx⟩ y ⟨_, hy⟩             -- Seien x, y ∈ ℤ_n^*, also ggT(x,n) = ggT(y,n) = 1.
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩    -- (x·y) mod n < n ist klar (Rest).
    -- Produkt teilerfremder Zahlen ist teilerfremd zu n:
    have hxy : Nat.gcd (x * y) n = 1 := Nat.Coprime.mul_left hx hy
    -- ggT((x·y) mod n, n) = ggT(n, x·y) = ggT(x·y, n) (Euklid-Schritt)
    show Nat.gcd ((x * y) % n) n = 1
    rw [← Nat.gcd_rec n (x * y), Nat.gcd_comm]  -- ggT((x·y) mod n, n) = ggT(x·y, n)
    exact hxy  -- = 1, siehe oben
  -- (G1): Die Multiplikation modulo n ist assoziativ.
  · intro x _ y _ z _
    show ((x * y) % n * z) % n = (x * ((y * z) % n)) % n  -- Zu zeigen, ausgeschrieben
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]  -- Reste weglassen, dann Assoziativität
  -- (G2): neutrales Element 1.
  · have h1 : (1 : ℕ) ∈ ZnStern n := ⟨by omega, Nat.gcd_one_left n⟩  -- 1 ∈ ℤ_n^*
    refine ⟨1, h1, ?_, ?_⟩  -- Wähle e = 1 ∈ ℤ_n^*
    · rintro x ⟨hx, _⟩                      -- Sei x ∈ ℤ_n^* (insb. x < n).
      constructor  -- zwei Teile: 1·x = x und x·1 = x
      · show (1 * x) % n = x  -- Zu zeigen: (1·x) mod n = x
        rw [Nat.one_mul, Nat.mod_eq_of_lt hx]  -- 1·x = x, x mod n = x
      · show (x * 1) % n = x  -- Zu zeigen: (x·1) mod n = x
        rw [Nat.mul_one, Nat.mod_eq_of_lt hx]  -- x·1 = x, x mod n = x
    -- (G3): Inverses mit dem Lemma von Bézout.
    · rintro x ⟨hxn, hx⟩                    -- Sei x ∈ ℤ_n^*, also ggT(x, n) = 1.
      -- Bézout: es gibt a, b mit a·x + b·n = 1.
      obtain ⟨a, b, hab⟩ := bezout_nat x n
      rw [hx, Nat.cast_one] at hab          -- hab : 1 = a·x + b·n
      -- Setze x⁻¹ = a mod n. (`Int.toNat` macht aus der ganzen Zahl a mod n ∈ {0,…,n-1}
      -- wieder eine natürliche Zahl.)
      set inv : ℕ := (a % (n : ℤ)).toNat with hinv_def
      have hn0 : (0 : ℤ) < n := by exact_mod_cast (show 0 < n by omega)  -- n > 0, auch als ganze Zahl
      have hinv : (inv : ℤ) = a % n := Int.toNat_of_nonneg (Int.emod_nonneg a hn0.ne')  -- a mod n ≥ 0, also ändert toNat nichts
      -- x · x⁻¹ ≡ 1 (mod n): (x·(a mod n)) mod n = (a·x + b·n) mod n = 1 mod n = 1.
      have hprod : (x * inv) % n = 1 := by
        have hZ : ((x : ℤ) * (inv : ℤ)) % n = 1 := by
          calc ((x : ℤ) * (inv : ℤ)) % n  -- Rechnung in ℤ
              = ((x : ℤ) * (a % n)) % n := by rw [hinv]
            _ = (a * x) % n := by
                rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm]  -- Rest weglassen
            _ = (a * x + b * n) % n := by rw [Int.add_mul_emod_self_right]  -- + b·n ändert den Rest nicht
            _ = 1 % n := by rw [← hab]
            _ = 1 := Int.emod_eq_of_lt (by norm_num) (by omega)  -- 1 < n
        exact_mod_cast hZ                    -- zurück von ℤ nach ℕ
      refine ⟨inv, ⟨?_, ?_⟩, ?_, ?_⟩  -- Wähle x⁻¹ = inv; zu zeigen: inv ∈ ℤ_n^* (zwei Teile) und beide Inversen-Gleichungen
      · -- x⁻¹ < n: a mod n ist ein Rest modulo n.
        have hlt : a % n < n := Int.emod_lt_of_pos a hn0
        omega  -- inv = a mod n < n
      · -- x⁻¹ und n sind teilerfremd: jeder gemeinsame Teiler d von x⁻¹ und n
        -- teilt (x · x⁻¹) mod n = 1.
        have hd1 : Nat.gcd inv n ∣ (x * inv) % n := by
          rw [Nat.dvd_mod_iff (Nat.gcd_dvd_right inv n)]  -- d | n, also: d | (… mod n) ↔ d | …
          exact Dvd.dvd.mul_left (Nat.gcd_dvd_left inv n) x  -- d | x⁻¹ ⟹ d | x · x⁻¹
        rw [hprod] at hd1                   -- d | 1
        exact Nat.dvd_one.mp hd1            -- also d = 1
      · exact hprod                         -- x · x⁻¹ ≡ 1
      · show (inv * x) % n = 1  -- Zu zeigen: (x⁻¹·x) mod n = 1
        rw [Nat.mul_comm]                   -- x⁻¹ · x = x · x⁻¹ ≡ 1
        exact hprod  -- siehe oben
  -- (G4): Kommutativität.
  · intro x _ y _
    show (x * y) % n = (y * x) % n  -- Zu zeigen, ausgeschrieben
    rw [Nat.mul_comm]  -- Kommutativität der Multiplikation


/-! ### 7.2.1 Der erweiterte Euklidische Algorithmus -/

/-- **Euklidischer Algorithmus** (Skript, Schritte 1–3): Teile `X` durch `Y` mit Rest,
`X = q·Y + r`. Ist `r = 0`, liefere `Y`; sonst mache mit `X := Y`, `Y := r` weiter.

**Abweichung vom Skript:** Das Skript setzt `y > 0` voraus. Damit Lean eine Funktion auf ganz `ℕ`
bekommt, liefern wir für `Y = 0` einfach `X` (das ist `ggT(X, 0)`). Die Zeilen `termination_by` /
`decreasing_by` beweisen (wie im Skript), dass der Algorithmus stoppt: `Y` wird echt kleiner,
denn der Rest `X mod Y` ist kleiner als `Y`. -/
def ggtEuklid (X Y : ℕ) : ℕ :=
  if Y = 0 then X
  else if X % Y = 0 then Y          -- Rest r = 0: Ergebnis ist Y
  else ggtEuklid Y (X % Y)          -- sonst: X := Y, Y := r
termination_by Y
decreasing_by exact Nat.mod_lt X (by omega)  -- r = X mod Y < Y

/-- **Beispiel.** `ggT(75, 48) = 3` mit dem Euklidischen Algorithmus
(`decide +kernel` lässt Lean den Algorithmus einfach ausführen). -/
example : ggtEuklid 75 48 = 3 := by decide +kernel

/-- Die Schritte aus dem Beispiel `ggT(75, 48)`: die Gleichungen `X = q·Y + r`. -/
example : 75 = 1 * 48 + 27 ∧ 48 = 1 * 27 + 21 ∧ 27 = 1 * 21 + 6 ∧ 21 = 3 * 6 + 3 ∧ 6 = 2 * 3 + 0 := by
  decide  -- alle 5 Gleichungen nachrechnen

/-- Kern des Beweises im Skript: Aus `X = q·Y + r` folgt, dass `X, Y` und `Y, r` dieselben
gemeinsamen Teiler haben („der ggT(X, Y) muss auch r teilen“). -/
theorem gemeinsame_teiler (X Y q r d : ℕ) (h : X = q * Y + r) :
    (d ∣ X ∧ d ∣ Y) ↔ (d ∣ Y ∧ d ∣ r) := by
  constructor                               -- zwei Richtungen
  · rintro ⟨hdX, hdY⟩                       -- "⟹": Es gelte d ∣ X und d ∣ Y.
    refine ⟨hdY, ?_⟩                        -- d ∣ Y haben wir; zu zeigen bleibt d ∣ r.
    have hr : r = X - q * Y := by omega     -- r = X − q·Y (umstellen)
    rw [hr]                                 -- ersetze r
    exact Nat.dvd_sub hdX (Dvd.dvd.mul_left hdY q)  -- d ∣ X und d ∣ q·Y ⟹ d ∣ X − q·Y
  · rintro ⟨hdY, hdr⟩                       -- "⟸": Es gelte d ∣ Y und d ∣ r.
    refine ⟨?_, hdY⟩                        -- zu zeigen bleibt d ∣ X
    rw [h]                                  -- X = q·Y + r
    exact Nat.dvd_add (Dvd.dvd.mul_left hdY q) hdr  -- d ∣ q·Y und d ∣ r ⟹ d ∣ q·Y + r

/-- Folgerung: Aus `X = q·Y + r` folgt `ggT(X, Y) = ggT(Y, r)` – man kann mit `Y, r` weitermachen. -/
theorem ggt_schritt (X Y q r : ℕ) (h : X = q * Y + r) : Nat.gcd X Y = Nat.gcd Y r := by
  -- Zwei Zahlen, die sich gegenseitig teilen, sind gleich ("apply" = "es genügt zu zeigen …").
  apply Nat.dvd_antisymm
  · -- ggT(X, Y) ist gemeinsamer Teiler von X, Y, also auch von Y, r, also teilt er ggT(Y, r).
    have h1 := (gemeinsame_teiler X Y q r (Nat.gcd X Y) h).1  -- (gemeinsame_teiler …).1 = Richtung „⟹“
      ⟨Nat.gcd_dvd_left X Y, Nat.gcd_dvd_right X Y⟩
    exact Nat.dvd_gcd h1.1 h1.2  -- also teilt ggT(X, Y) auch ggT(Y, r)
  · -- umgekehrt: ggT(Y, r) teilt Y und r, also auch X, also teilt er ggT(X, Y).
    have h1 := (gemeinsame_teiler X Y q r (Nat.gcd Y r) h).2  -- (gemeinsame_teiler …).2 = Richtung „⟸“
      ⟨Nat.gcd_dvd_left Y r, Nat.gcd_dvd_right Y r⟩
    exact Nat.dvd_gcd h1.1 h1.2  -- also teilt ggT(Y, r) auch ggT(X, Y)

/-- **Satz (Euklidischer Algorithmus).** Der Algorithmus berechnet den `ggT(x, y)`. -/
theorem ggtEuklid_korrekt (X Y : ℕ) : ggtEuklid X Y = Nat.gcd X Y := by
  -- Starke Induktion über Y (Y wird in jedem Schritt kleiner – genau das Terminierungsargument).
  induction Y using Nat.strong_induction_on generalizing X with
  | _ Y ih =>
    rw [ggtEuklid]                          -- Definition einmal aufklappen
    by_cases hY : Y = 0  -- Fallunterscheidung Y = 0 oder Y > 0
    · rw [if_pos hY, hY, Nat.gcd_zero_right]  -- Sonderfall Y = 0: ggT(X, 0) = X
    · rw [if_neg hY]                        -- Y > 0
      -- Division mit Rest: X = q·Y + r mit q = X / Y, r = X mod Y
      have hdiv : X = (X / Y) * Y + X % Y := by
        have hda := Nat.div_add_mod X Y     -- Y·q + r = X
        rw [Nat.mul_comm]  -- Reihenfolge der Faktoren tauschen
        omega  -- dann ist es lineare Arithmetik
      by_cases hr : X % Y = 0  -- Ist der Rest r = 0?
      · -- Schritt 3, Rest 0: Ergebnis Y. Tatsächlich ggT(X, Y) = ggT(Y, 0) = Y.
        rw [if_pos hr, ggt_schritt X Y (X / Y) (X % Y) hdiv, hr, Nat.gcd_zero_right]  -- Zweig „Ergebnis Y“; ggT(X,Y) = ggT(Y,0) = Y
      · -- Rest ≠ 0: weiter mit (Y, r); nach Induktionsannahme (r < Y) liefert das ggT(Y, r),
        -- und ggT(Y, r) = ggT(X, Y).
        rw [if_neg hr, ih (X % Y) (Nat.mod_lt X (by omega)) Y,
          ggt_schritt X Y (X / Y) (X % Y) hdiv]  -- ggT(Y, r) = ggT(X, Y)

/-- **Beispiel (Rückwärtseinsetzen).** `3 = r₅ = r₃ − 3·r₄ = … = (−7)·75 + 11·48`. -/
example : (3 : ℤ) = (48 - 1 * (75 - 1 * 48)) - 3 * ((75 - 1 * 48) - 1 * (48 - 1 * (75 - 1 * 48)))
    ∧ (48 - 1 * (75 - 1 * 48)) - 3 * ((75 - 1 * 48) - 1 * (48 - 1 * (75 - 1 * 48)))
      = (-7) * 75 + 11 * (48 : ℤ) := by
  norm_num  -- Zahlen ausrechnen

/-- **Erweiterter Euklidischer Algorithmus.** Ein Aufruf bekommt die Werte
`(r_{i-2}, s_{i-2}, t_{i-2})` und `(r_{i-1}, s_{i-1}, t_{i-1})`, berechnet
`q_i = ⌊r_{i-2} / r_{i-1}⌋` und `r_i = r_{i-2} − q_i·r_{i-1}` (ebenso `s_i`, `t_i`).
Ist `r_i = 0`, so ist die Ausgabe `(ggT, a, b) = (r_{i-1}, s_{i-1}, t_{i-1})`; sonst geht es mit
`i + 1` weiter. Gestartet wird mit `erwEuklid x 1 0 y 0 1`.

**Abweichung vom Skript:** Statt eines Index `i` übergeben wir die letzten zwei Zeilen der Tabelle
als Argumente; die `r_i` sind natürliche, die `s_i, t_i` ganze Zahlen. Für `r_{i-1} = 0` (nur
möglich, wenn schon `y = 0`, was das Skript ausschließt) wird `(r_{i-2}, s_{i-2}, t_{i-2})` geliefert. -/
def erwEuklid (r₀ : ℕ) (s₀ t₀ : ℤ) (r₁ : ℕ) (s₁ t₁ : ℤ) : ℕ × ℤ × ℤ :=
  if r₁ = 0 then (r₀, s₀, t₀)
  else
    let q := r₀ / r₁
    let r₂ := r₀ - q * r₁
    if r₂ = 0 then (r₁, s₁, t₁)
    else erwEuklid r₁ s₁ t₁ r₂ (s₀ - q * s₁) (t₀ - q * t₁)
termination_by r₁
decreasing_by
  -- r₂ = r₀ − q·r₁ ist der Rest r₀ mod r₁ und damit kleiner als r₁.
  have h1 := Nat.div_add_mod r₀ r₁
  have h2 := Nat.mod_lt r₀ (by omega : r₁ > 0)
  rw [Nat.mul_comm]
  omega

/-- **Beispiel.** Die Tabelle für `75` und `48` liefert `ggT(75, 48) = 3 = −7·75 + 11·48`. -/
example : erwEuklid 75 1 0 48 0 1 = (3, -7, 11) := by decide +kernel

/-- Invariante des erweiterten Euklidischen Algorithmus: Gilt für die beiden übergebenen Zeilen
`r_{i-2} = s_{i-2}·x + t_{i-2}·y` und `r_{i-1} = s_{i-1}·x + t_{i-1}·y`, dann ist die Ausgabe
`(d, a, b)` mit `d = ggT(r_{i-2}, r_{i-1})` und `d = a·x + b·y`.

(`.1` ist die erste Komponente des Tripels, `.2.1` die zweite, `.2.2` die dritte.) -/
theorem erwEuklid_invariante (x y r₀ r₁ : ℕ) (s₀ t₀ s₁ t₁ : ℤ)
    (h₀ : (r₀ : ℤ) = s₀ * x + t₀ * y) (h₁ : (r₁ : ℤ) = s₁ * x + t₁ * y) :
    (erwEuklid r₀ s₀ t₀ r₁ s₁ t₁).1 = Nat.gcd r₀ r₁ ∧
    ((erwEuklid r₀ s₀ t₀ r₁ s₁ t₁).1 : ℤ) =
      (erwEuklid r₀ s₀ t₀ r₁ s₁ t₁).2.1 * x + (erwEuklid r₀ s₀ t₀ r₁ s₁ t₁).2.2 * y := by
  -- Starke Induktion über r_{i-1} (wird in jedem Schritt kleiner).
  induction r₁ using Nat.strong_induction_on generalizing r₀ s₀ t₀ s₁ t₁ with
  | _ r₁ ih =>
    rw [erwEuklid]                          -- Definition einmal aufklappen
    by_cases hr₁ : r₁ = 0  -- Fallunterscheidung: r_{i-1} = 0?
    · -- Sonderfall r_{i-1} = 0: Ausgabe (r_{i-2}, s_{i-2}, t_{i-2}); ggT(r₀, 0) = r₀.
      rw [if_pos hr₁]  -- den „dann“-Zweig des if wählen
      exact ⟨by rw [hr₁, Nat.gcd_zero_right], h₀⟩  -- ggT(r₀, 0) = r₀ und h₀ ist die Darstellung
    · rw [if_neg hr₁]  -- r_{i-1} ≠ 0: „sonst“-Zweig
      -- r_{i-2} = q_i·r_{i-1} + r_i
      have hdiv : r₀ = (r₀ / r₁) * r₁ + (r₀ - r₀ / r₁ * r₁) := by
        have hle := Nat.div_mul_le_self r₀ r₁  -- q·r₁ ≤ r₀
        omega  -- lineare Arithmetik
      -- also ggT(r_{i-2}, r_{i-1}) = ggT(r_{i-1}, r_i)
      have hggt := ggt_schritt r₀ r₁ (r₀ / r₁) (r₀ - r₀ / r₁ * r₁) hdiv
      by_cases hr₂ : r₀ - r₀ / r₁ * r₁ = 0  -- Ist der neue Rest r_i = 0?
      · -- r_i = 0: Stopp, Ausgabe (r_{i-1}, s_{i-1}, t_{i-1}).
        -- ggT(r_{i-2}, r_{i-1}) = ggT(r_{i-1}, 0) = r_{i-1}, und h₁ ist die Darstellung.
        simp only [if_pos hr₂]              -- den if-Zweig auswählen ("simp only" = gezielt vereinfachen)
        rw [hggt, hr₂, Nat.gcd_zero_right]  -- ggT(r_{i-2}, r_{i-1}) = ggT(r_{i-1}, 0) = r_{i-1}
        exact ⟨rfl, h₁⟩                     -- ("rfl" = beide Seiten sind gleich)
      · -- r_i ≠ 0: weiter mit der nächsten Zeile.
        simp only [if_neg hr₂]  -- den „sonst“-Zweig auswählen
        -- r_i < r_{i-1} (Rest der Division)
        have hlt : r₀ - r₀ / r₁ * r₁ < r₁ := by
          have h1 := Nat.div_add_mod r₀ r₁  -- Division mit Rest: r₁·q + (r₀ mod r₁) = r₀
          have h2 := Nat.mod_lt r₀ (by omega : r₁ > 0)  -- r₀ mod r₁ < r₁
          rw [Nat.mul_comm]  -- Faktoren tauschen
          omega  -- lineare Arithmetik
        -- Die neue Zeile erfüllt die Invariante:
        -- r_i = r_{i-2} − q·r_{i-1} = (s_{i-2} − q·s_{i-1})·x + (t_{i-2} − q·t_{i-1})·y.
        have h₂ : ((r₀ - r₀ / r₁ * r₁ : ℕ) : ℤ)
            = (s₀ - (r₀ / r₁ : ℕ) * s₁) * x + (t₀ - (r₀ / r₁ : ℕ) * t₁) * y := by
          rw [Nat.cast_sub (Nat.div_mul_le_self r₀ r₁), Nat.cast_mul, h₀, h₁]  -- Casts auflösen, Darstellungen h₀, h₁ einsetzen
          ring                              -- Ausmultiplizieren und zusammenfassen
        -- Induktionsannahme für (r_{i-1}, r_i) anwenden:
        obtain ⟨hg, hlin⟩ := ih _ hlt r₁ s₁ t₁ _ _ h₁ h₂
        rw [hggt]                           -- ggT(r_{i-2}, r_{i-1}) = ggT(r_{i-1}, r_i)
        exact ⟨hg, hlin⟩  -- beide Behauptungen

/-- **Satz (Erweiterter Euklidischer Algorithmus).** Für `x, y ∈ ℕ` liefert
`erwEuklid x 1 0 y 0 1 = (d, a, b)` den `d = ggT(x, y)` und es gilt `d = a·x + b·y`. -/
theorem erweiterter_euklid (x y : ℕ) :
    (erwEuklid x 1 0 y 0 1).1 = Nat.gcd x y ∧
    ((erwEuklid x 1 0 y 0 1).1 : ℤ) =
      (erwEuklid x 1 0 y 0 1).2.1 * x + (erwEuklid x 1 0 y 0 1).2.2 * y := by
  -- Startzeilen: r₀ = x = 1·x + 0·y und r₁ = y = 0·x + 1·y erfüllen die Invariante.
  apply erwEuklid_invariante
  · ring                                    -- x = 1·x + 0·y
  · ring                                    -- y = 0·x + 1·y

/-! ### Die Eulersche Funktion und der Satz von Euler -/

/-- **Definition.** Die Eulersche Funktion: `φ(n) = |ℤ_n^*|` (Anzahl der Elemente). -/
def phi (n : ℕ) : ℕ := (ZnSternFin n).card

/-- Zusatz: Unser `phi` ist Mathlibs `Nat.totient`. -/
theorem phi_eq_totient (n : ℕ) : phi n = Nat.totient n := by
  rw [phi, ZnSternFin, Nat.totient_eq_card_coprime]  -- beide Definitionen einsetzen
  congr 1                                   -- es genügt: die gezählten Mengen sind gleich
  apply Finset.filter_congr                 -- dafür: gleiche Auswahlbedingung für jedes x
  intro x _  -- Sei x beliebig
  exact Nat.coprime_comm                    -- ggT(x, n) = 1 ↔ ggT(n, x) = 1

example : phi 15 = 8 := by decide

/-- Für eine Primzahl `p` ist `φ(p) = p − 1`.

**Abweichung vom Skript:** Der Beweis benutzt Mathlibs `Nat.totient_prime` (das Skript nennt den
Wert nur in der Bemerkung zu `ℤ_p^* = ℤ_p \ {0}`). -/
theorem phi_prim (p : ℕ) (hp : p.Prime) : phi p = p - 1 := by
  rw [phi_eq_totient, Nat.totient_prime hp]  -- φ(p) = totient(p) = p − 1

/-- **Bemerkung.** Für Primzahlen `p ≠ q` gilt `φ(p·q) = (p − 1)·(q − 1)`.

**Abweichung vom Skript:** Das Skript gibt keinen Beweis; wir verwenden Mathlibs
`Nat.totient_mul` (φ ist multiplikativ für teilerfremde Zahlen) und `Nat.totient_prime`. -/
theorem phi_prim_mul (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    phi (p * q) = (p - 1) * (q - 1) := by
  rw [phi_eq_totient, Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq),
    Nat.totient_prime hp, Nat.totient_prime hq]  -- φ(pq) = φ(p)·φ(q) = (p−1)(q−1)

/-- **Satz von Euler.** Für alle `x ∈ ℤ_n^*` gilt `x^φ(n) ≡ 1 mod n`.
(`a ≡ b [MOD n]` ist Leans Schreibweise für `a ≡ b mod n`.)

**Abweichung vom Skript:** Das Skript verweist für den Beweis auf die Literatur; wir verwenden
Mathlibs Satz `Nat.ModEq.pow_totient`. -/
theorem satz_von_euler (n x : ℕ) (hx : x ∈ ZnStern n) : x ^ phi n ≡ 1 [MOD n] := by
  rw [phi_eq_totient]  -- φ = totient
  exact Nat.ModEq.pow_totient hx.2  -- Satz von Euler aus Mathlib (ggT(x, n) = 1)

/-- Zusatz: Der Satz von Euler gilt auch für `x ≥ n`, wenn nur `ggT(x, n) = 1` ist
(man rechnet mit `x mod n ∈ ℤ_n^*`). Wird im RSA-Beweis gebraucht. -/
theorem euler_allg (n x : ℕ) (hn : 0 < n) (hx : Nat.gcd x n = 1) : x ^ phi n ≡ 1 [MOD n] := by
  -- x mod n liegt in ℤ_n^*:
  have hmod : x % n ∈ ZnStern n := by
    refine ⟨Nat.mod_lt x hn, ?_⟩            -- Rest < n
    rw [← Nat.gcd_rec n x, Nat.gcd_comm]    -- ggT(x mod n, n) = ggT(x, n)
    exact hx  -- = 1 nach Voraussetzung
  calc x ^ phi n ≡ (x % n) ^ phi n [MOD n] := Nat.ModEq.pow _ (Nat.mod_modEq x n).symm  -- Kette von Kongruenzen
                                            -- Rest vorher bilden ändert nichts
    _ ≡ 1 [MOD n] := satz_von_euler n (x % n) hmod  -- Satz von Euler

/-! ### 7.2.2 Eine Anwendung aus der Kryptographie: Die RSA-Verschlüsselung -/

/-- **RSA, Fall 2** im Beweis: `x` ist durch `q`, aber nicht durch `p` teilbar. Dann gilt
`x^(k·φ(n)+1) ≡ x mod n` mit `n = p·q`, `φ(n) = (p−1)(q−1)`.

**Abweichung vom Skript:** Das Skript zeigt `(1 + ℓp)^m = 1 + p·t` durch Ausmultiplizieren.
Wir erhalten dasselbe `t` direkt aus `x^(k·φ(n)) ≡ 1^… = 1 mod p` (Potenzieren einer Kongruenz).
Fall 3 („analog mit p und q vertauscht“) erledigen wir durch Aufruf dieses Lemmas mit
vertauschten Rollen. -/
theorem rsa_fall2 (p q x k : ℕ) (hp : p.Prime) (hqx : q ∣ x) (hpx : ¬ p ∣ x) :
    x ^ (k * ((p - 1) * (q - 1)) + 1) ≡ x [MOD p * q] := by
  -- Satz von Euler für p: x^(p−1) ≡ 1 mod p (denn φ(p) = p − 1 und p ∤ x).
  have hxp : x ^ (p - 1) ≡ 1 [MOD p] := by
    rw [← phi_prim p hp]  -- p − 1 = φ(p)
    apply euler_allg p x hp.pos  -- Euler (allgemein) – zu zeigen bleibt ggT(x, p) = 1
    rw [Nat.gcd_comm]  -- ggT(x, p) = ggT(p, x)
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hpx  -- p prim und p ∤ x ⟹ teilerfremd
  -- Damit auch x^(k·φ(n)) = (x^(p−1))^((q−1)k) ≡ 1 mod p.
  have hm : x ^ (k * ((p - 1) * (q - 1))) ≡ 1 [MOD p] := by
    calc x ^ (k * ((p - 1) * (q - 1))) = (x ^ (p - 1)) ^ ((q - 1) * k) := by
            rw [← pow_mul]                  -- Potenzgesetz (a^m)^n = a^(m·n)
            congr 1                         -- gleiche Basis: nur Exponenten vergleichen
            ring  -- Exponenten umsortieren
      _ ≡ 1 ^ ((q - 1) * k) [MOD p] := Nat.ModEq.pow _ hxp
      _ = 1 := one_pow _
  -- D.h. es gibt t mit x^(k·φ(n)) − 1 = p·t (in ℤ gerechnet, wegen der Subtraktion).
  have ht : (p : ℤ) ∣ (x : ℤ) ^ (k * ((p - 1) * (q - 1))) - 1 := by
    have hdvd := Nat.modEq_iff_dvd.1 hm.symm  -- Kongruenz als Teilbarkeit
    push_cast at hdvd                       -- Casts ℕ → ℤ nach innen schieben
    exact hdvd  -- genau das gesuchte t
  obtain ⟨t, ht⟩ := ht  -- t mit x^(kφ(n)) − 1 = p·t
  -- q ∣ x: x = q·c
  obtain ⟨c, hc⟩ := hqx
  -- Zu zeigen: n = p·q teilt x^(kφ(n)+1) − x.
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd]  -- Kongruenz als Teilbarkeit: n ∣ x^(…) − x
  push_cast  -- Casts ℕ → ℤ nach innen
  rw [pow_succ]                             -- x^(m+1) = x^m · x
  refine ⟨c * t, ?_⟩                        -- der Faktor ist c·t
  calc (x : ℤ) ^ (k * ((p - 1) * (q - 1))) * x - x  -- Gleichungskette
      = x * ((x : ℤ) ^ (k * ((p - 1) * (q - 1))) - 1) := by ring  -- x ausklammern
    _ = x * (p * t) := by rw [ht]           -- x(1 + pt) − x = x·p·t
    _ = (q * c) * (p * t) := by rw [hc]; push_cast; ring  -- x = q·c
    _ = p * q * (c * t) := by ring          -- also durch n = p·q teilbar

/-- **Satz.** Das RSA-Verfahren ist korrekt: `(x^a)^b ≡ x mod n`, wobei `n = p·q` für Primzahlen
`p ≠ q` und `a·b ≡ 1 mod φ(n)` mit `φ(n) = (p−1)(q−1)`.

**Abweichung vom Skript:** Die Voraussetzung `x < n` wird für die Kongruenz nicht gebraucht
(sie kommt erst in `rsa_entschluesseln` vor). Die Fallunterscheidung ist nach `p ∣ x`, `q ∣ x`
organisiert; „x und n teilerfremd“ ist der Fall `p ∤ x` und `q ∤ x`. -/
theorem rsa_korrekt (p q a b x : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hab : a * b ≡ 1 [MOD (p - 1) * (q - 1)]) : (x ^ a) ^ b ≡ x [MOD p * q] := by
  have hp2 := hp.two_le                     -- p ≥ 2
  have hq2 := hq.two_le                     -- q ≥ 2
  -- φ(n) ≥ 2 (da p ≠ q, ist eine der beiden Primzahlen ≥ 3); nötig, damit 1 mod φ(n) = 1.
  have hφ : 2 ≤ (p - 1) * (q - 1) := by
    rcases Nat.lt_or_gt_of_ne hpq with h | h  -- Fall p < q oder p > q ("rcases" = Fallunterscheidung)
    · calc 2 = 1 * 2 := by norm_num  -- p < q: q ≥ 3
        _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
    · calc 2 = 2 * 1 := by norm_num  -- p > q: p ≥ 3
        _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
  -- a·b ≡ 1 mod φ(n): es gibt k mit a·b = k·φ(n) + 1.
  obtain ⟨k, hk⟩ : ∃ k, a * b = k * ((p - 1) * (q - 1)) + 1 := by
    refine ⟨a * b / ((p - 1) * (q - 1)), ?_⟩  -- k = ⌊a·b / φ(n)⌋
    have h1 : a * b % ((p - 1) * (q - 1)) = 1 := by
      rw [hab]                              -- (a·b) mod φ(n) = 1 mod φ(n)
      exact Nat.mod_eq_of_lt (by omega)     -- = 1, da φ(n) ≥ 2
    have h2 := Nat.div_add_mod (a * b) ((p - 1) * (q - 1))  -- Division mit Rest
    rw [h1] at h2  -- Rest einsetzen
    rw [Nat.mul_comm (a * b / _)]  -- Faktoren tauschen
    omega  -- lineare Arithmetik
  -- (x^a)^b = x^(a·b) = x^(k·φ(n) + 1)
  rw [← pow_mul, hk]
  by_cases hpx : p ∣ x  -- Fallunterscheidung: p ∣ x?
  · by_cases hqx : q ∣ x  -- Fallunterscheidung: q ∣ x?
    · -- Fall 1: x ist durch n teilbar: x ≡ 0, also x^(ab) ≡ 0 ≡ x mod n.
      have hnx : p * q ∣ x :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 hpq) hpx hqx  -- p, q teilerfremd (verschiedene Primzahlen) ⟹ p·q ∣ x
      have hx0 : x ≡ 0 [MOD p * q] := Nat.modEq_zero_iff_dvd.2 hnx  -- x ≡ 0 mod n
      calc x ^ (k * ((p - 1) * (q - 1)) + 1) ≡ 0 ^ (k * ((p - 1) * (q - 1)) + 1) [MOD p * q] :=  -- Potenzieren der Kongruenz
            Nat.ModEq.pow _ hx0
        _ = 0 := by rw [zero_pow (Nat.succ_ne_zero _)]  -- 0^(m+1) = 0
        _ ≡ x [MOD p * q] := hx0.symm
    · -- Fall 3: p ∣ x, q ∤ x – wie Fall 2 mit vertauschten Rollen von p und q.
      rw [Nat.mul_comm p q, Nat.mul_comm (p - 1) (q - 1)]  -- n = q·p und φ(n) = (q−1)(p−1)
      exact rsa_fall2 q p x k hq hpx hqx  -- Fall 2 mit vertauschten Rollen
  · by_cases hqx : q ∣ x  -- Fallunterscheidung: q ∣ x?
    · -- Fall 2: q ∣ x, p ∤ x.
      exact rsa_fall2 p q x k hp hqx hpx  -- Hilfslemma Fall 2
    · -- Hauptfall: x und n teilerfremd – Satz von Euler, Schritt (1) im Skript.
      have hcop : Nat.gcd x (p * q) = 1 := by
        apply Nat.Coprime.mul_right         -- teilerfremd zu p und zu q ⟹ zu p·q
        · exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpx)  -- p ∤ x ⟹ ggT(x, p) = 1
        · exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqx)  -- q ∤ x ⟹ ggT(x, q) = 1
      have heuler : x ^ ((p - 1) * (q - 1)) ≡ 1 [MOD p * q] := by
        rw [← phi_prim_mul p q hp hq hpq]   -- (p−1)(q−1) = φ(n)
        exact euler_allg (p * q) x (Nat.mul_pos hp.pos hq.pos) hcop  -- Satz von Euler für x und n
      calc x ^ (k * ((p - 1) * (q - 1)) + 1)  -- Gleichungskette aus dem Skript
          = (x ^ ((p - 1) * (q - 1))) ^ k * x := by rw [pow_succ, ← pow_mul, Nat.mul_comm k]
        _ ≡ 1 ^ k * x [MOD p * q] := Nat.ModEq.mul_right _ (Nat.ModEq.pow _ heuler)  -- (1)
        _ = x := by rw [one_pow, one_mul]

/-- Folgerung: Entschlüsseln liefert die Nachricht zurück: Ist `x < n` und `y = x^a mod n`,
so ist `y^b mod n = x`. -/
theorem rsa_entschluesseln (p q a b x : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hab : a * b ≡ 1 [MOD (p - 1) * (q - 1)]) (hx : x < p * q) :
    (x ^ a % (p * q)) ^ b % (p * q) = x := by
  -- y^b = (x^a mod n)^b ≡ (x^a)^b ≡ x mod n, und x mod n = x wegen x < n.
  have hy : (x ^ a % (p * q)) ^ b ≡ x [MOD p * q] :=
    (Nat.ModEq.pow b (Nat.mod_modEq (x ^ a) (p * q))).trans (rsa_korrekt p q a b x hp hq hpq hab)  -- y^b ≡ (x^a)^b ≡ x mod n
  rw [hy]                                   -- `≡ [MOD n]` heißt: gleiche Reste
  exact Nat.mod_eq_of_lt hx  -- x mod n = x, da x < n

/-- **Beispiel.** `p = 3`, `q = 11`, `n = 33`, `φ(n) = 20`, `a = 3`, `b = 7` (`3·7 = 21 ≡ 1`).
Nachricht `x = 4`: verschlüsselt `y = 4^3 mod 33 = 31`, entschlüsselt `31^7 mod 33 = 4`. -/
example : 3 * 7 % 20 = 1 ∧ 4 ^ 3 % 33 = 31 ∧ 31 ^ 7 % 33 = 4 := by decide

/-! ## 7.3 Körper -/

/-- **Definition (Körper)**, in der alternativen Form des Skripts: `(K, +, ∘)` ist ein Körper,
wenn `(K, +)` eine abelsche Gruppe mit neutralem Element `0` ist, `(K \ {0}, ∘)` eine abelsche
Gruppe ist und die Distributivgesetze gelten.

**Abweichung vom Skript:** Wir nehmen die „alternative“ Definition (über Gruppen) statt der
Aufzählung 1.–5., damit wir die Gruppensätze von oben wiederverwenden können. Zusätzlich verlangen
wir, dass `∘` auf ganz `K` abgeschlossen ist (Punkt 1 der ersten Definition). `1 ≠ 0` steckt darin,
dass `K \ {0}` als Gruppe ein neutrales Element hat. Das Nullelement `null` wird explizit übergeben. -/
structure IstKoerper {α : Type} (K : Set α) (add mul : α → α → α) (null : α) : Prop where
  /-- `(K, +)` ist eine abelsche Gruppe -/
  add_gruppe : IstAbelscheGruppe K add
  /-- `0 ∈ K` -/
  null_mem : null ∈ K
  /-- `0` ist das neutrale Element von `+` -/
  null_neutral : IstNeutral K add null
  /-- `∘` ist abgeschlossen auf `K` -/
  mul_abgeschlossen : ∀ x ∈ K, ∀ y ∈ K, mul x y ∈ K
  /-- `(K \ {0}, ∘)` ist eine abelsche Gruppe -/
  mul_gruppe : IstAbelscheGruppe (K \ {null}) mul
  /-- Distributivgesetz `x ∘ (y + z) = x ∘ y + x ∘ z` -/
  distrib_links : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, mul x (add y z) = add (mul x y) (mul x z)
  /-- Distributivgesetz `(x + y) ∘ z = x ∘ z + y ∘ z` -/
  distrib_rechts : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, mul (add x y) z = add (mul x z) (mul y z)

/-- **Beispiel.** `ℚ`, `ℝ` und `ℂ` sind Körper (in Mathlib als Typklasse `Field`;
`inferInstance` = „Lean kennt das schon“). -/
example : Field ℚ := inferInstance
noncomputable example : Field ℝ := inferInstance
noncomputable example : Field ℂ := inferInstance

/-- **Satz.** `ℤ_p` mit Addition und Multiplikation modulo `p` ist genau dann ein Körper,
wenn `p` eine Primzahl ist.

**Abweichung vom Skript:** Wir setzen `p ≥ 2` voraus (für `p = 1` ist `ℤ_1 = {0}` kein Körper und
`1` keine Primzahl; das Skript betrachtet diesen Fall nicht). Für die Gegenrichtung nutzen wir
Mathlibs `Nat.exists_dvd_of_not_prime2`, um einen echten Teiler `q₁` von `p` zu bekommen. -/
theorem zp_koerper_iff (p : ℕ) (hp : 2 ≤ p) :
    IstKoerper (Zn p) (addMod p) (mulMod p) 0 ↔ p.Prime := by
  constructor  -- zwei Richtungen
  · -- "⟹": Ist p keine Primzahl, so ist ℤ_p nicht nullteilerfrei.
    intro hK                                -- ℤ_p sei ein Körper.
    by_contra hnp                           -- Annahme (für Widerspruch): p ist keine Primzahl.
    -- Dann p = q₁·q₂ mit 2 ≤ q₁ < p.
    obtain ⟨q₁, hq₁p, hq₁2, hq₁lt⟩ := Nat.exists_dvd_of_not_prime2 hp hnp
    obtain ⟨q₂, hq₂⟩ := hq₁p                -- q₁ ∣ p heißt p = q₁·q₂
    have hq₂pos : 0 < q₂ := by              -- q₂ > 0, sonst wäre p = 0
      rcases Nat.eq_zero_or_pos q₂ with h | h  -- q₂ = 0 oder q₂ > 0
      · rw [h, Nat.mul_zero] at hq₂  -- q₂ = 0 ⟹ p = 0
        omega  -- Widerspruch zu p ≥ 2
      · exact h  -- q₂ > 0
    have hq₂lt : q₂ < p := by               -- q₂ < q₁·q₂ = p, da q₁ ≥ 2
      rw [hq₂]  -- p = q₁·q₂
      calc q₂ = 1 * q₂ := (Nat.one_mul q₂).symm  -- Abschätzung
        _ < q₁ * q₂ := Nat.mul_lt_mul_of_pos_right (by omega) hq₂pos
    -- q₁, q₂ ∈ ℤ_p \ {0}
    have hmem₁ : q₁ ∈ Zn p \ {0} := ⟨hq₁lt, by simp; omega⟩
    have hmem₂ : q₂ ∈ Zn p \ {0} := ⟨hq₂lt, by simp; omega⟩  -- 0 < q₂ < p (ebenso 2 ≤ q₁ < p)
    -- (G0) in (ℤ_p \ {0}, ·): q₁ · q₂ mod p müsste in ℤ_p \ {0} liegen …
    have hprod := hK.mul_gruppe.G0 q₁ hmem₁ q₂ hmem₂
    -- … aber q₁ · q₂ ≡ p ≡ 0 mod p.
    have hnull : mulMod p q₁ q₂ = 0 := by
      show (q₁ * q₂) % p = 0  -- Zu zeigen, ausgeschrieben
      rw [← hq₂, Nat.mod_self]  -- q₁·q₂ = p, p mod p = 0
    rw [hnull] at hprod  -- also 0 ∈ ℤ_p \ {0}
    exact hprod.2 rfl                       -- 0 ∉ ℤ_p \ {0}: Widerspruch
  · -- "⟸": p prim. Die Gruppen kennen wir schon, ℤ_p^* = ℤ_p \ {0}.
    intro hprim  -- p sei prim
    refine { add_gruppe := zn_add_gruppe p (by omega), null_mem := ?_, null_neutral := ?_,
             mul_abgeschlossen := ?_, mul_gruppe := ?_, distrib_links := ?_,
             distrib_rechts := ?_ }  -- (ℤ_p, +) abelsche Gruppe kennen wir; die übrigen Punkte einzeln
    · show 0 < p                            -- 0 ∈ ℤ_p
      omega  -- p ≥ 2 > 0
    · intro x hx                            -- 0 ist neutral bzgl. + (wie in zn_add_gruppe)
      have hx' : x < p := hx  -- x ∈ ℤ_p heißt x < p
      constructor  -- zwei Teile
      · show (0 + x) % p = x  -- Zu zeigen: (0 + x) mod p = x
        rw [Nat.zero_add, Nat.mod_eq_of_lt hx']  -- 0 + x = x, x mod p = x
      · show (x + 0) % p = x  -- Zu zeigen: (x + 0) mod p = x
        rw [Nat.add_zero, Nat.mod_eq_of_lt hx']  -- x + 0 = x, x mod p = x
    · intro x _ y _                         -- · ist abgeschlossen: Rest < p
      exact Nat.mod_lt _ (by omega)  -- Rest < p
    · -- (ℤ_p \ {0}, ·) = (ℤ_p^*, ·) ist eine abelsche Gruppe.
      rw [← ZnStern_prim p hprim]  -- ℤ_p \ {0} = ℤ_p^*
      exact ZnStern_mul_abelsche_gruppe p hp  -- (ℤ_p^*, ·) ist abelsche Gruppe (Satz oben)
    · intro x _ y _ z _                     -- Distributivgesetz links, modulo p
      show (x * ((y + z) % p)) % p = ((x * y) % p + (x * z) % p) % p  -- Zu zeigen, ausgeschrieben
      rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]  -- Rest weglassen, ausmultiplizieren
    · intro x _ y _ z _                     -- Distributivgesetz rechts, modulo p
      show (((x + y) % p) * z) % p = ((x * z) % p + (y * z) % p) % p  -- Zu zeigen, ausgeschrieben
      rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]  -- Rest weglassen, ausmultiplizieren

/-- **Beispiel.** `ℤ_2` und `ℤ_3` sind Körper. -/
example : IstKoerper (Zn 2) (addMod 2) (mulMod 2) 0 :=
  (zp_koerper_iff 2 le_rfl).2 Nat.prime_two
example : IstKoerper (Zn 3) (addMod 3) (mulMod 3) 0 :=
  (zp_koerper_iff 3 (by norm_num)).2 Nat.prime_three

/-- Zusatz: Mathlib kennt `ℤ_p` als Typ `ZMod p`; für Primzahlen `p` ist es ein Körper. -/
example (p : ℕ) [Fact p.Prime] : Field (ZMod p) := inferInstance

-- Skript: Satz „Es gibt genau dann einen endlichen Körper mit q Elementen, wenn q = pⁿ“ –
-- nicht formalisiert, weil der Beweis weit über das Skript hinausgeht (das Skript beweist ihn
-- nicht). In Mathlib: `GaloisField p n` mit `GaloisField.card` und `FiniteField.card`.

/-! ## 7.4 Ausblick: Anwendungen in der Informatik

Rein beschreibender Abschnitt (MapReduce, Matrizengruppen, AES, Reed-Solomon) – nicht formalisiert. -/

/-! ## 7.5 Schlussbemerkungen

Literaturhinweise – nichts zu formalisieren. -/

end Algebra
end DiskreteStrukturen
