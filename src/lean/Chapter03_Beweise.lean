import Mathlib

/-!
# Kapitel 3: Beweise und Beweisen

Diese Datei formalisiert die Sätze und Beispiele des Skript-Kapitels „Beweise und Beweisen“.
Gerade in diesem Kapitel geht es um die *Beweistechniken* selbst. Die Lean-Beweise sind daher
so geschrieben, dass man die jeweilige Technik wiedererkennt:

* direkter Beweis: Voraussetzung mit `intro` annehmen, dann umformen,
* Kontraposition: `contrapose`,
* Widerspruchsbeweis: `by_contra` bzw. `intro` bei einem Ziel der Form `¬ …`,
* Äquivalenz: `constructor` (beide Richtungen),
* Fallunterscheidung: `rcases … with h₁ | h₂`,
* vollständige Induktion (auch mit Startwert und als starke Induktion): wir formulieren die
  Beweisprinzipien des Skripts als eigene Sätze und wenden sie dann mit `apply` an,
* strukturelle Induktion: `induction a with …` über einen selbst definierten Datentyp.

Grundlagen zum Lesen von Lean-Beweisen stehen im Spickzettel in `Chapter01_Einleitung.lean`.

## Abweichungen vom Skript

* ℕ beginnt in Lean bei 0; „n ∈ ℕ“ des Skripts wird zu `n ≥ 1` (`vollstaendige_induktion`, `gauss_summe`, …).
* „gerade“ = `2 ∣ n`, „ungerade“ = „nicht gerade“ (`gerade`, `ungerade`).
* Kontraposions-Aufgabe nur für `n` gezeigt (unbenanntes `example` zu `¬ 3 ∣ n * m → ¬ 3 ∣ n`).
* √2: „rational“ direkt als gekürzter Bruch formuliert, Mathlib-Lemma für „p² gerade ⇒ p gerade“
  (`wurzel_zwei_nicht_rational`).
* Äquivalenzbeispiel per `linarith` statt mit dem `k`-Argument (`positiv_iff_negation_negativ`).
* Abgeschnittene Subtraktion in ℕ, Voraussetzung `n > 1` unbenutzt (`vielfaches_von_drei`).
* Schubfachprinzip: Kategorien als Funktion, Mathlib-Lemmas für das Zählen
  (`schubfachprinzip`, `schubfachprinzip_verallgemeinert`).
* Sechs Zahlen als `Fin 6 → ℕ`, Differenz in ℤ (`sechs_zahlen_differenz`).
* Summenzeichen als eigene rekursive Funktion mit Werten in ℕ (`summe`).
* Gauß als `2 · ∑ = (n+1) · n` statt Division (`gauss_summe`; mit `/2`: `gauss_summe'`).
* `2i - 1` als abgeschnittene Subtraktion (`summe_ungerade`).
* Aufgabe `∑ 2^i` als `… + 1 = 2^{n+1}` mit `Finset.range` (unbenanntes `example`).
* `|𝒫(M)| = 2^|M|` mit `Finset` und Mathlib-Lemmas zu Potenzmenge/Anzahl (`anzahl_teilmengen`).
* Starke Induktion mit `i < n` statt `i ≤ n - 1`, begründet über `Nat.strong_induction_on` (`starke_induktion`).
* `fib 0 := 0`, Fall `n > 2` als `n = k + 3` (`fib`, `binet`).
* Arithmetische Ausdrücke mit einem Konstruktor `bin a op b` (`AExpr`); Satz über genaue Anzahl
  bewiesen (`AExpr.mindestens_n_plus_1_zahlen`).
* Binärbäume ohne Eindeutigkeitsbedingung der Knoten (`BBaum`); Tiefe nur für Blätter (`BBaum.blattTiefen`);
  Knotenzahl als `K + 1 = 2^h` (`BBaum.anzahlKnoten_vollstaendig`).

## Nicht formalisiert

* Der „falsche Beweis“, dass alle Zahlen ab 3 ungerade sind – es geht gerade um einen fehlerhaften
  Beweis; nur das Gegenbeispiel `n = 4` ist als `example` aufgenommen.
* Konvergenz von `fib(n+1)/fib(n)` gegen φ und die geometrische Deutung des goldenen Schnitts –
  im Skript ohne Beweis bzw. als Bild.
* Rein informelle Teile: Aufbau mathematischer Texte, Socken-Beispiel, Aufgaben zu Wochentagen und Tauben,
  Satz des Pythagoras (nur als Beispiel für die Wenn-Dann-Form).

## Zusätze (nicht im Skript)

* `summe_eq_finset_sum`: unsere Summe stimmt mit Mathlibs `∑ i ∈ Finset.Icc 1 n` überein.
* `gauss_summe'`: Gaußsche Summenformel mit Division.
* `fib_rekursion`: Rekursionsgleichung in der Skript-Form `fib(n) = fib(n-1) + fib(n-2)`.
* `phi`, `psi`, `wurzel5_quadrat`, `wurzel5_ne_null`, `phi_quadrat`, `psi_quadrat`: Hilfsdefinitionen
  und Hilfssätze für die Binet-Formel.
* `AExpr.anzahlZahlen_eq`: genaue Anzahl der Zahlen in einem Ausdruck.
* `BBaum.tiefstes_blatt`, `BBaum.vollstaendig_teilbaeume`, `BBaum.anzahlKnoten_vollstaendig'`:
  Hilfssätze bzw. Skript-Form beim Binärbaum-Satz.
* Kleine `example`s: Gegenbeispiel `n² + n + 41`, Spezialfall `n₀ = 1` der Induktion mit Startwert,
  Gegenbeispiel `n = 4`, Rechenbeispiele zu `summe`, `fib`, `AExpr` und den Beispielbäumen.

Notation: `⟨a, b⟩` baut einen Beweis von `A ∧ B` bzw. von `∃ x, P x` (Zeuge `a`, Begründung `b`);
`fun x => …` ist die Funktion `x ↦ …`; `h.mp`/`h.mpr` benutzt eine Äquivalenz `h : A ↔ B` von
links nach rechts bzw. von rechts nach links; `·` markiert den Beweis eines Teilziels.

## In diesem Kapitel verwendete Lean-Taktiken (eine Zeile Erklärung pro Taktik)

* `intro h` – „Sei … gegeben“ bzw. „Wir nehmen an, dass … gilt (Annahme `h`)“.
* `exact h` – „Das ist genau `h`.“ Das Ziel wird mit einem fertigen Beweisstück geschlossen.
* `apply S` – „Wegen Satz `S` genügt es zu zeigen …“ (rückwärts schließen).
* `have h : A := …` – Zwischenbehauptung `A` aufstellen, beweisen und `h` nennen.
* `show A` – „Zu zeigen ist A“ (macht das Ziel nur lesbar).
* `obtain ⟨k, hk⟩ := h` – packt ein `∃` (oder `∧`) aus: „Dann gibt es `k` mit `hk` …“.
* `rintro ⟨…⟩` – `intro` und `obtain` in einem Schritt.
* `rcases h with h₁ | h₂` – Fallunterscheidung bei `h : A ∨ B`.
* `use k` / `refine ⟨k, ?_⟩` – Zeuge für ein `∃` angeben: „Wähle `k` …“; `?_` ist eine Lücke,
  die danach als neues Ziel bewiesen wird.
* `by_cases h : A` – Fallunterscheidung „`A` gilt“ / „`A` gilt nicht“.
* `constructor` – `A ∧ B` bzw. `A ↔ B`: beide Teile/Richtungen einzeln zeigen.
* `rw [h]` – „rewrite“: mit der Gleichung `h` Gleiches durch Gleiches ersetzen.
* `calc` – Gleichungs- bzw. Ungleichungskette wie auf Papier, jeder Schritt mit Begründung.
* `contrapose h` – Kontraposition: aus „`h` ⇒ Ziel“ wird „¬Ziel ⇒ ¬`h`“
  (`contrapose!` vereinfacht zusätzlich doppelte Negationen).
* `by_contra h` – Widerspruchsbeweis: „Angenommen, die Behauptung gilt nicht (`h`) …“.
* `induction n with | zero => … | succ n ih => …` – vollständige Induktion (Basis/Schritt).
* `induction a with …` über einen eigenen Datentyp – strukturelle Induktion.
* `subst h` – eine Variable überall durch ihren Wert aus `h : x = …` ersetzen.
* `unfold f` – die Definition von `f` einsetzen.
* `rfl` – beide Seiten sind per Definition (Ausrechnen) gleich.
* `ring` – reine Rechnung: Ausmultiplizieren, Zusammenfassen.
* `omega` – einfache lineare Rechnungen/Ungleichungen über ℕ und ℤ.
* `linarith` – folgert lineare Ungleichungen aus den Annahmen.
* `norm_num` – konkrete Zahlenrechnungen.
* `decide` – endliche Prüfung durch vollständiges Ausrechnen.
* `simp` – vereinfacht mit bekannten Rechenregeln (`simpa … using h`: vereinfacht Ziel und `h`
  und schließt dann mit `h`).
* `gcongr` – Monotonie: aus `a < b` folgt z. B. `c * a < c * b` („beide Seiten gleich behandeln“).
* `exact_mod_cast h` / `push_cast` – Umwandeln zwischen ℕ, ℤ und ℝ (Coercions) erledigen.
* `field_simp` – Brüche auf einen Nenner bringen / Nenner wegmultiplizieren.
-/

namespace DiskreteStrukturen
namespace Beweise

/-! ## 3.1 Einführendes

### 3.1.3 Was kennzeichnet Sätze und Beweise?

Beispiele genügen nicht als Beweis: `n² + n + 41` ist für viele kleine `n` eine Primzahl,
aber nicht für `n = 40` (Gegenbeispiel).
-/

/-- Skript: Für `n = 40` ergibt `n² + n + 41 = 41 · 41` keine Primzahl. -/
example : 40 ^ 2 + 40 + 41 = 41 * 41 := by
  norm_num  -- reine Zahlenrechnung ("norm_num" rechnet konkrete Zahlen aus)

/-- Skript: Die Behauptung „`n² + n + 41` ist für alle `n` prim“ ist falsch – Gegenbeispiel `n = 40`. -/
example : ¬ ∀ n : ℕ, Nat.Prime (n ^ 2 + n + 41) := by
  -- Widerspruchsbeweis: Wir nehmen an, die Aussage gilt für alle n (Annahme halle).
  -- ("intro" bei einem Ziel "¬ A": nimm A an und leite einen Widerspruch her.)
  intro halle
  -- Insbesondere gilt sie für n = 40 ("halle 40" setzt n = 40 ein).
  have h40 : Nat.Prime (40 ^ 2 + 40 + 41) := halle 40
  -- Aber 40² + 40 + 41 = 1681 = 41 · 41 ist keine Primzahl – norm_num rechnet das nach.
  norm_num at h40

/-! ## 3.2 Beweisarten

Wir verwenden in diesem Abschnitt die folgenden einfachen Definitionen von „gerade“ und
„ungerade“ (für natürliche Zahlen).
-/

/-- Eine natürliche Zahl `n` heißt *gerade*, wenn `2` ein Teiler von `n` ist.
(In Mathlib heißt das `Even n`; es gilt `Even n ↔ 2 ∣ n`, siehe `even_iff_two_dvd`.)

**Abweichung vom Skript:** Das Skript benutzt „gerade“ informell; wir legen „gerade“ als „2 ist Teiler“ fest (wie im Skript-Beweis „2 ist ein Teiler von n“), statt Mathlibs `Even`.
-/
def gerade (n : ℕ) : Prop := 2 ∣ n

/-- Eine natürliche Zahl `n` heißt *ungerade*, wenn sie nicht gerade ist.

**Abweichung vom Skript:** „ungerade“ ist hier als „nicht gerade“ definiert (nicht als `n = 2k + 1`). So entspricht der Skript-Schritt „n keine ungerade Zahl ⇒ n gerade“ genau dem Streichen einer doppelten Negation.
-/
def ungerade (n : ℕ) : Prop := ¬ gerade n

/-! ### 3.2.1 Direkter Beweis -/

/-- Skript (Beispiel, direkter Beweis): Wenn eine natürliche Zahl `n` durch `10` teilbar ist,
dann ist `n` gerade. -/
theorem teilbar_durch_10_gerade (n : ℕ) : 10 ∣ n → gerade n := by
  -- Sei n durch 10 teilbar (Annahme h10).
  -- ("intro" = "Sei ... gegeben / Wir nehmen an, dass ... gilt")
  intro h10
  -- Dann gibt es k mit n = 10 · k.
  -- ("obtain ⟨k, hk⟩ := h10" packt das "es gibt" aus: wir erhalten k und hk : n = 10 * k.
  --  Die Teilbarkeit "10 ∣ n" ist in Lean genau als "∃ k, n = 10 * k" definiert.)
  obtain ⟨k, hk⟩ := h10
  -- Zu zeigen ist: 2 ∣ n, d.h. es gibt ein m mit n = 2 · m. Wir wählen m = 5 · k.
  -- ("unfold gerade" setzt die Definition von "gerade" ein; "use" gibt den Zeugen an.)
  unfold gerade
  use 5 * k
  -- Es bleibt n = 2 · (5 · k). Ersetze n durch 10 · k.
  -- ("rw [hk]" = rewrite: ersetze gemäß hk die linke Seite n durch die rechte Seite 10 * k)
  rw [hk]
  -- 10 · k = 2 · (5 · k) ist reine Rechnung ("ring" multipliziert aus und fasst zusammen).
  ring

/-- Skript (Aufgabe): Seien `a, b ∈ ℚ` mit `a < b`. Dann gibt es `c ∈ ℚ` mit `a < c < b`.
(Wir wählen den Mittelwert `c = (a + b)/2`.) -/
example (a b : ℚ) (hab : a < b) : ∃ c : ℚ, a < c ∧ c < b := by
  -- Wähle c = (a + b) / 2.
  use (a + b) / 2
  -- Zwei Teile (a < c und c < b) – "constructor" teilt ein "∧"-Ziel in beide Teile auf.
  -- Der Punkt "·" markiert jeweils den Beweis eines Teilziels.
  constructor
  · -- a < (a+b)/2 folgt linear aus a < b ("linarith" erledigt solche linearen Schlüsse)
    linarith
  · -- (a+b)/2 < b folgt ebenso linear aus a < b
    linarith

/-! ### 3.2.2 Kontraposition -/

/-- Skript (Beispiel, Kontraposition): Wenn eine natürliche Zahl `n` durch `10` teilbar ist,
dann ist `n` gerade. Beweis über die äquivalente Aussage: Wenn `n` ungerade ist, dann ist `n`
nicht durch 10 teilbar. -/
theorem teilbar_durch_10_gerade' (n : ℕ) : 10 ∣ n → gerade n := by
  -- Sei 10 ∣ n (Annahme h10).
  intro h10
  -- Kontraposition: statt "10 ∣ n ⇒ n gerade" zeigen wir "n nicht gerade ⇒ ¬ (10 ∣ n)".
  -- ("contrapose h10" dreht um: neue Annahme h10 : ¬ gerade n, neues Ziel: ¬ 10 ∣ n)
  contrapose h10
  -- Jetzt: n ist ungerade, d.h. 2 ist kein Teiler von n (h10 : ¬ 2 ∣ n).
  -- Zu zeigen: ¬ (10 ∣ n). Ein Ziel "¬ A" zeigt man, indem man A annimmt und einen
  -- Widerspruch herleitet. Angenommen also 10 ∣ n, d.h. n = 10 · k'.
  intro h10'
  obtain ⟨k', hk'⟩ := h10'
  -- Dann wäre n = 2 · (5 · k'), also doch 2 ∣ n – im Widerspruch zu h10.
  -- ("apply h10" : wegen h10 : ¬ gerade n genügt es, "gerade n" zu zeigen, um einen
  --  Widerspruch zu erhalten.)
  apply h10
  -- gerade n heißt ∃ m, n = 2 * m. Der Zeuge ist 5 * k'.
  -- ("⟨5 * k', …⟩" baut den Beweis eines "∃" aus Zeuge und Begründung.)
  exact ⟨5 * k', by rw [hk']; ring⟩

/-- Skript (Beispiel, Kontraposition): Wenn `n²` eine ungerade Zahl ist, dann ist `n` eine
ungerade Zahl. -/
theorem quadrat_ungerade_kontraposition (n : ℕ) : ungerade (n ^ 2) → ungerade n := by
  -- Kontraposition: wir zeigen "n nicht ungerade ⇒ n² nicht ungerade".
  contrapose
  -- Sei n² nicht ungerade (Annahme h).
  intro h
  -- unfold ungerade at h" setzt die Definition ein;
  unfold ungerade at h
  -- "not_not.mp" streicht die doppelte Negation.
  have hgerade : gerade n := not_not.mp h
   -- Dann ist n = 2k für ein k.
  obtain ⟨k,hk⟩ := hgerade
  -- Zu zeigen: n² ist keine ungerade Zahl, d.h. ¬¬ gerade (n²).
  unfold ungerade
  -- Es genügt zu zeigen, dass n² gerade ist ("not_not.mpr" fügt die doppelte Negation ein).
  apply not_not.mpr
  -- n² = 4k² = 2 · (2k²): Zeuge 2k².
  use 2 * k ^2
  rw[hk]
  ring  -- (2k)² = 2 · (2k²) durch Ausrechnen


/-- Skript (Aufgabe, Kontraposition): Wenn `n · m` nicht durch 3 teilbar ist, dann ist `n` nicht
durch 3 teilbar (und genauso `m`). Wir zeigen den Teil für `n`.

**Abweichung vom Skript:** Nur die Hälfte für `n` (für `m` geht es genauso).
-/
example (n m : ℕ) : ¬ 3 ∣ n * m → ¬ 3 ∣ n := by
  contrapose
  -- h : 3 ∣ n, also n = 3k und n · m = 3 · (k · m).
  intro h
  obtain ⟨k, hk⟩ := h
  exact ⟨k * m, by rw [hk]; ring⟩

/-! ### 3.2.3 Beweis durch Widerspruch -/

/-- Skript (Beispiel, Widerspruchsbeweis): Wenn `n²` eine ungerade Zahl ist, dann ist `n` eine
ungerade Zahl. -/
theorem quadrat_ungerade_widerspruch (n : ℕ) : ungerade (n ^ 2) → ungerade n := by
  -- Sei n² ungerade (Annahme h).
  intro h
  -- Annahme (für Widerspruch): n ist nicht ungerade.
  -- ("by_contra hn" = "Angenommen, die Behauptung gilt nicht; diese Annahme heißt hn.
  --  Zu zeigen ist dann ein Widerspruch (False).")
  by_contra hn
  -- n nicht ungerade heißt: n ist gerade. Also n = 2k.
  unfold ungerade at hn
  obtain ⟨k, hk⟩ := not_not.mp hn
  -- Dann ist n² = 4k² = 2 · (2k²), also ist n² gerade …
  have hquadrat_gerade : gerade (n ^ 2) := ⟨2 * k ^ 2, by rw [hk]; ring⟩
  -- … ein Widerspruch zu h : n² ungerade (= ¬ gerade (n²)).
  -- ("exact h hquadrat_gerade": h ist "gerade (n²) ⇒ Widerspruch", angewandt auf den Beweis.)
  exact h hquadrat_gerade

/-- Skript (Beispiel, Widerspruchsbeweis): Die reelle Zahl `√2` ist keine rationale Zahl.

Wie im Skript formulieren wir „`√2` ist rational“ als: Es gibt `p ∈ ℕ₀`, `q ∈ ℕ` (also `q ≠ 0`),
die teilerfremd sind (gekürzter Bruch), mit `p / q = √2`.
(Mathlib enthält die Aussage als `irrational_sqrt_two`.)

**Abweichung vom Skript:** „√2 rational“ ist direkt als „√2 = p/q mit teilerfremden p, q ∈ ℕ, q ≠ 0“ formuliert (das Kürzen des Bruchs, das das Skript voraussetzt, steckt also in der Aussage). Die Schritte „p² gerade ⇒ p gerade“ und „q² gerade ⇒ q gerade“ verwenden das Mathlib-Lemma `Nat.Prime.dvd_of_dvd_pow` (2 ist prim).
-/
theorem wurzel_zwei_nicht_rational :
    ¬ ∃ p q : ℕ, q ≠ 0 ∧ Nat.Coprime p q ∧ (p : ℝ) / q = √2 := by
  -- Annahme (für Widerspruch): √2 = p/q mit teilerfremden p, q.
  -- ("rintro ⟨p, q, hq, hteilerfremd, hpq⟩" = intro + obtain in einem Schritt:
  --  die Annahme wird sofort in ihre Bestandteile zerlegt.)
  rintro ⟨p, q, hq, hteilerfremd, hpq⟩
  -- q ≠ 0 gilt auch als reelle Zahl ("exact_mod_cast" übersetzt zwischen ℕ und ℝ).
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  -- Dann ist (p/q)² = 2, also p² = 2q² (zunächst in ℝ).
  have hquadrat_reell : (p : ℝ) ^ 2 = 2 * (q : ℝ) ^ 2 := by
    have h2 : ((p : ℝ) / q) ^ 2 = 2 := by
      rw [hpq]                                -- (p/q)² = (√2)²
      exact Real.sq_sqrt (by norm_num)        -- (√2)² = 2
    -- Nenner wegmultiplizieren: p²/q² = 2 wird zu p² = 2q² ("field_simp" erledigt Brüche).
    field_simp at h2
    linarith
  -- Dieselbe Gleichung p² = 2q² in ℕ.
  have hquadrat : p ^ 2 = 2 * q ^ 2 := by exact_mod_cast hquadrat_reell
  -- Damit ist p² durch 2 teilbar (Zeuge q²) …
  have h2_teilt_p2 : 2 ∣ p ^ 2 := ⟨q ^ 2, hquadrat⟩
  -- … was nur sein kann, wenn p durch 2 teilbar ist (2 ist eine Primzahl).
  have h2_teilt_p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_teilt_p2
  -- Also gibt es m mit p = 2m.
  obtain ⟨m, hm⟩ := h2_teilt_p
  -- Dann gilt 4m² = 2q², also q² = 2m².
  have hq2 : q ^ 2 = 2 * m ^ 2 := by
    have h4 : 2 * (2 * m ^ 2) = 2 * q ^ 2 := by
      calc 2 * (2 * m ^ 2) = (2 * m) ^ 2 := by ring
        _ = p ^ 2 := by rw [hm]
        _ = 2 * q ^ 2 := hquadrat
    -- Kürzen durch 2 ("omega" erledigt solche einfachen linearen Rechnungen in ℕ).
    omega
  -- Daher ist q² durch 2 teilbar, also auch q.
  have h2_teilt_q : 2 ∣ q := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨m ^ 2, hq2⟩
  -- Dann ist 2 ein gemeinsamer Teiler von p und q, der Bruch p/q also noch kürzbar …
  have h2_teilt_ggT : 2 ∣ Nat.gcd p q := Nat.dvd_gcd ⟨m, hm⟩ h2_teilt_q
  -- … aber p und q sind teilerfremd: ggT(p, q) = 1. Ein Widerspruch!
  rw [Nat.Coprime.gcd_eq_one hteilerfremd] at h2_teilt_ggT
  -- 2 ∣ 1 ist falsch (norm_num rechnet das nach und schließt den Widerspruch).
  norm_num at h2_teilt_ggT

/-! ### 3.2.4 Äquivalenzen -/

/-- Skript (Beispiel, Äquivalenzbeweis): Für jede ganze Zahl `z ∈ ℤ` gilt: `z > 0 ⇔ -z < 0`.

**Abweichung vom Skript:** Das Skript argumentiert mit einer natürlichen Zahl `k`; hier folgen beide Richtungen direkt durch lineares Umformen (`linarith`).
-/
theorem positiv_iff_negation_negativ (z : ℤ) : z > 0 ↔ -z < 0 := by
  -- Wir zeigen beide Richtungen ("constructor" teilt "↔" in "→" und "←").
  constructor
  · -- "⇒": Sei z > 0. Dann ist -z < 0 (lineare Umformung, erledigt "linarith").
    intro hz
    linarith
  · -- "⇐": Sei -z < 0. Dann ist z = -(-z) > 0.
    intro hz
    linarith

/-! ## 3.3 Fallunterscheidung -/

/-- Skript (Satz): Für jede ganze Zahl `z` gilt `z² ≥ 0`. -/
theorem quadrat_nichtnegativ (z : ℤ) : z ^ 2 ≥ 0 := by
  -- z² = z · z ("rw [sq]" ersetzt z^2 durch z * z).
  rw [sq]
  -- Wir unterscheiden zwei Fälle: z < 0 und z ≥ 0.
  -- ("lt_or_ge z 0 : z < 0 ∨ z ≥ 0"; "rcases … with h | h" zerlegt das "oder" in zwei Fälle.)
  rcases lt_or_ge z 0 with hneg | hnichtneg
  · -- Fall 1: z < 0. Das Produkt zweier negativer Zahlen ist positiv.
    have hpos : 0 < z * z := mul_pos_of_neg_of_neg hneg hneg
    -- positiv ⇒ nichtnegativ
    exact le_of_lt hpos
  · -- Fall 2: z ≥ 0. Wir unterscheiden nochmal: z = 0 oder z > 0.
    rcases eq_or_lt_of_le hnichtneg with hnull | hpos
    · -- Fall 2a: z = 0. Dann 0 · 0 = 0 ≥ 0.
      -- ("rw [← hnull]" ersetzt z durch 0 – der Pfeil ← heißt: Gleichung von rechts nach links.)
      rw [← hnull]
      norm_num
    · -- Fall 2b: z > 0. Das Produkt zweier positiver Zahlen ist positiv.
      exact le_of_lt (mul_pos hpos hpos)

/-- Skript (Satz): Für jede natürliche Zahl `n > 1` ist `n(n² - 1)` ein Vielfaches von 3.

Hinweis: In ℕ ist `a - b = 0`, falls `b > a` („abgeschnittene Subtraktion“). Für `n > 1` ist
`n² - 1` aber die gewöhnliche Differenz. Die Voraussetzung `n > 1` wird im Beweis nicht benötigt
(die Aussage gilt auch für `n = 0, 1`).

**Abweichung vom Skript:** In ℕ ist die Subtraktion abgeschnitten (`a - b = 0` für `b > a`); deshalb wird `(3k+1)² - 1` erst als eigener Schritt ausgerechnet. Die Voraussetzung `n > 1` wird nicht benötigt (Name `_hn`).
-/
theorem vielfaches_von_drei (n : ℕ) (_hn : n > 1) : 3 ∣ n * (n ^ 2 - 1) := by
  -- Wir unterscheiden drei Fälle: n mod 3 = 0, n mod 3 = 1, n mod 3 = 2.
  -- (Dass es nur diese drei Fälle gibt, rechnet "omega" nach.)
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · -- Fall 1: n mod 3 = 0. Dann gibt es k mit n = 3k.
    obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    -- ("subst hk" ersetzt n überall durch 3 * k.)
    subst hk
    -- 3k · ((3k)² - 1) = 3 · (k · ((3k)² - 1)) ist offensichtlich ein Vielfaches von 3.
    exact ⟨k * ((3 * k) ^ 2 - 1), by ring⟩
  · -- Fall 2: n mod 3 = 1. Dann gibt es k mit n = 3k + 1.
    obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    subst hk
    -- (3k+1)² - 1 = 9k² + 6k
    have hdiff : (3 * k + 1) ^ 2 - 1 = 9 * k ^ 2 + 6 * k := by
      have hquadrat : (3 * k + 1) ^ 2 = 9 * k ^ 2 + 6 * k + 1 := by ring  -- binomische Formel
      rw [hquadrat]
      omega  -- (… + 1) - 1 = …
    -- (3k+1) · (9k² + 6k) = (3k+1) · (3k² + 2k) · 3
    exact ⟨(3 * k + 1) * (3 * k ^ 2 + 2 * k), by rw [hdiff]; ring⟩
  · -- Fall 3: n mod 3 = 2. Dann gibt es k mit n = 3k + 2.
    obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    subst hk
    -- (3k+2)² - 1 = 9k² + 12k + 3
    have hdiff : (3 * k + 2) ^ 2 - 1 = 9 * k ^ 2 + 12 * k + 3 := by
      have hquadrat : (3 * k + 2) ^ 2 = 9 * k ^ 2 + 12 * k + 3 + 1 := by ring
      rw [hquadrat]
      omega
    -- (3k+2) · (9k² + 12k + 3) = (3k+2) · (3k² + 4k + 1) · 3
    exact ⟨(3 * k + 2) * (3 * k ^ 2 + 4 * k + 1), by rw [hdiff]; ring⟩

/-! ## 3.4 Schubfachprinzip

„`m` Objekte in `n` Kategorien einteilen“ formalisieren wir als Funktion
`f : Objekt → Kategorie`, die jedem Objekt seine Kategorie zuordnet; `Fintype.card` ist die
Anzahl der Elemente eines endlichen Typs.
-/

/-- Skript (Satz, Schubfachprinzip / Taubenschlagprinzip): Seien `m` Objekte in `n` Kategorien
eingeteilt. Wenn `m > n` ist, so gibt es mindestens eine Kategorie, die mindestens zwei Objekte
enthält, d.h. es gibt zwei verschiedene Objekte `x ≠ y` in derselben Kategorie `f x = f y`.

**Abweichung vom Skript:** Das Einteilen in Kategorien ist als Funktion `f : Objekt → Kategorie` modelliert. Der Schritt „dann gibt es höchstens n Objekte“ ist das Mathlib-Lemma `Fintype.card_le_of_injective` (injektive Abbildung ⇒ |Objekt| ≤ |Kategorie|).
-/
theorem schubfachprinzip
    {Objekt Kategorie : Type} [Fintype Objekt] [Fintype Kategorie]
    (f : Objekt → Kategorie)
    (hmn : Fintype.card Kategorie < Fintype.card Objekt) :
    ∃ x y : Objekt, x ≠ y ∧ f x = f y := by
  -- Beweis durch Widerspruch: Angenommen, keine Kategorie enthält zwei Objekte.
  by_contra hkeine
  -- Dann ist f injektiv: verschiedene Objekte liegen in verschiedenen Kategorien.
  have hinj : Function.Injective f := by
    -- Seien x, y mit f x = f y. Zu zeigen: x = y.
    intro x y hxy
    -- Angenommen x ≠ y …
    by_contra hneq
    -- … dann lägen x und y in derselben Kategorie – im Widerspruch zu hkeine.
    exact hkeine ⟨x, y, hneq, hxy⟩
  -- Damit ist die Anzahl der Objekte höchstens die Anzahl der Kategorien, also m ≤ n.
  have hle : Fintype.card Objekt ≤ Fintype.card Kategorie :=
    Fintype.card_le_of_injective f hinj
  -- Widerspruch zu m > n ("omega" sieht: m ≤ n und n < m geht nicht zusammen).
  omega

/-- Skript (Beispiel): Unter 13 Personen gibt es mindestens zwei, die im selben Monat Geburtstag
haben. (`Fin 13` = Personen `0, …, 12`, `Fin 12` = Monate.) -/
example (geburtsmonat : Fin 13 → Fin 12) :
    ∃ x y, x ≠ y ∧ geburtsmonat x = geburtsmonat y := by
  -- Wir wenden das Schubfachprinzip an; es bleibt zu zeigen: 12 < 13 (Anzahl Monate < Personen).
  apply schubfachprinzip
  simp  -- |Fin 12| = 12 < 13 = |Fin 13| ausrechnen

/-- Skript (Satz): Unter je sechs natürlichen Zahlen `k₀, …, k₅` gibt es stets zwei, deren
Differenz durch 5 teilbar ist. (Die Differenz bilden wir in ℤ, damit sie auch negativ sein darf;
`(k i : ℤ)` ist die Umwandlung der natürlichen Zahl in eine ganze Zahl.)

**Abweichung vom Skript:** Die sechs Zahlen sind als Funktion `k : Fin 6 → ℕ` (Indizes 0 bis 5 statt 1 bis 6) gegeben, und die Differenz wird in ℤ gebildet. Die Zerlegung `k = 5x + m` liefert das Mathlib-Lemma `Nat.div_add_mod`.
-/
theorem sechs_zahlen_differenz (k : Fin 6 → ℕ) :
    ∃ i j, i ≠ j ∧ (5 : ℤ) ∣ (k i : ℤ) - (k j : ℤ) := by
  -- Kategorien: der Rest bei Division durch 5 (0, 1, 2, 3 oder 4), als Element von Fin 5.
  -- ("fun i => …" ist die Funktion i ↦ …; ⟨Wert, Beweis⟩ baut ein Element von Fin 5.)
  let rest : Fin 6 → Fin 5 := fun i => ⟨k i % 5, Nat.mod_lt _ (by norm_num)⟩
  -- Schubfachprinzip (5 Kategorien < 6 Objekte): zwei Zahlen k i, k j mit demselben Rest.
  obtain ⟨i, j, hij, hrest⟩ := schubfachprinzip rest (by simp)
  -- Diese beiden Zahlen sind unser Paar ("refine ⟨i, j, hij, ?_⟩": Zeugen i, j und Beweis von
  -- i ≠ j angeben; die Lücke ?_ – die Teilbarkeit – bleibt als neues Ziel).
  refine ⟨i, j, hij, ?_⟩
  -- Gleicher Rest m: k i % 5 = k j % 5.
  have hm : k i % 5 = k j % 5 := by
    -- (Aus der Gleichheit in Fin 5 folgt die Gleichheit der Zahlenwerte.)
    simpa [rest] using congrArg Fin.val hrest
  -- k i = 5x + m und k j = 5y + m (Division mit Rest), hier in ℤ.
  have hi : (k i : ℤ) = 5 * ((k i / 5 : ℕ) : ℤ) + ((k i % 5 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod (k i) 5).symm
  have hj : (k j : ℤ) = 5 * ((k j / 5 : ℕ) : ℤ) + ((k j % 5 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod (k j) 5).symm
  -- Die Differenz ist 5x + m - 5y - m = 5(x - y), also durch 5 teilbar.
  -- Teilbarkeit 5 ∣ D heißt: D = 5 · c. Wir wählen c = x - y.
  refine ⟨((k i / 5 : ℕ) : ℤ) - ((k j / 5 : ℕ) : ℤ), ?_⟩
  -- k i und k j durch 5x + m bzw. 5y + m ersetzen (und den Rest von k j durch den von k i)
  rw [hi, hj, hm]
  ring  -- 5x + m - (5y + m) = 5(x - y) ausrechnen

/-- Skript (Satz, Verallgemeinertes Schubfachprinzip): Seien `m` Objekte in `n` Kategorien
eingeteilt. Wenn `m > r · n`, dann gibt es mindestens eine Kategorie, die mindestens `r + 1`
Objekte enthält.

Die Objekte der Kategorie `y` sind die Menge `{x | f x = y}`
(in Lean: `Finset.univ.filter (fun x => f x = y)`), `.card` ist ihre Anzahl.

**Abweichung vom Skript:** Der Schritt „hätte jede Kategorie höchstens r Objekte, so gäbe es höchstens r · n Objekte“ benutzt das Mathlib-Lemma `Finset.card_eq_sum_card_fiberwise` (Gesamtzahl = Summe der Anzahlen pro Kategorie).
-/
theorem schubfachprinzip_verallgemeinert
    {Objekt Kategorie : Type} [Fintype Objekt] [Fintype Kategorie] [DecidableEq Kategorie]
    (f : Objekt → Kategorie) (r : ℕ)
    (hm : r * Fintype.card Kategorie < Fintype.card Objekt) :
    ∃ y : Kategorie, r + 1 ≤ (Finset.univ.filter (fun x => f x = y)).card := by
  -- Beweis durch Widerspruch: Angenommen, jede Kategorie hat höchstens r Objekte.
  by_contra hkeine
  -- (hkeine : ¬ ∃ y, r + 1 ≤ |Kategorie y|, d.h. für jedes y gilt |Kategorie y| ≤ r.)
  have hhoechstens : ∀ y : Kategorie, (Finset.univ.filter (fun x => f x = y)).card ≤ r := by
    -- Sei y eine Kategorie.
    intro y
    -- Hätte y mindestens r + 1 Objekte, so wäre hkeine verletzt.
    have hy : ¬ (r + 1 ≤ (Finset.univ.filter (fun x => f x = y)).card) :=
      fun hmehr => hkeine ⟨y, hmehr⟩
    -- also höchstens r Objekte
    omega
  -- Dann gäbe es höchstens r · n Objekte:
  have hanzahl : Fintype.card Objekt ≤ r * Fintype.card Kategorie := by
    calc Fintype.card Objekt
        -- Anzahl aller Objekte = Summe der Anzahlen in den einzelnen Kategorien
        = ∑ y : Kategorie, (Finset.univ.filter (fun x => f x = y)).card := by
          rw [← Finset.card_univ]
          exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x))
      -- jede Kategorie hat höchstens r Objekte
      _ ≤ ∑ _y : Kategorie, r := Finset.sum_le_sum (fun y _ => hhoechstens y)
      -- n-mal r ergibt r · n
      _ = r * Fintype.card Kategorie := by simp [mul_comm]
  -- Widerspruch zu m > r · n.
  omega

/-! ## 3.5 Vollständige Induktion

**Summenzeichen.** Wir definieren `∑_{i=1}^n h(i)` rekursiv als `summe h n`. Die Rekursion ist genau
die Rechenregel, die im Skript im Induktionsschritt benutzt wird:
`∑_{i=1}^{n+1} h(i) = (∑_{i=1}^{n} h(i)) + h(n+1)`; die leere Summe (`n = 0`) ist `0`.
Der Zusammenhang zu Mathlibs Summen über `Finset.Icc 1 n = {1, …, n}` steht in `summe_eq_finset_sum`.
-/

/-- Das Summenzeichen `summe h n = ∑_{i=1}^n h(i) = h(1) + h(2) + ⋯ + h(n)`.

**Abweichung vom Skript:** Das Summenzeichen ist eine eigene rekursive Funktion mit Werten in ℕ (im Skript: `h : ℕ → ℝ`). Die Rekursion entspricht genau der Rechenregel aus dem Skript.
-/
def summe (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0                              -- leere Summe
  | n + 1 => summe h n + h (n + 1)      -- ∑_{i=1}^{n+1} h(i) = (∑_{i=1}^{n} h(i)) + h(n+1)

/-- Skript-Beispiel: `∑_{i=1}^5 i² = 55`. -/
example : summe (fun i => i ^ 2) 5 = 55 := by
  rfl  -- Ausrechnen nach Definition ("rfl": beide Seiten sind durch Ausrechnen gleich)

/-- Unsere Summe stimmt mit Mathlibs Summe `∑ i ∈ Finset.Icc 1 n, h i` überein. -/
theorem summe_eq_finset_sum (h : ℕ → ℕ) (n : ℕ) :
    summe h n = ∑ i ∈ Finset.Icc 1 n, h i := by
  -- vollständige Induktion über n
  -- ("induction n with | zero => … | succ n ih => …": Fall n = 0 ist die Induktionsbasis,
  --  im Fall n+1 steht die Induktionsannahme ih für n zur Verfügung.)
  induction n with
  | zero =>
    -- Induktionsbasis n = 0: beide Summen sind leer ("rfl": per Definition gleich).
    rfl
  | succ n ih =>
    -- Induktionsschritt, Induktionsannahme ih : summe h n = ∑ i ∈ Icc 1 n, h i
    rw [Finset.sum_Icc_succ_top (by omega)]  -- Mathlib: letzten Summanden abspalten
    rw [← ih]                                -- Induktionsannahme
    rfl                                      -- Definition von summe

/-- Skript (Definition, Beweisprinzip der Vollständigen Induktion): Um zu zeigen, dass `A(n)` für
jede natürliche Zahl `n ≥ 1` gilt, genügt es zu zeigen:
1. (Induktionsbasis) `A(1)` gilt.
2. (Induktionsschritt) Für jedes `n ≥ 1`: Wenn `A(n)` gilt, dann auch `A(n+1)`.

(In Lean beginnen die natürlichen Zahlen bei `0`; die Bedingung `n ≥ 1` bildet das `ℕ` des
Skripts ab. Wir begründen das Prinzip mit Leans eingebauter Induktion.)

**Abweichung vom Skript:** In Lean beginnt ℕ bei 0; „für alle n ∈ ℕ“ des Skripts heißt hier „für alle n ≥ 1“. Das Prinzip wird mit Leans eingebauter Induktion begründet (im Skript nur informell).
-/
theorem vollstaendige_induktion (A : ℕ → Prop)
    (basis : A 1) (schritt : ∀ n ≥ 1, A n → A (n + 1)) :
    ∀ n ≥ 1, A n := by
  -- Sei n ≥ 1 beliebig.
  intro n hn
  -- Leans Induktion über n (beginnt bei 0).
  induction n with
  | zero =>
    -- n = 0 widerspricht n ≥ 1 – dieser Fall kann nicht vorkommen.
    omega
  | succ n ih =>
    -- Wir unterscheiden: n = 0 (also n + 1 = 1) oder n ≥ 1.
    -- ("by_cases h : P" = Fallunterscheidung "P gilt" / "P gilt nicht")
    by_cases hn0 : n = 0
    · -- n + 1 = 1: das ist die Induktionsbasis A(1).
      subst hn0
      exact basis
    · -- n ≥ 1: nach Induktionsannahme gilt A(n), mit dem Induktionsschritt also A(n+1).
      exact schritt n (by omega) (ih (by omega))

/-! ### 3.5.1 Beispiele

Die Gaußsche Summenformel `∑_{i=1}^n i = (n+1)n/2` enthält eine Division. Um in ℕ nicht mit
Division rechnen zu müssen, zeigen wir die gleichwertige Aussage `2 · ∑_{i=1}^n i = (n+1) · n`
und folgern danach die Form mit `/ 2`.
-/

/-- Skript (Satz, Gaußsche Summenformel): Für alle `n ∈ ℕ` gilt `∑_{i=1}^n i = (n+1)n/2`,
hier in der Form `2 · ∑_{i=1}^n i = (n+1) · n`.

**Abweichung vom Skript:** Statt `∑ = (n+1)n/2` zeigen wir `2 · ∑ = (n+1) · n`, um die Division in ℕ zu vermeiden. Die Form mit `/ 2` folgt in `gauss_summe'`.
-/
theorem gauss_summe : ∀ n ≥ 1, 2 * summe (fun i => i) n = (n + 1) * n := by
  -- vollständige Induktion über n (Beweisprinzip von oben)
  -- ("apply vollstaendige_induktion": nach diesem Prinzip genügen Basis und Schritt.)
  apply vollstaendige_induktion
  · -- Induktionsbasis n = 1: 2 · 1 = 2 · 1 (Ausrechnen)
    rfl
  · -- Induktionsschritt: Sei n ≥ 1 beliebig (die Bedingung n ≥ 1 brauchen wir hier nicht),
    -- Induktionsannahme ih : 2 · ∑_{i=1}^n i = (n+1) · n.
    intro n _hn ih
    -- Zu zeigen: 2 · ∑_{i=1}^{n+1} i = (n+2)(n+1).
    calc 2 * summe (fun i => i) (n + 1)
        = 2 * (summe (fun i => i) n + (n + 1)) := by rfl      -- nach Definition der Summe
      _ = 2 * summe (fun i => i) n + 2 * (n + 1) := by ring  -- ausmultiplizieren
      _ = (n + 1) * n + 2 * (n + 1) := by rw [ih]            -- Induktionsannahme
      _ = (n + 1 + 1) * (n + 1) := by ring                   -- ausrechnen: = (n+2)(n+1)

/-- Die Gaußsche Summenformel in der Form des Skripts, mit Division: `∑_{i=1}^n i = (n+1)n/2`.
(In ℕ ist `/` die ganzzahlige Division; da `(n+1)n` gerade ist, geht sie hier auf.) -/
theorem gauss_summe' (n : ℕ) (hn : n ≥ 1) : summe (fun i => i) n = (n + 1) * n / 2 := by
  -- aus 2 · S = (n+1) n folgt S = (n+1) n / 2
  rw [← gauss_summe n hn]  -- (n+1)n durch 2 · S ersetzen (Gaußsche Summenformel, rückwärts)
  omega  -- (2 · S) / 2 = S

/-- Skript (Satz): Die Summe der ersten `n` ungeraden Zahlen ist gleich `n²`, d.h.
`∑_{i=1}^n (2i - 1) = n²`. (Für `i ≥ 1` ist `2i - 1` auch in ℕ die gewöhnliche Differenz.)

**Abweichung vom Skript:** Der Summand `2i - 1` ist in ℕ eine abgeschnittene Subtraktion; für `i ≥ 1` stimmt sie mit der gewöhnlichen überein (Schritt `2(n+1) - 1 = 2n + 1` per `omega`).
-/
theorem summe_ungerade : ∀ n ≥ 1, summe (fun i => 2 * i - 1) n = n ^ 2 := by
  -- vollständige Induktion über n
  apply vollstaendige_induktion
  · -- Induktionsbasis n = 1: 1 = 1²
    rfl
  · -- Induktionsschritt: Sei n ≥ 1 und es gelte ih : ∑_{i=1}^n (2i-1) = n².
    intro n _hn ih
    calc summe (fun i => 2 * i - 1) (n + 1)
        -- die (n+1)-te ungerade Zahl ist 2(n+1) - 1
        = summe (fun i => 2 * i - 1) n + (2 * (n + 1) - 1) := by rfl
      -- 2(n+1) - 1 = 2n + 1
      _ = summe (fun i => 2 * i - 1) n + (2 * n + 1) := by
          rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      -- Induktionsannahme
      _ = n ^ 2 + (2 * n + 1) := by rw [ih]
      -- erste binomische Formel
      _ = (n + 1) ^ 2 := by ring

/-- Skript (Aufgabe): `∑_{i=0}^n 2^i = 2^{n+1} - 1`, hier ohne Subtraktion als
`(∑_{i=0}^n 2^i) + 1 = 2^{n+1}`. Wir verwenden Mathlibs Summe über `Finset.range (n+1)`
`= {0, 1, …, n}` (Achtung: `range (n+1)` endet bei `n`, nicht bei `n+1`).

**Abweichung vom Skript:** Statt `= 2^{n+1} - 1` zeigen wir `+ 1 = 2^{n+1}` (keine Subtraktion in ℕ), und die Summe ist Mathlibs `Finset.range`-Summe.
-/
example (n : ℕ) : (∑ i ∈ Finset.range (n + 1), 2 ^ i) + 1 = 2 ^ (n + 1) := by
  -- vollständige Induktion über n, Start bei n = 0
  induction n with
  | zero =>
    -- Induktionsbasis n = 0: 2⁰ + 1 = 2 = 2¹
    rfl
  | succ n ih =>
    -- Induktionsschritt, ih : (∑_{i=0}^n 2^i) + 1 = 2^{n+1}
    -- ("Finset.sum_range_succ": letzten Summanden abspalten)
    rw [Finset.sum_range_succ]
    calc (∑ i ∈ Finset.range (n + 1), 2 ^ i) + 2 ^ (n + 1) + 1
        = ((∑ i ∈ Finset.range (n + 1), 2 ^ i) + 1) + 2 ^ (n + 1) := by ring  -- umsortieren
      _ = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [ih]                           -- Induktionsannahme
      _ = 2 ^ (n + 1 + 1) := by ring                                         -- 2 · 2^{n+1} = 2^{n+2}

/-! ### 3.5.2 Vollständige Induktion mit anderem Startwert -/

/-- Skript (Definition, Beweisprinzip der Vollständigen Induktion mit anderem Startwert):
Sei `n₀ ∈ ℕ₀`. Um zu zeigen, dass `A(n)` für jede Zahl `n ≥ n₀` gilt, genügt es zu zeigen:
1. (Induktionsbasis) `A(n₀)` gilt.
2. (Induktionsschritt) Für jedes `n ≥ n₀`: Wenn `A(n)` gilt, dann auch `A(n+1)`.

Begründung wie im Skript: Wir zeigen `A'(d) := A(n₀ + d)` für alle `d` mit gewöhnlicher Induktion.
(Mathlib enthält dieses Prinzip als `Nat.le_induction`.) -/
theorem induktion_mit_startwert (n₀ : ℕ) (A : ℕ → Prop)
    (basis : A n₀) (schritt : ∀ n ≥ n₀, A n → A (n + 1)) :
    ∀ n ≥ n₀, A n := by
  -- Sei n ≥ n₀.
  intro n hn
  -- Dann ist n = n₀ + d für ein d (nämlich d = n - n₀).
  -- ("rfl" im Muster ersetzt n sofort überall durch n₀ + d.)
  obtain ⟨d, rfl⟩ : ∃ d, n = n₀ + d := ⟨n - n₀, by omega⟩
  -- Gewöhnliche Induktion über d für A'(d) = A(n₀ + d).
  induction d with
  | zero =>
    -- Basis: A'(0) = A(n₀)
    exact basis
  | succ d ih =>
    -- Schritt: aus A(n₀ + d) folgt A(n₀ + d + 1) mit dem Induktionsschritt.
    exact schritt (n₀ + d) (by omega) (ih (by omega))

/-- Die Vollständige Induktion (ab 1) ist der Spezialfall `n₀ = 1` (wie im Skript bemerkt). -/
example (A : ℕ → Prop) (basis : A 1) (schritt : ∀ n ≥ 1, A n → A (n + 1)) :
    ∀ n ≥ 1, A n :=
  induktion_mit_startwert 1 A basis schritt

-- Für `n!` (Fakultät, `Nat.factorial n`) verwenden wir die Mathlib-Schreibweise `n !`.
open scoped Nat

/-- Skript (Satz): Für jede natürliche Zahl `n ≥ 4` gilt `n! > 2^n`. -/
theorem fakultaet_groesser_zweihoch : ∀ n ≥ 4, n ! > 2 ^ n := by
  -- vollständige Induktion mit Startwert n₀ = 4
  apply induktion_mit_startwert 4
  · -- Induktionsbasis n = 4: 4! = 24 > 16 = 2⁴ ("decide" rechnet das aus)
    decide
  · -- Induktionsschritt: Sei n ≥ 4, Induktionsannahme ih : n! > 2^n.
    intro n hn ih
    -- Zu zeigen: (n+1)! > 2^{n+1}
    calc (n + 1)! = (n + 1) * n ! := Nat.factorial_succ n  -- Definition der Fakultät
      -- Induktionsannahme n! > 2^n, mit (n+1) multipliziert
      -- ("gcongr": beide Seiten wurden gleich behandelt, es genügt n! > 2^n, also ih)
      _ > (n + 1) * 2 ^ n := by gcongr
      -- für n ≥ 4 gilt n + 1 > 2
      _ > 2 * 2 ^ n := by gcongr; omega
      -- 2 · 2^n = 2^{n+1}
      _ = 2 ^ (n + 1) := by ring

/-- Skript (Satz): Jede `n`-elementige Menge hat genau `2^n` Teilmengen, d.h. für endliche Mengen
gilt `|𝒫(M)| = 2^{|M|}`.

Endliche Mengen sind hier `Finset α`, `M.card` ist `|M|` und `M.powerset` ist `𝒫(M)`.
(Mathlib enthält die Aussage als `Finset.card_powerset`.)

**Abweichung vom Skript:** Endliche Mengen sind `Finset α`. Die Aufteilung „m hinzufügen oder nicht“ ist das Mathlib-Lemma `Finset.powerset_insert`; die Anzahlen werden mit `Finset.card_union_of_disjoint` und `Finset.card_image_of_injOn` gezählt (Disjunktheit und Injektivität zeigen wir selbst).
-/
theorem anzahl_teilmengen {α : Type} [DecidableEq α] :
    ∀ n : ℕ, ∀ M : Finset α, M.card = n → M.powerset.card = 2 ^ n := by
  -- vollständige Induktion über n, Start bei n = 0 (auch die leere Menge soll erfasst sein)
  -- Sei n beliebig.
  intro n
  induction n with
  | zero =>
    -- Induktionsbasis n = 0: M ist leer, 𝒫(∅) = {∅} hat 1 = 2⁰ Element.
    intro M hM
    -- |M| = 0 heißt M = ∅
    rw [Finset.card_eq_zero.mp hM]
    rfl  -- |𝒫(∅)| = 1 = 2⁰ durch Ausrechnen
  | succ n ih =>
    -- Induktionsschritt: Annahme ih: jede n-elementige Menge hat 2^n Teilmengen.
    -- Sei M eine (n+1)-elementige Menge.
    intro M hM
    -- M hat mindestens ein Element m.
    obtain ⟨m, hm⟩ : M.Nonempty := Finset.card_pos.mp (by omega)
    -- M \ {m} (in Lean: M.erase m) ist eine n-elementige Menge …
    have hMm : (M.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm]
      omega
    -- … und hat nach Induktionsannahme 2^n Teilmengen.
    have hIA : (M.erase m).powerset.card = 2 ^ n := ih (M.erase m) hMm
    -- m kommt in M \ {m} nicht vor.
    have hm_nicht : m ∉ M.erase m := Finset.notMem_erase m M
    -- M = (M \ {m}) ∪ {m}
    rw [← Finset.insert_erase hm]
    -- Jede Teilmenge von M ist eine Teilmenge T von M \ {m} (m nicht hinzugefügt)
    -- oder T ∪ {m} (m hinzugefügt):
    rw [Finset.powerset_insert]
    -- Diese beiden Arten von Teilmengen sind verschieden (disjunkt): nur die zweiten enthalten m.
    have hdisjunkt : Disjoint (M.erase m).powerset
        ((M.erase m).powerset.image (insert m)) := by
      -- disjunkt heißt: kein T liegt in beiden Mengen.
      rw [Finset.disjoint_left]
      -- Sei T in beiden (Annahmen hT, hT'); wir leiten einen Widerspruch her.
      intro T hT hT'
      -- T ⊆ M \ {m}, also m ∉ T; aber T = insert m T' enthält m.
      obtain ⟨T', _, hT'T⟩ := Finset.mem_image.mp hT'
      have hmT : m ∈ T := by rw [← hT'T]; exact Finset.mem_insert_self m T'
      -- T ⊆ M \ {m} und m ∈ T ergäbe m ∈ M \ {m} – Widerspruch.
      exact hm_nicht (Finset.mem_powerset.mp hT hmT)
    -- Hinzufügen von m liefert für verschiedene T auch verschiedene Teilmengen.
    have hinj : Set.InjOn (insert m) ((M.erase m).powerset : Set (Finset α)) := by
      -- Seien T₁, T₂ ⊆ M \ {m} mit T₁ ∪ {m} = T₂ ∪ {m} (hgleich). Zu zeigen: T₁ = T₂.
      intro T₁ hT₁ T₂ hT₂ hgleich
      -- m ∉ T₁ und m ∉ T₂, also T₁ = (T₁ ∪ {m}) \ {m} = (T₂ ∪ {m}) \ {m} = T₂.
      have hm₁ : m ∉ T₁ := fun h => hm_nicht (Finset.mem_powerset.mp hT₁ h)
      have hm₂ : m ∉ T₂ := fun h => hm_nicht (Finset.mem_powerset.mp hT₂ h)
      calc T₁ = (insert m T₁).erase m := (Finset.erase_insert hm₁).symm
        _ = (insert m T₂).erase m := by rw [hgleich]
        _ = T₂ := Finset.erase_insert hm₂
    -- Also hat M doppelt so viele Teilmengen wie M \ {m}: 2 · 2^n = 2^{n+1}.
    calc ((M.erase m).powerset ∪ (M.erase m).powerset.image (insert m)).card
        = (M.erase m).powerset.card + ((M.erase m).powerset.image (insert m)).card :=
          Finset.card_union_of_disjoint hdisjunkt
      _ = (M.erase m).powerset.card + (M.erase m).powerset.card := by
          rw [Finset.card_image_of_injOn hinj]
      _ = 2 ^ n + 2 ^ n := by rw [hIA]
      _ = 2 ^ (n + 1) := by ring

/-! ### 3.5.3 Starke vollständige Induktion, Fibonacci-Zahlen und der Goldene Schnitt -/

/-- Skript (Definition, Beweisprinzip der starken vollständigen Induktion): Sei `n₀ ∈ ℕ`. Um zu
zeigen, dass `A(n)` für jede natürliche Zahl `n ≥ n₀` gilt, genügt es zu zeigen:
(Induktionsschritt) Für jedes `n ≥ n₀`: Wenn `A(i)` für alle `i` mit `n₀ ≤ i ≤ n - 1` gilt,
dann gilt auch `A(n)`.

(Wir begründen das Prinzip mit Mathlibs starker Induktion `Nat.strong_induction_on`.)

**Abweichung vom Skript:** Die Induktionsannahme lautet „für alle i mit n₀ ≤ i < n“ statt „n₀ ≤ i ≤ n - 1“ (gleichwertig, vermeidet die Subtraktion). Das Prinzip wird mit Mathlibs `Nat.strong_induction_on` begründet.
-/
theorem starke_induktion (n₀ : ℕ) (A : ℕ → Prop)
    (schritt : ∀ n ≥ n₀, (∀ i, n₀ ≤ i → i < n → A i) → A n) :
    ∀ n ≥ n₀, A n := by
  -- Sei n beliebig.
  intro n
  -- starke Induktion über n: Induktionsannahme ih gilt für alle m < n
  -- ("induction n using Nat.strong_induction_on" = Induktion, bei der man auf alle
  --  kleineren Zahlen zurückgreifen darf)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- Sei n ≥ n₀.
    intro hn
    -- Wende den Induktionsschritt an; die Annahme "A(i) für n₀ ≤ i < n" liefert ih.
    exact schritt n hn (fun i hi₁ hi₂ => ih i hi₂ hi₁)

-- Skript: „falscher Beweis“, dass alle natürlichen Zahlen ab 3 ungerade sind – nicht
-- formalisiert, weil es gerade um einen fehlerhaften Beweis geht. Wir halten nur fest,
-- dass die Aussage falsch ist (Gegenbeispiel n = 4):
example : ¬ ∀ n ≥ 3, ungerade n := by
  -- Angenommen, alle n ≥ 3 wären ungerade.
  intro halle
  -- Dann wäre auch 4 ungerade, also ¬ (2 ∣ 4) …
  have h4 : ungerade 4 := halle 4 (by norm_num)
  -- … aber 4 = 2 · 2.
  exact h4 ⟨2, rfl⟩

/-! ### 3.5.4 Fibonacci-Zahlen -/

/-- Die Fibonacci-Zahlen: `fib(1) = fib(2) = 1` und `fib(n) = fib(n-1) + fib(n-2)` für `n > 2`.

Lean verlangt einen Wert für jede natürliche Zahl, auch für `0`; wir setzen `fib(0) := 0`
(im Skript ist `fib(0)` nicht definiert). Damit stimmt `fib` mit Mathlibs `Nat.fib` überein.
Den Fall `n > 2` schreiben wir als `n = k + 3`.

**Abweichung vom Skript:** Das Skript definiert `fib(0)` nicht; Lean braucht einen Wert, wir setzen `fib(0) := 0`. Der Fall `n > 2` ist als `n = k + 3` geschrieben (dann `n - 1 = k + 2`, `n - 2 = k + 1`).
-/
def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | k + 3 => fib (k + 2) + fib (k + 1)

/-- Skript: Die Folge beginnt mit `1, 1, 2, 3, 5, 8, 13, 21`. -/
example : [fib 1, fib 2, fib 3, fib 4, fib 5, fib 6, fib 7, fib 8] = [1, 1, 2, 3, 5, 8, 13, 21] := by
  rfl  -- Ausrechnen

/-- Die Rekursionsgleichung in der Form des Skripts: `fib(n) = fib(n-1) + fib(n-2)` für `n > 2`. -/
theorem fib_rekursion (n : ℕ) (hn : n > 2) : fib n = fib (n - 1) + fib (n - 2) := by
  -- n > 2 heißt n = k + 3 für ein k.
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  -- Dann ist n - 1 = k + 2 und n - 2 = k + 1, und es ist genau die Definition.
  rfl

/-- Der goldene Schnitt `φ = (1 + √5)/2` (in Mathlib: `Real.goldenRatio`). -/
noncomputable def phi : ℝ := (1 + √5) / 2

/-- Die zweite Zahl in der Binet-Formel: `ψ = (1 - √5)/2` (in Mathlib: `Real.goldenConj`). -/
noncomputable def psi : ℝ := (1 - √5) / 2

/-- Es gilt `(√5)² = 5`. -/
theorem wurzel5_quadrat : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

/-- `√5 ≠ 0`, damit wir durch `√5` teilen dürfen. -/
theorem wurzel5_ne_null : √5 ≠ 0 := by
  -- √5 > 0, weil 5 > 0 ("Real.sqrt_pos": √x > 0 ⇔ x > 0)
  have hpos : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  exact ne_of_gt hpos

/-- Skript (Nachrechnen im Beweis der Binet-Formel): `((1+√5)/2)² = (1+√5)/2 + 1`. -/
theorem phi_quadrat : phi ^ 2 = phi + 1 := by
  unfold phi
  calc ((1 + √5) / 2) ^ 2 = (1 + 2 * √5 + √5 ^ 2) / 4 := by ring  -- binomische Formel
    _ = (1 + 2 * √5 + 5) / 4 := by rw [wurzel5_quadrat]          -- (√5)² = 5
    _ = (6 + 2 * √5) / 4 := by ring
    _ = (3 + √5) / 2 := by ring
    _ = (1 + √5) / 2 + 1 := by ring

/-- Skript (Nachrechnen im Beweis der Binet-Formel): `((1-√5)/2)² = (1-√5)/2 + 1`. -/
theorem psi_quadrat : psi ^ 2 = psi + 1 := by
  unfold psi
  calc ((1 - √5) / 2) ^ 2 = (1 - 2 * √5 + √5 ^ 2) / 4 := by ring  -- binomische Formel
    _ = (1 - 2 * √5 + 5) / 4 := by rw [wurzel5_quadrat]          -- (√5)² = 5
    _ = (6 - 2 * √5) / 4 := by ring
    _ = (3 - √5) / 2 := by ring
    _ = (1 - √5) / 2 + 1 := by ring

/-- Skript (Satz, Binet-Formel): Für alle `n ∈ ℕ` (also `n ≥ 1`) gilt
`fib(n) = (((1+√5)/2)^n - ((1-√5)/2)^n) / √5`.

(`(fib n : ℝ)` ist die natürliche Zahl `fib n` als reelle Zahl aufgefasst.
Mathlib enthält die Formel als `Real.coe_fib_eq`.)

**Abweichung vom Skript:** Im Induktionsschritt schreiben wir `n = k + 3`; die Exponenten `n - 1`, `n - 2` des Skripts heißen also `k + 2`, `k + 1`. Die Hilfsrechnungen `φ² = φ + 1` und `ψ² = ψ + 1` stehen als eigene Sätze `phi_quadrat`, `psi_quadrat` davor.
-/
theorem binet : ∀ n ≥ 1, (fib n : ℝ) = (phi ^ n - psi ^ n) / √5 := by
  -- starke vollständige Induktion mit n₀ = 1
  apply starke_induktion 1
  -- Sei n ≥ 1; Induktionsannahme ih: die Formel gilt für alle i mit 1 ≤ i < n.
  intro n hn ih
  -- Da wir im Schritt auf n-1 und n-2 zurückgreifen, behandeln wir n = 1 und n = 2 als Basis.
  rcases (by omega : n = 1 ∨ n = 2 ∨ n ≥ 3) with h1 | h2 | h3
  · -- Induktionsbasis n = 1
    subst h1
    calc ((fib 1 : ℕ) : ℝ) = 1 := by norm_num [fib]                   -- fib(1) = 1
      _ = √5 / √5 := (div_self wurzel5_ne_null).symm                   -- √5/√5 = 1
      _ = ((1 + √5) / 2 - (1 - √5) / 2) / √5 := by ring                -- 1/2 + √5/2 - 1/2 + √5/2 = √5
      _ = (phi ^ 1 - psi ^ 1) / √5 := by rw [pow_one, pow_one]; rfl    -- Definition von φ, ψ
  · -- Induktionsbasis n = 2
    subst h2
    calc ((fib 2 : ℕ) : ℝ) = 1 := by norm_num [fib]                   -- fib(2) = 1
      _ = √5 / √5 := (div_self wurzel5_ne_null).symm
      _ = ((1 + 2 * √5 + 5) / 4 - (1 - 2 * √5 + 5) / 4) / √5 := by ring
      _ = (((1 + √5) / 2) ^ 2 - ((1 - √5) / 2) ^ 2) / √5 := by
          rw [← wurzel5_quadrat]; ring                                -- 5 = (√5)², ausrechnen
      _ = (phi ^ 2 - psi ^ 2) / √5 := by rfl                           -- Definition von φ, ψ
  · -- Induktionsschritt: n ≥ 3. Wir schreiben n = k + 3, also n - 1 = k + 2 und n - 2 = k + 1.
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    -- Induktionsannahme für n - 1 = k + 2 und n - 2 = k + 1 (beide ≥ 1 und < n)
    have ih1 := ih (k + 2) (by omega) (by omega)
    have ih2 := ih (k + 1) (by omega) (by omega)
    calc ((fib (k + 3) : ℕ) : ℝ)
        -- fib(n) = fib(n-1) + fib(n-2) ("push_cast": die Summe aus ℕ nach ℝ übertragen)
        = (fib (k + 2) : ℝ) + (fib (k + 1) : ℝ) := by
          rw [show fib (k + 3) = fib (k + 2) + fib (k + 1) from rfl]
          push_cast
          rfl
      -- Induktionsannahme für n-1 und n-2
      _ = (phi ^ (k + 2) - psi ^ (k + 2)) / √5 + (phi ^ (k + 1) - psi ^ (k + 1)) / √5 := by
          rw [ih1, ih2]
      -- auf einen Bruchstrich
      _ = (phi ^ (k + 2) - psi ^ (k + 2) + phi ^ (k + 1) - psi ^ (k + 1)) / √5 := by ring
      -- umsortieren
      _ = (phi ^ (k + 2) + phi ^ (k + 1) - (psi ^ (k + 2) + psi ^ (k + 1))) / √5 := by ring
      -- φ^{n-2} bzw. ψ^{n-2} ausklammern
      _ = (phi ^ (k + 1) * (phi + 1) - psi ^ (k + 1) * (psi + 1)) / √5 := by ring
      -- φ + 1 = φ² und ψ + 1 = ψ²
      _ = (phi ^ (k + 1) * phi ^ 2 - psi ^ (k + 1) * psi ^ 2) / √5 := by
          rw [phi_quadrat, psi_quadrat]
      -- Potenzgesetz: φ^{n-2} · φ² = φ^n
      _ = (phi ^ (k + 3) - psi ^ (k + 3)) / √5 := by ring

-- Skript: Konvergenz von fib(n+1)/fib(n) gegen φ und die geometrische Deutung des goldenen
-- Schnitts – nicht formalisiert, weil im Skript ohne Beweis (bzw. als Bild) angegeben.

/-! ## 3.6 Induktive Definitionen

Die natürlichen Zahlen sind in Lean genau so induktiv definiert wie im Skript (allerdings ab `0`):
```
inductive Nat where
  | zero : Nat            -- Basis: 0 ist eine natürliche Zahl
  | succ (n : Nat) : Nat  -- Schritt: mit n ist auch der Nachfolger n+1 eine natürliche Zahl
```

### Arithmetische Ausdrücke
-/

/-- Die Operatoren `+, -, ·, /` arithmetischer Ausdrücke. -/
inductive Op where
  | plus
  | minus
  | mal
  | geteilt
  deriving Repr

/-- Arithmetische Ausdrücke, induktiv definiert:
* Basis: Ganze Zahlen sind arithmetische Ausdrücke.
* Schritt: Wenn `a, b` arithmetische Ausdrücke sind, dann auch `(a op b)` für
  `op ∈ {+, -, ·, /}`.

**Abweichung vom Skript:** Die vier Fälle `(a+b), (a-b), (a·b), (a/b)` sind zu einem Konstruktor `bin a op b` mit einem Operator `op : Op` zusammengefasst – so wie im Skript-Beweis „(a op b) mit op ∈ {+,-,·,/}“.
-/
inductive AExpr where
  | zahl : ℤ → AExpr
  | bin : AExpr → Op → AExpr → AExpr
  deriving Repr

namespace AExpr

/-- Anzahl der Operatoren in einem arithmetischen Ausdruck. -/
def anzahlOperatoren : AExpr → ℕ
  | zahl _ => 0
  | bin a _ b => anzahlOperatoren a + anzahlOperatoren b + 1

/-- Anzahl der Zahlen in einem arithmetischen Ausdruck. -/
def anzahlZahlen : AExpr → ℕ
  | zahl _ => 1
  | bin a _ b => anzahlZahlen a + anzahlZahlen b

/-- Beispiel: `((1 + 2) · 3)` hat 2 Operatoren und 3 Zahlen. -/
example : anzahlOperatoren (bin (bin (zahl 1) .plus (zahl 2)) .mal (zahl 3)) = 2 ∧
    anzahlZahlen (bin (bin (zahl 1) .plus (zahl 2)) .mal (zahl 3)) = 3 := by
  -- Zwei Teile, beide durch Ausrechnen ("⟨rfl, rfl⟩" beweist beide Teile des "∧").
  exact ⟨rfl, rfl⟩

/-- Kern des Skriptbeweises: Ein arithmetischer Ausdruck mit `n` Operatoren enthält genau `n + 1`
Zahlen. -/
theorem anzahlZahlen_eq (a : AExpr) : anzahlZahlen a = anzahlOperatoren a + 1 := by
  -- strukturelle Induktion über a: ein Fall pro Konstruktor
  induction a with
  | zahl z =>
    -- Induktionsbasis: a ist eine Zahl: 0 Operatoren und 1 = 0 + 1 Zahlen.
    rfl
  | bin a op b iha ihb =>
    -- Induktionsschritt: a hat n_a, b hat n_b Operatoren;
    -- Induktionsannahme: iha : a enthält n_a + 1 Zahlen, ihb : b enthält n_b + 1 Zahlen.
    -- (a op b) hat n_a + n_b + 1 Operatoren und (n_a+1) + (n_b+1) = (n_a+n_b+1) + 1 Zahlen.
    calc anzahlZahlen (bin a op b)
        = anzahlZahlen a + anzahlZahlen b := rfl                          -- Definition
      _ = (anzahlOperatoren a + 1) + (anzahlOperatoren b + 1) := by rw [iha, ihb]  -- Ind.annahme
      _ = (anzahlOperatoren a + anzahlOperatoren b + 1) + 1 := by ring
      _ = anzahlOperatoren (bin a op b) + 1 := rfl                        -- Definition

/-- Skript (Satz): Für jeden arithmetischen Ausdruck `a` gilt: Wenn `n` Operatoren in `a`
vorkommen, dann enthält `a` mindestens `n + 1` Zahlen.

**Abweichung vom Skript:** Der Beweis geht über die genaue Anzahl `anzahlZahlen_eq` (n + 1 Zahlen), die der Skript-Beweis tatsächlich zeigt.
-/
theorem mindestens_n_plus_1_zahlen (a : AExpr) (n : ℕ) (hn : anzahlOperatoren a = n) :
    anzahlZahlen a ≥ n + 1 := by
  -- folgt direkt aus der genauen Anzahl (anzahlZahlen_eq)
  -- Anzahl Zahlen = (Anzahl Operatoren) + 1 = n + 1, und n + 1 ≥ n + 1 gilt.
  rw [anzahlZahlen_eq a, hn]

end AExpr

/-! ### Binärbäume

Die Bedingung des Skripts, dass jeder Knoten genau einmal vorkommt, lassen wir weg: Sie wird für
die Höhen- und Knotenanzahl-Aussagen nicht gebraucht (wir zählen Knoten*positionen*).
-/

/-- Binärbäume mit Knoten aus `V`, induktiv definiert:
* Basis: Ein einzelner Knoten `v` ist ein Binärbaum (ein *Blatt*).
* Schritt: Sind `B₁, B₂` Binärbäume und `v` ein Knoten, so ist `v` mit linkem Teilbaum `B₁` und
  rechtem Teilbaum `B₂` ein Binärbaum.

**Abweichung vom Skript:** Die Bedingung, dass jeder Knoten aus V genau einmal vorkommt (disjunkte Teilbäume), ist weggelassen; wir zählen Knotenpositionen. Für die Sätze über Höhe und Knotenanzahl wird die Bedingung nicht gebraucht.
-/
inductive BBaum (V : Type) where
  | blatt : V → BBaum V
  | knoten : V → BBaum V → BBaum V → BBaum V
  deriving Repr

namespace BBaum

variable {V : Type}

/-- Höhe: Ein Blatt hat Höhe 1; ein Baum mit Teilbäumen `B₁, B₂` hat Höhe `1 + max(h(B₁), h(B₂))`. -/
def hoehe : BBaum V → ℕ
  | blatt _ => 1
  | knoten _ l r => 1 + max (hoehe l) (hoehe r)

/-- Anzahl der Knoten eines Binärbaums. -/
def anzahlKnoten : BBaum V → ℕ
  | blatt _ => 1
  | knoten _ l r => 1 + anzahlKnoten l + anzahlKnoten r

/-- Die Liste der Tiefen aller Blätter (Tiefe = Anzahl der Pfeile von der Wurzel bis zum Blatt).
Ein Blatt allein hat Tiefe 0; in einem zusammengesetzten Baum liegen alle Blätter der
Teilbäume eine Ebene tiefer (`+ 1`).

**Abweichung vom Skript:** Das Skript definiert die Tiefe für beliebige Knoten; wir brauchen sie nur für Blätter und sammeln deren Tiefen in einer Liste.
-/
def blattTiefen : BBaum V → List ℕ
  | blatt _ => [0]
  | knoten _ l r => (blattTiefen l ++ blattTiefen r).map (· + 1)

/-- Ein Binärbaum ist *vollständig*, wenn alle Blätter in derselben Tiefe sind. -/
def vollstaendig (B : BBaum V) : Prop :=
  ∀ d₁ ∈ blattTiefen B, ∀ d₂ ∈ blattTiefen B, d₁ = d₂

/-- Der Baum aus dem Skript-Beispiel (Wurzel 9). -/
def beispielbaum : BBaum ℕ :=
  knoten 9 (knoten 4 (blatt 5) (knoten 2 (blatt 3) (blatt 7))) (blatt 1)

/-- Skript (Beispiel): Der Baum hat Höhe 4. -/
example : hoehe beispielbaum = 4 := by rfl

/-- Skript (Beispiel): Der Baum ist nicht vollständig (Blätter 1 und 3 haben verschiedene Tiefen). -/
example : ¬ vollstaendig beispielbaum := by
  unfold vollstaendig  -- Definition einsetzen
  decide  -- endliche Prüfung aller Paare von Blatttiefen

/-- Skript (Beispiel): ein vollständiger Binärbaum der Höhe 4. -/
def vollstaendigerBeispielbaum : BBaum ℕ :=
  knoten 10
    (knoten 13 (knoten 11 (blatt 3) (blatt 1)) (knoten 15 (blatt 7) (blatt 8)))
    (knoten 12 (knoten 17 (blatt 4) (blatt 6)) (knoten 21 (blatt 2) (blatt 5)))

example : vollstaendig vollstaendigerBeispielbaum ∧ hoehe vollstaendigerBeispielbaum = 4 ∧
    anzahlKnoten vollstaendigerBeispielbaum = 15 := by
  unfold vollstaendig  -- Definition einsetzen
  decide               -- alles durch Ausrechnen prüfen

/-! Für den Beweis des Satzes brauchen wir das Skript-Argument „da die Blätter von `B₁` und `B₂`
in gleicher Tiefe liegen, gilt `h₁ = h₂`“. Dazu zwei Hilfssätze. -/

/-- Hilfssatz: Jeder Binärbaum hat ein Blatt der Tiefe `Höhe - 1` (ein „tiefstes“ Blatt). -/
theorem tiefstes_blatt (B : BBaum V) : ∃ d ∈ blattTiefen B, d + 1 = hoehe B := by
  -- strukturelle Induktion über B
  induction B with
  | blatt v =>
    -- Basis: das Blatt selbst hat Tiefe 0, und 0 + 1 = 1 = Höhe.
    exact ⟨0, List.mem_singleton_self 0, rfl⟩
  | knoten v l r ihl ihr =>
    -- Induktionsannahme: tiefste Blätter dl in l und dr in r.
    obtain ⟨dl, hdl, hhl⟩ := ihl
    obtain ⟨dr, hdr, hhr⟩ := ihr
    -- Fallunterscheidung: welcher Teilbaum ist höher?
    rcases le_total (hoehe r) (hoehe l) with hle | hle
    · -- l ist mindestens so hoch wie r: das tiefste Blatt von l, eine Ebene tiefer.
      -- (Dass dl + 1 eine Blatttiefe des ganzen Baums ist, folgt aus der Definition von
      --  blattTiefen: dl kommt in der Liste von l vor, also dl + 1 in der verschobenen Liste.)
      refine ⟨dl + 1, List.mem_map.mpr ⟨dl, List.mem_append_left _ hdl, rfl⟩, ?_⟩
      -- Zu zeigen: (dl + 1) + 1 = Höhe = 1 + max(h(l), h(r)) ("show" schreibt das Ziel aus)
      show dl + 1 + 1 = 1 + max (hoehe l) (hoehe r)
      rw [max_eq_left hle]  -- max(h(l), h(r)) = h(l), da h(r) ≤ h(l)
      omega                 -- mit hhl : dl + 1 = h(l)
    · -- r ist mindestens so hoch wie l: das tiefste Blatt von r, eine Ebene tiefer.
      refine ⟨dr + 1, List.mem_map.mpr ⟨dr, List.mem_append_right _ hdr, rfl⟩, ?_⟩
      show dr + 1 + 1 = 1 + max (hoehe l) (hoehe r)
      rw [max_eq_right hle]  -- max(h(l), h(r)) = h(r), da h(l) ≤ h(r)
      omega                  -- mit hhr : dr + 1 = h(r)

/-- Hilfssatz: Ist `knoten v l r` vollständig, so sind `l` und `r` vollständig und gleich hoch. -/
theorem vollstaendig_teilbaeume {v : V} {l r : BBaum V} (h : vollstaendig (knoten v l r)) :
    vollstaendig l ∧ vollstaendig r ∧ hoehe l = hoehe r := by
  -- Ein Blatt der Tiefe d in l bzw. r hat in knoten v l r die Tiefe d + 1.
  have hlinks : ∀ d ∈ blattTiefen l, d + 1 ∈ blattTiefen (knoten v l r) :=
    fun d hd => List.mem_map.mpr ⟨d, List.mem_append_left _ hd, rfl⟩
  have hrechts : ∀ d ∈ blattTiefen r, d + 1 ∈ blattTiefen (knoten v l r) :=
    fun d hd => List.mem_map.mpr ⟨d, List.mem_append_right _ hd, rfl⟩
  -- Drei Teile ("refine ⟨?_, ?_, ?_⟩" erzeugt die drei Teilziele).
  refine ⟨?_, ?_, ?_⟩
  · -- l ist vollständig: zwei Blatttiefen d₁, d₂ in l sind auch (+1) Blatttiefen im ganzen Baum.
    intro d₁ hd₁ d₂ hd₂
    -- Im ganzen Baum sind alle Blatttiefen gleich: d₁ + 1 = d₂ + 1 …
    have hgleich := h (d₁ + 1) (hlinks d₁ hd₁) (d₂ + 1) (hlinks d₂ hd₂)
    -- … also d₁ = d₂.
    omega
  · -- r ist vollständig: ebenso.
    intro d₁ hd₁ d₂ hd₂
    have hgleich := h (d₁ + 1) (hrechts d₁ hd₁) (d₂ + 1) (hrechts d₂ hd₂)
    omega
  · -- Gleiche Höhe: die tiefsten Blätter von l und r liegen in derselben Tiefe.
    obtain ⟨dl, hdl, hhl⟩ := tiefstes_blatt l
    obtain ⟨dr, hdr, hhr⟩ := tiefstes_blatt r
    -- dl + 1 = dr + 1, da im ganzen Baum alle Blätter gleich tief liegen …
    have hgleich := h (dl + 1) (hlinks dl hdl) (dr + 1) (hrechts dr hdr)
    -- … also h(l) = dl + 1 = dr + 1 = h(r).
    omega

/-- Skript (Satz): Ein vollständiger Binärbaum `B` mit Höhe `h` hat `2^h - 1` Knoten.
Ohne Subtraktion formuliert: `anzahlKnoten B + 1 = 2^h`.

**Abweichung vom Skript:** Statt `2^h - 1` Knoten zeigen wir `Knotenanzahl + 1 = 2^h` (keine Subtraktion in ℕ; die Skript-Form folgt in `anzahlKnoten_vollstaendig'`). Das Skript-Argument „Blätter in gleicher Tiefe ⇒ h₁ = h₂“ ist in die Hilfssätze `tiefstes_blatt` und `vollstaendig_teilbaeume` ausgelagert.
-/
theorem anzahlKnoten_vollstaendig (B : BBaum V) (hB : vollstaendig B) :
    anzahlKnoten B + 1 = 2 ^ hoehe B := by
  -- strukturelle Induktion über B
  induction B with
  | blatt v =>
    -- Basis: B ist ein einzelnes Blatt, h = 1, und 1 + 1 = 2¹ (also 1 = 2¹ - 1 Knoten).
    rfl
  | knoten v l r ihl ihr =>
    -- Induktionsschritt: Teilbäume l, r mit Höhen h₁, h₂.
    -- Die Teilbäume sind vollständig, und h₁ = h₂ (Blätter in gleicher Tiefe).
    obtain ⟨hvl, hvr, hgleich⟩ := vollstaendig_teilbaeume hB
    -- Induktionsannahme: l hat 2^{h₁} - 1, r hat 2^{h₂} - 1 Knoten.
    have hl : anzahlKnoten l + 1 = 2 ^ hoehe l := ihl hvl
    have hr : anzahlKnoten r + 1 = 2 ^ hoehe r := ihr hvr
    calc anzahlKnoten (knoten v l r) + 1
        = (1 + anzahlKnoten l + anzahlKnoten r) + 1 := rfl            -- Definition
      _ = (anzahlKnoten l + 1) + (anzahlKnoten r + 1) := by ring     -- umsortieren
      _ = 2 ^ hoehe l + 2 ^ hoehe r := by rw [hl, hr]                -- Induktionsannahme
      _ = 2 ^ hoehe l + 2 ^ hoehe l := by rw [← hgleich]              -- h₁ = h₂
      _ = 2 ^ (1 + hoehe l) := by ring                               -- 2 · 2^{h₁} = 2^{1+h₁}
      _ = 2 ^ (1 + max (hoehe l) (hoehe r)) := by rw [← hgleich, max_self]  -- h = 1 + h₁
      _ = 2 ^ hoehe (knoten v l r) := rfl                            -- Definition der Höhe

/-- Die Aussage in der Form des Skripts: Ein vollständiger Binärbaum mit Höhe `h` hat `2^h - 1`
Knoten. -/
theorem anzahlKnoten_vollstaendig' (B : BBaum V) (hB : vollstaendig B) :
    anzahlKnoten B = 2 ^ hoehe B - 1 := by
  -- Satz von oben: K + 1 = 2^h
  have h := anzahlKnoten_vollstaendig B hB
  omega  -- aus K + 1 = 2^h folgt K = 2^h - 1

end BBaum

end Beweise
end DiskreteStrukturen
