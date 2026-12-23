import Mathlib

/-!
# Kapitel 1: Einleitung – und ein kleiner Lean-Spickzettel

Das Skript-Kapitel „Einleitung“ enthält keine Sätze. Wir nutzen diese Datei, um zu erklären,
wie man die Lean-Beweise der folgenden Kapitel liest – auch ohne Lean-Kenntnisse.

## Wie liest man einen Lean-Beweis?

Ein Satz sieht in Lean so aus:

```
theorem name (n : ℕ) (h : Voraussetzung) : Behauptung := by
  taktik₁   -- Kommentar
  taktik₂   -- Kommentar
```

* `(n : ℕ)` heißt: „Sei `n` eine natürliche Zahl“.
* `(h : Voraussetzung)` heißt: „Es gelte die Voraussetzung; wir nennen sie `h`“.
  Eine Voraussetzung ist für Lean ein *Beweisstück*, das wir später benutzen können.
* Nach `:=` kommt der Beweis, `by` leitet einen Beweis aus *Taktiken* (Beweisschritten) ein.
* Lean verwaltet ein *Ziel* (was noch zu zeigen ist) und eine Liste von *Annahmen*
  (was wir wissen). Jede Taktik verändert das Ziel bzw. die Annahmen – genau wie ein Satz
  im Papierbeweis („Sei …“, „Wir unterscheiden zwei Fälle …“, „Nach Induktionsannahme …“).
* `--` leitet einen Kommentar ein; `/-- … -/` ist ein Dokumentationstext zu einem Satz.
* Der Punkt `·` markiert den Beweis eines Teilziels (z. B. einer der Fälle).

## Die wichtigsten Taktiken – und was sie im Papierbeweis bedeuten

| Lean                        | Bedeutung im Papierbeweis                                              |
|-----------------------------|------------------------------------------------------------------------|
| `intro x hx`                | „Sei `x` beliebig und es gelte `hx`.“ (für `∀` und `→`)                 |
| `exact h`                   | „Das ist genau `h`.“ – das Ziel ist mit `h` bewiesen                   |
| `apply f`                   | „Wegen `f` genügt es zu zeigen …“ (rückwärts schließen)                |
| `have h : A := …`           | Zwischenbehauptung `A` beweisen und `h` nennen                         |
| `show A`                    | „Zu zeigen ist A“ (ändert nichts, macht das Ziel nur lesbar)           |
| `constructor`               | `A ∧ B` bzw. `A ↔ B`: beide Teile/Richtungen einzeln zeigen            |
| `left` / `right`            | `A ∨ B`: wir zeigen die linke bzw. rechte Seite                        |
| `obtain ⟨k, hk⟩ := h`       | aus `h : ∃ k, P k` ein solches `k` mit `hk : P k` herausholen;         |
|                             | ebenso `h : A ∧ B` in die beiden Teile zerlegen                        |
| `rcases h with h1 \| h2`    | `h : A ∨ B`: Fallunterscheidung, Fall 1 mit `h1 : A`, Fall 2 mit `h2 : B` |
| `use k`                     | `∃ k, …`: „Wähle `k` …“ – dann bleibt `P k` zu zeigen                  |
| `by_cases h : A`            | Fallunterscheidung: Fall `A` gilt / Fall `A` gilt nicht                |
| `by_contra h`               | Widerspruchsbeweis: „Angenommen, die Behauptung gilt nicht (`h`) …“    |
| `exfalso`, `absurd`         | aus einem Widerspruch folgt alles                                      |
| `rw [h]`                    | „Ersetze gemäß Gleichung `h` die linke durch die rechte Seite“         |
| `calc a = b := … _ = c := …`| Gleichungskette (auch mit ≤, <) wie auf Papier, Schritte begründet    |
| `induction n with …`        | vollständige Induktion: Fälle `zero` (Basis) und `succ n ih` (Schritt, |
|                             | mit Induktionsannahme `ih`)                                            |
| `cases b`                   | Fallunterscheidung nach dem Aufbau (z. B. `b = true`/`b = false`)      |
| `ext x`                     | Mengengleichheit: „Für jedes `x`: `x ∈ A ↔ x ∈ B`“                     |
| `unfold f` / `simp only [f]`| Definition von `f` einsetzen                                           |
| `rintro ⟨x, hx⟩`            | `intro` und sofortiges Auspacken (wie `intro` + `obtain`)              |
| `refine ⟨?_, ?_⟩`           | Ziel in Teile zerlegen; jedes `?_` wird ein eigenes Teilziel           |
| `subst h`                   | mit `h : x = t` überall `x` durch `t` ersetzen                         |
| `gcongr`                    | Ungleichung „auf beiden Seiten gleich behandelt“: es genügt, die       |
|                             | unterschiedlichen Teile zu vergleichen (z. B. `a < b ⇒ c·a < c·b`)     |

Automatische Taktiken – nur für Schritte, die auf Papier „offensichtlich“ sind:

| Lean        | was sie erledigt                                                        |
|-------------|-------------------------------------------------------------------------|
| `rfl`       | beide Seiten sind per Definition/Ausrechnen gleich                      |
| `ring`      | Gleichungen, die durch Ausmultiplizieren/Zusammenfassen gelten          |
| `omega`     | lineare (Un-)Gleichungen über ℕ und ℤ (ohne Multiplikation von Variablen) |
| `linarith`  | lineare Ungleichungen, die aus den Annahmen folgen                      |
| `nlinarith` | wie `linarith`, darf auch Produkte von Annahmen bilden                  |
| `norm_num`  | konkrete Zahlenrechnungen (`2 + 2 = 4`, `7 ∣ 21`, …)                    |
| `decide`    | endliche Prüfung durch Ausrechnen (z. B. alle Fälle einer Tabelle)      |
| `simp`      | vereinfacht mit bekannten Rechenregeln                                  |
| `positivity`| zeigt `0 < …` bzw. `0 ≤ …` für offensichtlich positive Ausdrücke         |
| `push_cast` | schiebt Zahl-Umwandlungen (ℕ → ℤ → ℝ) nach innen: `↑(a+b) = ↑a + ↑b`    |
| `field_simp`| Brüche auf einen Nenner bringen (in ℚ, ℝ)                               |

## Abweichungen vom Skript

Jede Kapiteldatei listet in ihrem Kopf-Kommentar die Abschnitte
„Abweichungen vom Skript“, „Nicht formalisiert“ und „Zusätze (nicht im Skript)“.
An den betroffenen Sätzen steht zusätzlich ein Absatz **Abweichung vom Skript:**.
Typische Gründe: In Lean beginnt ℕ bei 0, Subtraktion in ℕ ist abgeschnitten (`3 - 5 = 0`),
Division in ℕ rundet ab – deshalb sind manche Formeln umgestellt (z. B. `2·∑ = n(n+1)` statt `/2`).

## Notation

* `⟨a, b⟩` baut ein Paar – auch einen Beweis von `A ∧ B` aus `a : A` und `b : B`
  oder von `∃ x, P x` aus einem Zeugen `a` und `b : P a`.
* `h.1`, `h.2` sind die beiden Teile von `h : A ∧ B`.
* `fun x => …` ist die Funktion `x ↦ …`.
* `¬ A` ist `A → False`: „aus `A` folgt ein Widerspruch“.
* `↑n` bzw. `(n : ℤ)` wandelt eine natürliche Zahl in eine ganze Zahl um.
-/

namespace DiskreteStrukturen
namespace Einleitung

/-! ## Ein erstes Beispiel

Mathematische Aussagen haben in Lean den Typ `Prop`. Ein Beweis einer Aussage `P` ist ein
Objekt vom Typ `P`.
-/

/-- Klassische Zweiwertigkeit: Jede Aussage ist wahr oder nicht wahr. -/
theorem aussage_ist_wahr_oder_falsch (P : Prop) : P ∨ ¬ P :=
  -- `Classical.em` („excluded middle“) ist genau das Gesetz vom ausgeschlossenen Dritten.
  Classical.em P

/-- Eine konkrete Rechnung: `10 + 20 ≠ 42`. -/
example : (10 + 20 : ℕ) ≠ 42 := by
  norm_num  -- reine Zahlenrechnung

/-- Wenn `n` gerade ist, dann ist auch `n²` gerade.

Papierbeweis: Ist `n` gerade, so gibt es `k` mit `n = k + k`. Dann ist
`n² = (k + k)² = 2k² + 2k²`, also gerade.
-/
theorem wenn_gerade_dann_quadrat_gerade (n : ℕ) :
    Even n → Even (n ^ 2) := by
  -- Wir nehmen an, dass `n` gerade ist, und nennen diese Annahme `hn`.
  intro hn
  -- „gerade“ heißt in Mathlib: es gibt `k` mit `n = k + k`. Wir holen dieses `k` heraus.
  obtain ⟨k, hk⟩ := hn
  -- Zu zeigen: es gibt `m` mit `n² = m + m`. Wir wählen `m = 2k²`.
  use 2 * k ^ 2
  -- Wir ersetzen `n` durch `k + k` …
  rw [hk]
  -- … und rechnen nach: `(k + k)² = 2k² + 2k²`.
  ring

end Einleitung
end DiskreteStrukturen
