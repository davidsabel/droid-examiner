import Mathlib

/-!
# Kapitel 6: Grundlagen der Graphentheorie

Formalisierung von `skript/chapter-graphen.tex`.

## Modellierung

Wie im Skript ist ein (ungerichteter) Graph ein Paar `G = (V, E)`:
* `V` ist eine (endliche) Knotenmenge, in Lean eine `Finset α` (endliche Menge von Elementen eines Typs `α`),
* `E` ist eine Menge von Kanten, und jede Kante ist eine **2-elementige Teilmenge** `{u, v}` von `V`,
  in Lean also `E : Finset (Finset α)`.

Damit sind Schlingen `{u, u} = {u}` automatisch ausgeschlossen (sie hätten nur ein Element), und
Mehrfachkanten gibt es auch nicht (eine Menge enthält jedes Element nur einmal): Wir betrachten
also -- wie das Skript -- schlichte, ungerichtete Graphen.

Wege (Kantenzüge) stellen wir als Liste der besuchten Knoten `[v₁, v₂, …, v_k]` dar;
die zugehörigen Kanten sind `{v₁,v₂}, {v₂,v₃}, …, {v_{k-1},v_k}` (Funktion `kanten`).

Mathlib hat einen eigenen Graphenbegriff `SimpleGraph`. Für den Satz über Bäume (dort ist der
Beweis sehr aufwendig) übersetzen wir unsere Graphen in Mathlibs `SimpleGraph` und benutzen
das dortige Ergebnis.

## Abweichungen vom Skript

* Knotenmenge `V` und Kantenmenge `E` sind endliche Mengen (`Finset`); das Skript erlaubt auch
  unendliche Graphen, behandelt aber im Wesentlichen endliche (`Graph`).
* `K_n` hat in Lean die Knoten `0, …, n-1` statt `n` beliebiger Knoten (`K`); im K₅-Beispiel
  sind die Knoten daher um 1 verschoben.
* Kantenzahl von `K_n` zuerst als `2·|E| = n·(n-1)` (ohne Division) bewiesen (`K_kanten_doppelt`),
  daraus die Skript-Form `n·(n-1)/2` (`K_kanten`).
* Wege sind Knotenlisten `[v₁, …, v_k]` statt Kantenmengen (`kanten`, `IstWeg`).
* Kreise verlangen zusätzlich mindestens eine Kante und keine doppelte Kante (`IstKreis`).
* Satz von Euler ohne die Voraussetzung "zusammenhängend" (`satz_euler`).
* Satz über offene Eulerwege nur in der Richtung "⇒" (`offener_eulerweg`).
* Baum/Wald über Mathlibs `IsTree`/`IsAcyclic` statt über die eigenen Begriffe (`Baum`, `Wald`);
  der Satz über die Kantenzahl benutzt das Mathlib-Lemma `IsTree.card_edgeFinset` statt der
  Induktion des Skripts und ist als `|E| + 1 = |V|` formuliert (`baum_kanten`, `baum_kanten'`).
* Bipartit-Lemma für jeden geschlossenen Weg statt nur für Kreise (`bipartit_kreis_gerade`).
* Die zwei Farben schwarz/weiß sind als `Bool` modelliert (`Bipartit`).
* Für Isomorphie haben beide Graphen denselben Knotentyp `α` (`Isomorph`).

## Nicht formalisiert

* SatzEuler2 (zusammenhängend und alle Grade gerade ⇒ eulersch): Das Skript gibt nur eine
  Beweisskizze, ein formaler Beweis wäre sehr aufwendig.
* Offener Eulerweg, Richtung "⇐": Der Beweis beruht auf SatzEuler2.
* Folgerung "K_n mit ungeradem n ist eulersch": beruht auf SatzEuler2.
* Eulersche Polyederformel, "K_{3,3} ist nicht planar", "K_5 und K_{3,3} sind nicht planar":
  Planarität und Gebiete gibt es in Mathlib nicht (nur der arithmetische Kern als `example`).
* Isomorphie-Beispiel (Knoten 1..5 bzw. A..E): Es wären verschiedene Knotentypen nötig.
* Gerichtete Bäume/DAGs, Vierfarbensatz, Adjazenzlisten, implizite Repräsentation: keine Sätze.

## Zusätze (nicht im Skript)

* `adjazent_ne`, `adjazent_symm`: adjazente Knoten sind verschieden; Adjazenz ist symmetrisch.
* `grad_eq_inzident`: Grad = Anzahl der Kanten, die den Knoten enthalten.
* `handschlag`: Handschlaglemma `Σ deg(v) = 2·|E|` (doppeltes Abzählen).
* `anzahl_ungerade_grad_gerade`: Die Anzahl der Knoten mit ungeradem Grad ist gerade.
* `eulertour_ist_eulerweg`, `durchlaeufe_zaehlen`, `grad_eq_countP`, `eulerweg_grad`: Hilfssätze
  zum Satz von Euler (Zählen der Durchläufe).
* `K_gerade_nicht_eulersch`: `K_n` mit geradem `n ≥ 2` ist nicht eulersch.
* `farbe_entlang_weg`, `bipartit_kein_ungerader_kreis`: Hilfssatz und Folgerung zum Bipartit-Lemma.
* `alsSimpleGraph`, `grad_alsSimpleGraph`, `kanten_alsSimpleGraph`: Übersetzung in Mathlibs `SimpleGraph`.
* `gleich_iff`: Gleichheit von Graphen als Satz.

## In diesem Kapitel neu verwendete Lean-Taktiken und Notationen
(Grundlagen-Spickzettel: siehe `Chapter01_Einleitung.lean`.)

* `intro h`         -- "Sei ... gegeben" bzw. "Wir nehmen an, dass ... (Annahme h)".
* `rintro ⟨a, b⟩`   -- wie `intro`, packt die Annahme aber gleich in ihre Bestandteile aus.
* `exact t`         -- "Genau das ist `t`": schließt das Ziel mit einem fertigen Beweis.
* `apply f`         -- "Es genügt, die Voraussetzungen von `f` zu zeigen".
* `refine ⟨?_, ?_⟩` -- wie `exact`, aber mit Lücken `?_`, die danach als neue Ziele bewiesen werden.
* `constructor`     -- Ziel `A ∧ B` (oder `A ↔ B`): beide Teile einzeln beweisen.
* `have h : A := …` -- Zwischenbehauptung `A` beweisen und unter dem Namen `h` merken.
* `obtain ⟨x, hx⟩ := h` -- Packt eine ∃- bzw. ∧-Aussage `h` aus ("Sei x mit hx ...").
* `rcases h with h₁ | h₂` -- Fallunterscheidung bei einer Oder-Aussage `h : A ∨ B`.
* `by_cases h : P`  -- Fallunterscheidung: Fall 1 `P` gilt, Fall 2 `P` gilt nicht.
* `cases l with | nil => … | cons x xs => …` -- Fallunterscheidung: Liste leer / Liste `x :: xs`.
* `induction n with …` -- Beweis durch (vollständige) Induktion.
* `rw [h]`          -- "rewrite": ersetzt mit einer Gleichung `h : a = b` überall `a` durch `b`.
* `show A`          -- schreibt das Ziel in eine gleichwertige, besser lesbare Form `A` um.
* `calc a = b := … _ = c := …` -- Gleichungskette wie auf Papier, jeder Schritt mit Begründung.
* `ext x`           -- Gleichheit von Mengen: zeige `x ∈ A ↔ x ∈ B` für beliebiges `x`.
* `congr 1`         -- Gleichheit `f a = f b`: es genügt `a = b` zu zeigen.
* `unfold f`        -- setzt die Definition von `f` ein.
* `subst h`         -- bei `h : x = y` wird `x` überall durch `y` ersetzt (bzw. umgekehrt).
* `rfl`             -- "beide Seiten sind per Definition gleich".
* `simp`, `simp only [...]`, `simpa`, `simp_all` -- automatisches Vereinfachen mit Rechenregeln
                       (nur für Routineschritte).
* `omega`           -- löst lineare (Un-)Gleichungen über ℕ/ℤ automatisch (einfaches Nachrechnen).
* `ring`            -- Ausmultiplizieren/Zusammenfassen von Termen.
* `decide`          -- lässt Lean eine konkrete, endliche Aussage durch Ausrechnen prüfen.
* `absurd h₁ h₂`    -- aus `h₁ : P` und `h₂ : ¬P` folgt alles (Widerspruch).

Notation:
* `⟨a, b⟩`  -- Paar; auch Beweis von `A ∧ B` (aus `a : A`, `b : B`) oder von `∃ x, P x` (aus `x` und `P x`).
* `fun x => t` -- die Funktion `x ↦ t`.
* `h.1`, `h.2` -- erster bzw. zweiter Teil einer Und-Aussage `h : A ∧ B`.
* `·` -- markiert den Beweis eines einzelnen Teilziels.
* `x :: l`  -- die Liste mit erstem Element `x` und Rest `l`; `[]` ist die leere Liste.
* `s.card` bzw. `#s` -- Anzahl der Elemente der endlichen Menge `s`.
* `s.filter (fun x => P x)` bzw. `{x ∈ s | P x}` -- die Menge `{x ∈ s | P(x)}`.
* `∑ x ∈ s, f x` -- die Summe `Σ_{x ∈ s} f(x)`.
-/

namespace DiskreteStrukturen
namespace Graphen

/-! ## 6.2 Graphen und grundlegende Begriffe -/

/-- **Definition (Graph).** Ein (ungerichteter) Graph `G = (V, E)` besteht aus einer endlichen
Knotenmenge `V` und einer Kantenmenge `E`, deren Elemente 2-elementige Teilmengen `{u, v}` von `V` sind.

(`[DecidableEq α]` bedeutet nur: Lean kann für zwei Knoten entscheiden, ob sie gleich sind --
das braucht man, um mit endlichen Mengen zu rechnen.)

**Abweichung vom Skript:** `V` und `E` sind endliche Mengen (`Finset`), weil wir mit Anzahlen
(Grad, Kantenzahl) rechnen; das Skript erlaubt auch unendliche Knotenmengen, betrachtet aber im
Wesentlichen endliche Graphen. -/
@[ext]
structure Graph (α : Type) [DecidableEq α] where
  /-- die Knotenmenge -/
  V : Finset α
  /-- die Kantenmenge -/
  E : Finset (Finset α)
  /-- jede Kante besteht aus Knoten von `V` -/
  kante_teilmenge : ∀ e ∈ E, e ⊆ V
  /-- jede Kante hat genau zwei Elemente (keine Schlingen) -/
  kante_zwei : ∀ e ∈ E, e.card = 2

variable {α : Type} [DecidableEq α]

namespace Graph

/-- Zwei Knoten `u`, `v` sind **adjazent** (benachbart), wenn `{u, v}` eine Kante ist. -/
def adjazent (G : Graph α) (u v : α) : Prop := {u, v} ∈ G.E

/-- Adjazente Knoten sind verschieden (es gibt keine Schlingen). -/
theorem adjazent_ne (G : Graph α) {u v : α} (h : G.adjazent u v) : u ≠ v := by
  intro huv                       -- Annahme (für Widerspruch): u = v. ("intro" = "Wir nehmen an ...")
  have h2 := G.kante_zwei {u, v} h -- Die Kante {u,v} hat 2 Elemente. ("have" = Zwischenergebnis merken)
  rw [huv] at h2                  -- Ersetze u durch v: Die Menge {v, v} hätte 2 Elemente.
                                  -- ("rw" = rewrite, Gleiches durch Gleiches ersetzen)
  simp at h2                      -- Aber {v, v} = {v} hat nur 1 Element: Widerspruch.
                                  -- ("simp" vereinfacht mit bekannten Rechenregeln)

/-- Adjazenz ist symmetrisch, denn `{u, v} = {v, u}`. -/
theorem adjazent_symm (G : Graph α) {u v : α} (h : G.adjazent u v) : G.adjazent v u := by
  unfold adjazent at h ⊢          -- Definition einsetzen: h : {u,v} ∈ E, Ziel: {v,u} ∈ E.
                                  -- ("unfold" = Definition auspacken; "⊢" meint das Ziel)
  rw [Finset.pair_comm]           -- {v, u} = {u, v} (Reihenfolge in einer Menge egal)
  exact h                         -- Das ist genau die Annahme h. ("exact" = genau das wurde gezeigt)

/-- **Beispiel:** `G = ({1,2,3,4}, {{1,2},{1,3},{2,4},{3,4}})`. -/
def beispiel : Graph ℕ where
  V := {1, 2, 3, 4}
  E := {{1, 2}, {1, 3}, {2, 4}, {3, 4}}
  kante_teilmenge := by decide    -- endlich viele Fälle: Lean prüft durch Ausrechnen ("decide")
  kante_zwei := by decide

/-- **Definition (Gerichteter Graph).** `G = (V, E)` mit `E ⊆ V × V`; Kanten sind geordnete Paare
`(u, v)` (Pfeil von `u` nach `v`). Schlingen `(u, u)` sind hier erlaubt. -/
structure GerichteterGraph (α : Type) where
  /-- die Knotenmenge -/
  V : Finset α
  /-- die gerichteten Kanten -/
  E : Finset (α × α)
  /-- Start- und Zielknoten jeder Kante liegen in `V` -/
  kante_teilmenge : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V

/-- **Beispiel:** `G = ({1,2,3,4}, {(1,2),(1,3),(4,2),(3,4)})`. -/
def gerichtetesBeispiel : GerichteterGraph ℕ where
  V := {1, 2, 3, 4}
  E := {(1, 2), (1, 3), (4, 2), (3, 4)}
  kante_teilmenge := by decide

/-- Ausgrad eines Knotens `u` in einem gerichteten Graphen: Anzahl der ausgehenden Kanten. -/
def GerichteterGraph.ausgrad (G : GerichteterGraph α) (u : α) : ℕ :=
  (G.E.filter (fun e => e.1 = u)).card

/-- Ingrad eines Knotens `u` in einem gerichteten Graphen: Anzahl der eingehenden Kanten. -/
def GerichteterGraph.ingrad (G : GerichteterGraph α) (u : α) : ℕ :=
  (G.E.filter (fun e => e.2 = u)).card

example : gerichtetesBeispiel.ausgrad 1 = 2 ∧ gerichtetesBeispiel.ingrad 2 = 2 := by decide

/-- **Nullgraph** auf der Knotenmenge `V`: keine Kanten. -/
def nullgraph (V : Finset α) : Graph α where
  V := V
  E := ∅
  kante_teilmenge := by
    intro e he                    -- Sei e ∈ ∅ ...
    simp at he                    -- ... das ist unmöglich (∅ hat keine Elemente).
  kante_zwei := by
    intro e he
    simp at he

/-- **Vollständiger Graph** auf der Knotenmenge `V`: alle 2-elementigen Teilmengen von `V` sind Kanten.
(`V.powersetCard 2` ist die Menge aller 2-elementigen Teilmengen von `V`.) -/
def vollstaendig (V : Finset α) : Graph α where
  V := V
  E := V.powersetCard 2
  kante_teilmenge := by
    intro e he                    -- Sei e eine 2-elementige Teilmenge von V.
    exact (Finset.mem_powersetCard.mp he).1   -- erster Teil: e ⊆ V. (".1" = erster Teil von ∧)
  kante_zwei := by
    intro e he
    exact (Finset.mem_powersetCard.mp he).2   -- zweiter Teil: |e| = 2.

/-- Der vollständige Graph `K_n`. In Lean nehmen wir als Knoten die Zahlen `0, 1, …, n-1`
(`Finset.range n = {0, …, n-1}`).

**Abweichung vom Skript:** Im Skript sind es `n` beliebige Knoten; wir legen die Knoten konkret
als `0, …, n-1` fest (in Lean beginnen natürliche Zahlen bei 0). -/
def K (n : ℕ) : Graph ℕ := vollstaendig (Finset.range n)

/-- **Satz.** Der vollständige Graph `K_n` hat `n·(n-1)/2` Kanten.
Wir zeigen zuerst die Form ohne Division: `2·|E(K_n)| = n·(n-1)` (für `n ≥ 1`).

**Abweichung vom Skript:** Statt `|E| = n·(n-1)/2` zeigen wir `2·|E| = n·(n-1)`, weil Division
in ℕ abrundet und das Rechnen umständlich macht; die Skript-Form folgt in `K_kanten`. -/
theorem K_kanten_doppelt (n : ℕ) (hn : 1 ≤ n) : 2 * (K n).E.card = n * (n - 1) := by
  -- Vollständige Induktion über n, beginnend bei n = 1 ("Nat.le_induction" = Induktion ab einem Startwert)
  induction n, hn using Nat.le_induction with
  | base =>
    -- Induktionsbasis n = 1: K_1 hat einen Knoten und 0 Kanten, und 1·0 = 0.
    rfl                           -- Lean rechnet beide Seiten aus: 0 = 0. ("rfl" = per Definition gleich)
  | succ n hn ih =>
    -- Induktionsschritt n → n+1. Induktionsannahme ih : 2·|E(K_n)| = n·(n-1).
    -- Wir betrachten den Knoten v = n von K_{n+1} (die übrigen Knoten sind 0, …, n-1).
    -- Die Kanten von K_{n+1} sind: die Kanten von K_n (ohne v) und die n neuen Kanten {i, n} mit v.
    -- (Die neuen Kanten schreiben wir als "insert n s" = s ∪ {n} für 1-elementige s = {i} ⊆ {0,…,n-1}.)
    have hzerl : (K (n + 1)).E
        = (K n).E ∪ ((Finset.range n).powersetCard 1).image (insert n) := by
      show (Finset.range (n + 1)).powersetCard 2 = (Finset.range n).powersetCard 2 ∪ _
                                  -- Ziel umschreiben: Kanten von K = 2-elementige Teilmengen ("show")
      rw [Finset.range_add_one]   -- {0,…,n} = {0,…,n-1} ∪ {n}
      exact Finset.powersetCard_succ_insert Finset.notMem_range_self 1
                                  -- Mathlib-Regel: 2-Teilmengen von s ∪ {n} = 2-Teilmengen von s
                                  -- und (1-Teilmengen von s) ∪ {n}, falls n ∉ s.
    -- Die beiden Teile sind disjunkt: Alte Kanten enthalten n nicht, neue Kanten schon.
    have hdisj : Disjoint (K n).E (((Finset.range n).powersetCard 1).image (insert n)) := by
      rw [Finset.disjoint_left]   -- disjunkt heißt: kein e liegt in beiden Mengen
      intro e he halt             -- Sei e eine alte Kante (he) und auch eine neue Kante (halt).
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp halt
                                  -- e ist neu, also e = s ∪ {n} für ein s ("obtain" packt ∃ aus)
      have hn_in_e : n ∈ e := by
        rw [← hs]                 -- Ersetze e durch insert n s (Gleichung hs rückwärts: "←")
        exact Finset.mem_insert_self n s   -- n ∈ s ∪ {n}
      have he_sub : e ⊆ Finset.range n := (K n).kante_teilmenge e he
                                  -- e ist alte Kante, also e ⊆ {0,…,n-1}
      exact Finset.notMem_range_self (he_sub hn_in_e)
                                  -- also n ∈ {0,…,n-1}: Widerspruch.
    -- Es gibt genau n neue Kanten (eine für jeden der n Nachbarn von v).
    have hneu : (((Finset.range n).powersetCard 1).image (insert n)).card = n := by
      rw [Finset.card_image_of_injOn]   -- "s ↦ s ∪ {n}" ist injektiv (wird unten gezeigt), also
                                        -- hat das Bild so viele Elemente wie die Ausgangsmenge.
      · rw [Finset.card_powersetCard, Finset.card_range, Nat.choose_one_right]
                                  -- Anzahl 1-elementiger Teilmengen von {0,…,n-1} = (n über 1) = n
      · intro s hs t ht hst       -- Injektivität: aus s ∪ {n} = t ∪ {n} folgt s = t
        have hns : n ∉ s := fun h => Finset.notMem_range_self ((Finset.mem_powersetCard.mp hs).1 h)
                                  -- n ∉ s, da s ⊆ {0,…,n-1} ("fun h => ..." : aus n ∈ s folgt Widerspruch)
        have hnt : n ∉ t := fun h => Finset.notMem_range_self ((Finset.mem_powersetCard.mp ht).1 h)
        calc s = (insert n s).erase n := (Finset.erase_insert hns).symm  -- (s ∪ {n}) \ {n} = s
          _ = (insert n t).erase n := by rw [hst]                        -- nach Annahme hst
          _ = t := Finset.erase_insert hnt                               -- (t ∪ {n}) \ {n} = t
    -- Jetzt die Rechnung aus dem Skript:  n + n(n-1)/2 = (n+1)·n/2, hier mit 2 multipliziert.
    calc 2 * (K (n + 1)).E.card
        = 2 * ((K n).E.card + n) := by
          rw [hzerl, Finset.card_union_of_disjoint hdisj, hneu]  -- |alte ∪ neue| = |alte| + n
      _ = 2 * (K n).E.card + 2 * n := by ring                    -- ausmultiplizieren
      _ = n * (n - 1) + 2 * n := by rw [ih]                      -- Induktionsannahme
      _ = (n + 1) * (n + 1 - 1) := by
          -- Wegen n ≥ 1 schreiben wir n = k + 1 (dann gibt es kein Problem mit "n - 1" in ℕ).
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel]   -- (k+1) - 1 = k usw.
          ring                             -- (k+1)k + 2(k+1) = (k+2)(k+1): ausmultiplizieren

/-- **Satz (Skript-Form).** Der vollständige Graph `K_n` hat `n·(n-1)/2` Kanten (`n ≥ 1`).
(`/` ist in ℕ die ganzzahlige Division; da `n·(n-1)` gerade ist, geht sie auf.) -/
theorem K_kanten (n : ℕ) (hn : 1 ≤ n) : (K n).E.card = n * (n - 1) / 2 := by
  have h := K_kanten_doppelt n hn   -- 2·|E| = n·(n-1)
  omega                             -- also |E| = n·(n-1)/2 (einfaches Nachrechnen, "omega")

/-! ### Teilgraphen, Vereinigung, Schnitt, Komplement, induzierter Teilgraph -/

/-- `G₂` ist ein **Teilgraph** von `G₁`, wenn `V₂ ⊆ V₁` und `E₂ ⊆ E₁`. -/
def Teilgraph (G₂ G₁ : Graph α) : Prop := G₂.V ⊆ G₁.V ∧ G₂.E ⊆ G₁.E

/-- **Vereinigung** `G₁ ∪ G₂ = (V₁ ∪ V₂, E₁ ∪ E₂)`. -/
def vereinigung (G₁ G₂ : Graph α) : Graph α where
  V := G₁.V ∪ G₂.V
  E := G₁.E ∪ G₂.E
  kante_teilmenge := by
    intro e he                       -- Sei e ∈ E₁ ∪ E₂.
    rcases Finset.mem_union.mp he with h1 | h2   -- Fall e ∈ E₁ oder Fall e ∈ E₂ ("rcases ... | ...")
    · exact (G₁.kante_teilmenge e h1).trans Finset.subset_union_left   -- e ⊆ V₁ ⊆ V₁ ∪ V₂
    · exact (G₂.kante_teilmenge e h2).trans Finset.subset_union_right  -- e ⊆ V₂ ⊆ V₁ ∪ V₂
  kante_zwei := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact G₁.kante_zwei e h1
    · exact G₂.kante_zwei e h2

/-- **Schnitt** `G₁ ∩ G₂ = (V₁ ∩ V₂, E₁ ∩ E₂)`. -/
def schnitt (G₁ G₂ : Graph α) : Graph α where
  V := G₁.V ∩ G₂.V
  E := G₁.E ∩ G₂.E
  kante_teilmenge := by
    intro e he                       -- Sei e ∈ E₁ ∩ E₂, also e ∈ E₁ und e ∈ E₂.
    have h := Finset.mem_inter.mp he
    exact Finset.subset_inter (G₁.kante_teilmenge e h.1) (G₂.kante_teilmenge e h.2)
                                     -- e ⊆ V₁ und e ⊆ V₂, also e ⊆ V₁ ∩ V₂
  kante_zwei := by
    intro e he
    exact G₁.kante_zwei e (Finset.mem_inter.mp he).1

/-- **Komplementgraph** `Ḡ = (V, Ē)` mit `Ē = {{u,v} | u,v ∈ V, u ≠ v, {u,v} ∉ E}`:
alle 2-elementigen Teilmengen von `V`, die keine Kante von `G` sind. -/
def komplement (G : Graph α) : Graph α where
  V := G.V
  E := (G.V.powersetCard 2).filter (fun e => e ∉ G.E)
  kante_teilmenge := by
    intro e he
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).1
  kante_zwei := by
    intro e he
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Der **von `V'` induzierte Teilgraph**: Knoten `V'`, Kanten alle `{u,v} ∈ E` mit `u, v ∈ V'`
(d. h. `{u,v} ⊆ V'`). -/
def induziert (G : Graph α) (V' : Finset α) : Graph α where
  V := V'
  E := G.E.filter (fun e => e ⊆ V')
  kante_teilmenge := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  kante_zwei := by
    intro e he
    exact G.kante_zwei e (Finset.mem_filter.mp he).1

/-- Der Graph `G` aus dem Beispiel des Skripts zu Teilgraphen. -/
def beispielG : Graph ℕ where
  V := {1, 2, 3, 4}
  E := {{1, 2}, {1, 3}, {1, 4}, {2, 4}, {3, 4}}
  kante_teilmenge := by decide
  kante_zwei := by decide

/-- Beispiel: Der von `{1,3,4}` induzierte Teilgraph hat die Kanten `{1,3},{1,4},{3,4}`,
und der Komplementgraph von `G` hat nur die Kante `{2,3}`. (Nachrechnen mit `decide`.) -/
example : (beispielG.induziert {1, 3, 4}).E = {{1, 3}, {1, 4}, {3, 4}} ∧
    beispielG.komplement.E = {{2, 3}} := by decide

/-! ### Wege, Kreise, Zusammenhang -/

/-- Die Kanten eines Kantenzugs `[v₁, v₂, …, v_k]`: die Liste `[{v₁,v₂}, {v₂,v₃}, …, {v_{k-1},v_k}]`.
(Rekursive Definition: für eine Liste `u :: v :: rest`, die mit `u, v` beginnt, ist die erste Kante
`{u, v}`, danach folgen die Kanten von `v :: rest`; Listen mit weniger als 2 Knoten haben keine Kanten.)

**Abweichung vom Skript:** Im Skript ist ein Weg eine Menge von Kanten. Wir speichern stattdessen
die Folge der besuchten Knoten (Liste); daraus ergeben sich die Kanten. So kann man Durchläufe
durch einen Knoten zählen und die Reihenfolge der Kanten ist festgelegt. -/
def kanten : List α → List (Finset α)
  | u :: v :: rest => {u, v} :: kanten (v :: rest)
  | _ => []

/-- **Definition (Weg).** `l = [v₁, …, v_k]` ist ein Weg von `u` nach `v` in `G`: er beginnt in `u`
(`l.head? = some u`, d. h. das erste Element ist `u`), endet in `v` (letztes Element ist `v`),
besucht nur Knoten aus `V`, und alle Kanten `{v_i, v_{i+1}}` liegen in `E`.

**Abweichung vom Skript:** Weg als Knotenliste statt als Kantenmenge (siehe `kanten`). -/
structure IstWeg (G : Graph α) (l : List α) (u v : α) : Prop where
  /-- erster Knoten ist `u` -/
  anfang : l.head? = some u
  /-- letzter Knoten ist `v` -/
  ende : l.getLast? = some v
  /-- alle Knoten liegen in `V` -/
  knoten : ∀ x ∈ l, x ∈ G.V
  /-- alle Kanten liegen in `E` -/
  kanten_in_E : ∀ e ∈ kanten l, e ∈ G.E

/-- **Definition (Kreis).** Ein Weg von `u` nach `u`. Damit z. B. `[u, v, u]` (einmal hin und
dieselbe Kante zurück) nicht als Kreis zählt, verlangen wir zusätzlich: mindestens eine Kante,
und keine Kante kommt doppelt vor (`Nodup` = "keine Duplikate").

**Abweichung vom Skript:** Das Skript verlangt nur `v₁ = v_k`. Die zusätzlichen Bedingungen
(mindestens eine Kante, keine Kante doppelt) schließen triviale "Kreise" wie `[u]` oder `[u, v, u]` aus. -/
def IstKreis (G : Graph α) (l : List α) (u : α) : Prop :=
  G.IstWeg l u u ∧ kanten l ≠ [] ∧ (kanten l).Nodup

/-- `G` ist **zyklisch**, wenn `G` einen Kreis enthält; sonst **kreisfrei** (azyklisch). -/
def Zyklisch (G : Graph α) : Prop := ∃ l u, G.IstKreis l u

/-- `G` ist **zusammenhängend**, wenn es für alle `u ≠ v` aus `V` einen Weg von `u` nach `v` gibt. -/
def Zusammenhaengend (G : Graph α) : Prop :=
  ∀ u ∈ G.V, ∀ v ∈ G.V, u ≠ v → ∃ l, G.IstWeg l u v

/-! ### Grad eines Knotens -/

/-- **Grad** von `u`: `deg_G(u) = |{v | {u,v} ∈ E}|`. -/
def grad (G : Graph α) (u : α) : ℕ := (G.V.filter (fun v => {u, v} ∈ G.E)).card

/-- `u` heißt **isoliert**, wenn `deg_G(u) = 0`. -/
def Isoliert (G : Graph α) (u : α) : Prop := G.grad u = 0

/-- **Beispiel.** Im vollständigen Graphen `K_n` hat jeder Knoten den Grad `n - 1`,
da er mit allen anderen `n - 1` Knoten verbunden ist. -/
theorem grad_K (n u : ℕ) (hu : u < n) : (K n).grad u = n - 1 := by
  -- Die Nachbarn von u sind genau alle Knoten außer u selbst: {0,…,n-1} \ {u}.
  have hmenge : (K n).V.filter (fun v => {u, v} ∈ (K n).E) = (Finset.range n).erase u := by
    ext v                         -- Mengengleichheit: zeige v ∈ links ↔ v ∈ rechts ("ext")
    rw [Finset.mem_filter]
    show v ∈ Finset.range n ∧ {u, v} ∈ (Finset.range n).powersetCard 2 ↔ _
    rw [Finset.mem_erase, Finset.mem_powersetCard, Finset.card_pair_eq_two_iff, Finset.mem_range]
                                  -- {u,v} ist Kante ↔ {u,v} ⊆ V und u ≠ v
    constructor                   -- "↔": beide Richtungen ("constructor")
    · intro ⟨hv, _, huv⟩          -- "→": v < n und u ≠ v
      exact ⟨fun h => huv h.symm, hv⟩   -- also v ≠ u und v < n
    · intro ⟨hvu, hv⟩             -- "←": v ≠ u und v < n
      refine ⟨hv, ?_, fun h => hvu h.symm⟩  -- zu zeigen bleibt nur {u,v} ⊆ {0,…,n-1}
                                  -- ("refine" = exact mit Lücke ?_, die wir danach füllen)
      intro x hx                  -- Sei x ∈ {u, v}.
      rw [Finset.mem_insert, Finset.mem_singleton] at hx   -- d. h. x = u oder x = v
      rw [Finset.mem_range]
      rcases hx with rfl | rfl    -- Fall x = u / Fall x = v
      · exact hu                  -- u < n
      · exact hv                  -- v < n
  rw [grad, hmenge, Finset.card_erase_of_mem (Finset.mem_range.mpr hu), Finset.card_range]
                                  -- |{0,…,n-1} \ {u}| = n - 1

/-- Der Graph aus dem Beispiel zum Grad (Knoten `u₁, …, u₆` heißen hier `1, …, 6`). -/
def gradBeispiel : Graph ℕ where
  V := {1, 2, 3, 4, 5, 6}
  E := {{1, 2}, {2, 3}, {4, 5}, {5, 1}, {6, 1}, {6, 2}, {6, 5}, {6, 3}, {6, 4}}
  kante_teilmenge := by decide
  kante_zwei := by decide

/-- Beispiel: `deg(u₁)=3, deg(u₂)=3, deg(u₃)=2, deg(u₄)=2, deg(u₅)=3, deg(u₆)=5`. -/
example : gradBeispiel.grad 1 = 3 ∧ gradBeispiel.grad 2 = 3 ∧ gradBeispiel.grad 3 = 2 ∧
    gradBeispiel.grad 4 = 2 ∧ gradBeispiel.grad 5 = 3 ∧ gradBeispiel.grad 6 = 5 := by decide

/-- **Hilfssatz.** Der Grad von `u` ist die Anzahl der Kanten, die `u` enthalten:
`deg_G(u) = |{e ∈ E | u ∈ e}|`. (Jeder Nachbar `v` entspricht genau der Kante `{u, v}`.) -/
theorem grad_eq_inzident (G : Graph α) (u : α) :
    G.grad u = (G.E.filter (fun e => u ∈ e)).card := by
  -- Wir geben eine Bijektion "Nachbar v ↦ Kante {u, v}" an; dann sind beide Mengen gleich groß.
  apply Finset.card_bij (fun v _ => ({u, v} : Finset α))
                                  -- ("apply" = es genügt, die Voraussetzungen der Regel zu zeigen;
                                  --  hier: wohldefiniert, injektiv, surjektiv)
  · -- (1) Wohldefiniert: {u, v} ist eine Kante, die u enthält.
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hv.2, Finset.mem_insert_self u {v}⟩
  · -- (2) Injektiv: aus {u, v} = {u, w} folgt v = w.
    intro v hv w hw hvw
    have hv' : u ≠ v := G.adjazent_ne (Finset.mem_filter.mp hv).2
    have hw_mem : w ∈ ({u, v} : Finset α) := by
      rw [hvw]                    -- w ∈ {u, w} ...
      simp                        -- ... ist offensichtlich.
    rw [Finset.mem_insert, Finset.mem_singleton] at hw_mem   -- also w = u oder w = v
    rcases hw_mem with hwu | hwv
    · -- Fall w = u: unmöglich, denn {u, w} ist eine Kante, also u ≠ w.
      have hw' : u ≠ w := G.adjazent_ne (Finset.mem_filter.mp hw).2
      exact absurd hwu.symm hw'   -- Widerspruch ("absurd": aus P und ¬P folgt alles)
    · exact hwv.symm              -- Fall w = v: fertig.
  · -- (3) Surjektiv: jede Kante e mit u ∈ e hat die Form {u, v} für einen Nachbarn v.
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨heE, hue⟩ := he       -- e ∈ E und u ∈ e
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (G.kante_zwei e heE)
                                  -- |e| = 2, also e = {x, y} mit x ≠ y
    rw [Finset.mem_insert, Finset.mem_singleton] at hue      -- u = x oder u = y
    rcases hue with rfl | rfl
    · -- Fall u = x: Nachbar ist y.
      refine ⟨y, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨G.kante_teilmenge _ heE (by simp), heE⟩
    · -- Fall u = y: Nachbar ist x (und {y, x} = {x, y}).
      refine ⟨x, ?_, Finset.pair_comm _ _⟩
      rw [Finset.mem_filter, Finset.pair_comm]
      exact ⟨G.kante_teilmenge _ heE (by simp), heE⟩

/-- **Zusatz (Handschlaglemma, nicht im Skript).** `Σ_{v ∈ V} deg_G(v) = 2·|E|`.
Beweis durch doppeltes Abzählen der Paare (Knoten v, Kante e) mit `v ∈ e`:
pro Knoten gezählt ergibt das die Summe der Grade, pro Kante gezählt ergibt es `2` je Kante. -/
theorem handschlag (G : Graph α) : ∑ v ∈ G.V, G.grad v = 2 * G.E.card := by
  calc ∑ v ∈ G.V, G.grad v
      = ∑ v ∈ G.V, (G.E.filter (fun e => v ∈ e)).card := by
        -- Grad = Anzahl der Kanten an v (Hilfssatz oben), für jeden Summanden
        apply Finset.sum_congr rfl
        intro v _
        exact G.grad_eq_inzident v
    _ = ∑ e ∈ G.E, (G.V.filter (fun v => v ∈ e)).card :=
        -- doppeltes Abzählen (Mathlib-Lemma): Zählen nach Knoten = Zählen nach Kanten
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v e => v ∈ e)
    _ = ∑ e ∈ G.E, 2 := by
        -- Jede Kante e enthält genau 2 Knoten aus V.
        apply Finset.sum_congr rfl
        intro e he
        have hfilter : G.V.filter (fun v => v ∈ e) = e := by
          ext v
          rw [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨G.kante_teilmenge e he h, h⟩⟩
        rw [hfilter]
        exact G.kante_zwei e he
    _ = 2 * G.E.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]   -- |E| Summanden 2 ergeben 2·|E|

/-- **Zusatz (Folgerung, nicht im Skript).** Die Anzahl der Knoten mit ungeradem Grad ist gerade.
Denn die Summe aller Grade ist `2·|E|`, also gerade; eine Summe ist aber genau dann gerade,
wenn sie eine gerade Anzahl ungerader Summanden hat. -/
theorem anzahl_ungerade_grad_gerade (G : Graph α) :
    Even (G.V.filter (fun v => Odd (G.grad v))).card := by
  rw [← Finset.even_sum_iff_even_card_odd]   -- gerade Anzahl ungerader Summanden ↔ Summe gerade
  rw [handschlag]                            -- die Summe ist 2·|E| ...
  exact even_two_mul _                       -- ... und das ist gerade.

/-! ### 6.2.1 Gleichheit und Isomorphie -/

/-- **Gleichheit von Graphen.** `G₁ = G₂` genau dann, wenn `V₁ = V₂` und `E₁ = E₂`. -/
theorem gleich_iff (G₁ G₂ : Graph α) : G₁ = G₂ ↔ G₁.V = G₂.V ∧ G₁.E = G₂.E := by
  constructor
  · intro h                       -- "→": Sind die Graphen gleich, ...
    rw [h]                        -- ... so ersetzen wir G₁ durch G₂ ...
    exact ⟨rfl, rfl⟩              -- ... und V₂ = V₂, E₂ = E₂ gilt trivial.
  · intro ⟨hV, hE⟩                -- "←": V₁ = V₂ und E₁ = E₂ ...
    exact Graph.ext hV hE         -- ... dann sind die Paare (V, E) gleich.

/-- **Isomorphie.** `G₁ ≅ G₂`, wenn es eine Bijektion `f : V₁ → V₂` gibt mit
`{u,v} ∈ E₁ ⟺ {f(u), f(v)} ∈ E₂` für alle `u, v ∈ V₁`.
(In Lean: `f : G₁.V ≃ G₂.V` ist eine Bijektion zwischen den Knotenmengen; ein Element `u` von
`G₁.V` als Typ ist ein Knoten zusammen mit dem Nachweis `u ∈ V₁`; `u.1` ist der Knoten selbst.)

**Abweichung vom Skript:** Beide Graphen haben Knoten aus demselben Typ `α` (im Skript dürfen die
Knotenmengen beliebig sein, z. B. Zahlen und Buchstaben), damit `≅` eine Relation auf `Graph α` ist. -/
def Isomorph (G₁ G₂ : Graph α) : Prop :=
  ∃ f : G₁.V ≃ G₂.V, ∀ u v : G₁.V, ({u.1, v.1} ∈ G₁.E ↔ {(f u).1, (f v).1} ∈ G₂.E)

/-- **Aufgabe.** Die Relation `≅` auf Graphen ist eine Äquivalenzrelation. -/
theorem isomorph_aequivalenz : Equivalence (@Isomorph α _) where
  refl G := ⟨Equiv.refl G.V, fun _ _ => Iff.rfl⟩
    -- reflexiv: die Identität id : V → V ist eine Bijektion, die Kanten auf Kanten abbildet
  symm := by
    -- symmetrisch: ist f eine Isomorphie G₁ → G₂, dann ist die Umkehrabbildung f⁻¹ eine von G₂ → G₁.
    intro G₁ G₂ ⟨f, hf⟩
    refine ⟨f.symm, ?_⟩           -- Kandidat: f⁻¹ ("f.symm")
    intro u v                     -- Seien u, v ∈ V₂.
    rw [hf (f.symm u) (f.symm v), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                                  -- {f⁻¹u, f⁻¹v} ∈ E₁ ↔ {f(f⁻¹u), f(f⁻¹v)} = {u, v} ∈ E₂
  trans := by
    -- transitiv: Hintereinanderausführung g ∘ f zweier Isomorphien ist eine Isomorphie.
    intro G₁ G₂ G₃ ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f.trans g, ?_⟩        -- Kandidat: g ∘ f
    intro u v
    exact (hf u v).trans (hg (f u) (f v))
                                  -- {u,v} ∈ E₁ ↔ {f u, f v} ∈ E₂ ↔ {g(f u), g(f v)} ∈ E₃

-- Skript: Beispiel zur Isomorphie (5-Kreis mit Knoten 1..5 bzw. A..E) – nicht formalisiert, weil
-- die Knotenmengen verschiedene Typen hätten; die Rechnung ist reines Nachprüfen von 5 Kanten.

/-! ## 6.3 Eulergraphen -/

/-- **Eulertour.** Ein Weg `l` von `u` nach `u`, der jede Kante aus `E` genau einmal enthält:
alle Kanten von `E` kommen vor, und keine Kante kommt doppelt vor. -/
def IstEulertour (G : Graph α) (l : List α) (u : α) : Prop :=
  G.IstWeg l u u ∧ (kanten l).Nodup ∧ ∀ e ∈ G.E, e ∈ kanten l

/-- `G` heißt **eulersch**, wenn `G` eine Eulertour enthält. -/
def Eulersch (G : Graph α) : Prop := ∃ l u, G.IstEulertour l u

/-- **Eulerweg** von `u` nach `w`: ein Weg, der jede Kante genau einmal enthält.
Er heißt **offen**, wenn `u ≠ w`. -/
def IstEulerweg (G : Graph α) (l : List α) (u w : α) : Prop :=
  G.IstWeg l u w ∧ (kanten l).Nodup ∧ ∀ e ∈ G.E, e ∈ kanten l

/-- Eine Eulertour ist ein Eulerweg (mit gleichem Anfangs- und Endknoten). -/
theorem eulertour_ist_eulerweg (G : Graph α) (l : List α) (u : α) (h : G.IstEulertour l u) :
    G.IstEulerweg l u u := h      -- Die Definitionen stimmen für w = u wörtlich überein.

/-- **Hilfssatz (Zählen der Durchläufe).** Für einen Kantenzug `l = [x, …]` und einen Knoten `v` gilt:
(Anzahl Kanten von `l`, die `v` enthalten) + [`v` ist Anfangsknoten] + [`v` ist Endknoten]
`= 2 · `(Anzahl der Besuche von `v` in `l`).

Das ist die Beobachtung aus dem Skript: Bei jedem Durchlaufen von `v` werden zwei Kanten
benutzt (eine hinein, eine heraus); nur am Anfang fehlt die "hinein"-Kante und am Ende die
"heraus"-Kante. (`if P then 1 else 0` ist 1, falls `P` gilt, sonst 0.
`List.countP p` zählt die Listenelemente mit Eigenschaft `p`, `List.count v` die Vorkommen von `v`.) -/
theorem durchlaeufe_zaehlen (G : Graph α) (v : α) (x : α) (l : List α)
    (hE : ∀ e ∈ kanten (x :: l), e ∈ G.E) :
    (kanten (x :: l)).countP (fun e => v ∈ e) + (if x = v then 1 else 0)
      + (if (x :: l).getLast? = some v then 1 else 0) = 2 * (x :: l).count v := by
  -- Induktion über die Länge des Kantenzugs (über die Restliste l), für beliebigen Startknoten x
  -- ("generalizing x": die Induktionsannahme gilt dann für jeden Startknoten)
  induction l generalizing x with
  | nil =>
    -- Induktionsbasis: der Kantenzug [x] besteht nur aus x und hat keine Kanten.
    -- Dann: 0 + [x = v] + [x = v] = 2·[x = v].
    by_cases h : x = v            -- Fall x = v / Fall x ≠ v ("by_cases")
    · simp [kanten, h]            -- 0 + 1 + 1 = 2·1 (Nachrechnen)
    · simp [kanten, h]            -- 0 + 0 + 0 = 2·0
  | cons y rest ih =>
    -- Induktionsschritt: der Kantenzug x, y, … beginnt mit der Kante {x, y},
    -- danach folgt der kürzere Kantenzug y, … (für ihn gilt die Induktionsannahme ih).
    have hxy : x ≠ y := G.adjazent_ne (hE {x, y} (by simp [kanten]))
                                  -- {x, y} ist eine Kante, also x ≠ y
    have hrest : ∀ e ∈ kanten (y :: rest), e ∈ G.E := by
      intro e he                  -- auch alle Kanten des Rest-Kantenzugs liegen in E
      exact hE e (by simp [kanten, he])
    have ihy := ih y hrest        -- Induktionsannahme für den Kantenzug y, …
    -- Rechenregeln (jeweils nur Definitionen einsetzen):
    -- (a) Kanten an v: die Kante {x, y} zählt mit, falls v ∈ {x, y}
    have h1 : (kanten (x :: y :: rest)).countP (fun e => v ∈ e)
        = (kanten (y :: rest)).countP (fun e => v ∈ e)
          + (if v ∈ ({x, y} : Finset α) then 1 else 0) := by
      simp [kanten, List.countP_cons]
    -- (b) Der Endknoten ändert sich nicht, wenn man vorne x anhängt.
    have h2 : (x :: y :: rest).getLast? = (y :: rest).getLast? := List.getLast?_cons_cons
    -- (c) Besuche von v: ein Besuch mehr, falls x = v.
    have h3 : (x :: y :: rest).count v = (y :: rest).count v + (if x = v then 1 else 0) := by
      simp [List.count_cons]
    -- (d) Wegen x ≠ y gilt [v ∈ {x, y}] = [x = v] + [y = v].
    have h4 : (if v ∈ ({x, y} : Finset α) then 1 else 0)
        = (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
      by_cases hx : x = v
      · subst hx                  -- Fall x = v (ersetze v durch x, "subst"): 1 = 1 + 0, da y ≠ x
        simp [Ne.symm hxy]
      · by_cases hy : y = v
        · subst hy                -- Fall y = v: 1 = 0 + 1
          simp [hx]
        · -- Fall x ≠ v und y ≠ v: 0 = 0 + 0
          simp only [hx, hy, if_false, Finset.mem_insert, Finset.mem_singleton]
          rw [if_neg]
          intro h
          rcases h with h | h
          · exact hx h.symm
          · exact hy h.symm
    rw [h1, h2, h3, h4]           -- alles einsetzen ...
    omega                         -- ... und mit der Induktionsannahme ihy nachrechnen.

/-- **Hilfssatz.** Ist `l` ein Kantenzug, der jede Kante aus `E` genau einmal enthält,
dann ist `deg_G(v)` = Anzahl der Kanten von `l`, die `v` enthalten. -/
theorem grad_eq_countP (G : Graph α) (l : List α) (hnodup : (kanten l).Nodup)
    (hin : ∀ e ∈ kanten l, e ∈ G.E) (halle : ∀ e ∈ G.E, e ∈ kanten l) (v : α) :
    G.grad v = (kanten l).countP (fun e => v ∈ e) := by
  -- E ist genau die Menge der Kanten von l.
  have hE : G.E = (kanten l).toFinset := by
    ext e
    rw [List.mem_toFinset]
    exact ⟨halle e, hin e⟩
  -- Also: Kanten an v in E = Kanten an v in l (als Menge).
  have hfilter : G.E.filter (fun e => v ∈ e) = ((kanten l).filter (fun e => v ∈ e)).toFinset := by
    ext e
    simp [hE]
  rw [grad_eq_inzident, hfilter, List.toFinset_card_of_nodup (hnodup.filter _),
    List.countP_eq_length_filter]
    -- Da in l keine Kante doppelt vorkommt, hat die Menge so viele Elemente wie die Liste.

/-- **Grad-Formel für Eulerwege.** Ist `l` ein Eulerweg von `u` nach `w`, so gilt für jeden Knoten `v`:
`deg(v) + [u = v] + [w = v] = 2 · (Anzahl der Besuche von v)`. -/
theorem eulerweg_grad (G : Graph α) (l : List α) (u w : α) (h : G.IstEulerweg l u w) (v : α) :
    G.grad v + (if u = v then 1 else 0) + (if w = v then 1 else 0) = 2 * l.count v := by
  obtain ⟨hweg, hnodup, halle⟩ := h   -- l ist ein Weg, ohne doppelte Kanten, mit allen Kanten
  cases l with                         -- Fallunterscheidung: l leer oder l = x :: rest
  | nil => exact absurd hweg.anfang (by simp)   -- leere Liste hat keinen Anfangsknoten: unmöglich
  | cons x rest =>
    have hx : x = u := by simpa using hweg.anfang   -- der erste Knoten x ist u
                                                    -- ("simpa" = vereinfachen, dann exact)
    subst hx
    have hl := durchlaeufe_zaehlen G v x rest hweg.kanten_in_E   -- Zählen der Durchläufe
    rw [hweg.ende] at hl                                      -- der letzte Knoten ist w
    rw [grad_eq_countP G (x :: rest) hnodup hweg.kanten_in_E halle v]   -- Grad = Kanten an v
    simpa using hl

/-- **Satz von Euler** (`SatzEuler`). Wenn ein Graph eulersch ist, dann ist der Grad jedes Knotens gerade.

(Das Skript setzt zusätzlich "zusammenhängend" voraus, damit die Tour jeden Knoten besucht. Das
brauchen wir nicht: Ein Knoten, den die Tour nicht besucht, liegt auf keiner Kante, hat also Grad 0,
und 0 ist gerade. Unsere Formel aus `eulerweg_grad` deckt beide Fälle gleichzeitig ab.)

**Abweichung vom Skript:** Die Voraussetzung "zusammenhängend" ist weggelassen (sie wird nicht
gebraucht, s. o.); der Satz ist also etwas allgemeiner. -/
theorem satz_euler (G : Graph α) (hG : G.Eulersch) (v : α) : Even (G.grad v) := by
  obtain ⟨l, u, htour⟩ := hG      -- Sei l eine Eulertour von u nach u.
  have hz := eulerweg_grad G l u u htour v
                                  -- deg(v) + [u = v] + [u = v] = 2·k, k = Anzahl der Besuche von v
  by_cases huv : u = v
  · -- Fall: v ist Anfangs- und Endknoten. Dann deg(v) + 2 = 2k, also deg(v) = 2(k-1).
    rw [if_pos huv] at hz
    exact ⟨l.count v - 1, by omega⟩   -- "gerade" heißt: deg(v) = r + r für ein r
  · -- Fall: v ist nicht Anfangs-/Endknoten. Dann deg(v) = 2k.
    rw [if_neg huv] at hz
    exact ⟨l.count v, by omega⟩

/-- **Folgerung.** `K_n` mit geradem `n ≥ 2` ist nicht eulersch, denn jeder Knoten hat den
ungeraden Grad `n - 1`. (Das Skript folgert aus `SatzEuler2`, dass `K_n` für ungerades `n`
eulersch ist; diese Richtung ist hier nicht formalisiert, siehe unten.)

**Abweichung vom Skript:** Zusatz; im Skript steht nur die Folgerung für ungerades `n`. -/
theorem K_gerade_nicht_eulersch (n : ℕ) (hn : 2 ≤ n) (hgerade : Even n) : ¬ (K n).Eulersch := by
  intro heuler                    -- Annahme (für Widerspruch): K_n ist eulersch.
  have hgrad := satz_euler (K n) heuler 0     -- Nach dem Satz von Euler ist deg(0) gerade.
  rw [grad_K n 0 (by omega)] at hgrad         -- Aber deg(0) = n - 1.
  obtain ⟨k, hk⟩ := hgerade       -- n = k + k
  obtain ⟨j, hj⟩ := hgrad         -- n - 1 = j + j
  omega                           -- n und n - 1 können nicht beide gerade sein (n ≥ 2).

/-- **Beispiel.** Eine Eulertour im `K_5` (Knoten hier `0, …, 4` statt `1, …, 5`):
`1,2,3,4,5,1,3,5,2,4,1` entspricht `0,1,2,3,4,0,2,4,1,3,0`. (Nachprüfen mit `decide`.)

**Abweichung vom Skript:** Knotennamen um 1 verschoben, weil `K 5` die Knoten `0, …, 4` hat. -/
example : (K 5).IstEulertour [0, 1, 2, 3, 4, 0, 2, 4, 1, 3, 0] 0 := by
  refine ⟨⟨rfl, rfl, by decide, by decide⟩, by decide, by decide⟩
    -- Weg (Anfang, Ende, Knoten, Kanten), keine Kante doppelt, alle Kanten kommen vor.

-- Skript: SatzEuler2 (Umkehrung: zusammenhängend und alle Grade gerade ⇒ eulersch) –
-- nicht formalisiert, weil das Skript selbst nur eine Beweisskizze gibt (Kreise finden und
-- zusammensetzen); ein vollständiger formaler Beweis wäre sehr aufwendig.

/-- **Satz (offener Eulerweg), Richtung "⇒".** Hat ein Graph einen offenen Eulerweg von `u` nach `w`
(`u ≠ w`), so haben `u` und `w` ungeraden Grad und alle anderen Knoten geraden Grad.
Insbesondere beginnt und endet der Eulerweg in den beiden Knoten mit ungeradem Grad.

**Abweichung vom Skript:** Nur die Richtung "⇒" ist formalisiert (die Richtung "⇐" beruht auf
SatzEuler2). Die Voraussetzung "zusammenhängend" wird nicht gebraucht und ist weggelassen. -/
theorem offener_eulerweg (G : Graph α) (l : List α) (u w : α) (huw : u ≠ w)
    (h : G.IstEulerweg l u w) :
    Odd (G.grad u) ∧ Odd (G.grad w) ∧ ∀ v, v ≠ u → v ≠ w → Even (G.grad v) := by
  refine ⟨?_, ?_, ?_⟩             -- drei Teilaussagen
  · -- Startknoten u: deg(u) + 1 + 0 = 2k, also deg(u) = 2(k-1) + 1 ungerade.
    have hz := eulerweg_grad G l u w h u
    rw [if_pos rfl, if_neg (Ne.symm huw)] at hz
    exact ⟨l.count u - 1, by omega⟩   -- "ungerade" heißt: deg = 2r + 1
  · -- Endknoten w: deg(w) + 0 + 1 = 2k, also ungerade.
    have hz := eulerweg_grad G l u w h w
    rw [if_neg huw, if_pos rfl] at hz
    exact ⟨l.count w - 1, by omega⟩
  · -- Jeder andere Knoten v: deg(v) = 2k (zwei Kanten pro Durchlauf), also gerade.
    intro v hvu hvw
    have hz := eulerweg_grad G l u w h v
    rw [if_neg (Ne.symm hvu), if_neg (Ne.symm hvw)] at hz
    exact ⟨l.count v, by omega⟩

-- Skript: offener Eulerweg, Richtung "⇐" (zwei Knoten ungeraden Grades ⇒ offener Eulerweg) –
-- nicht formalisiert, weil der Beweis im Skript auf SatzEuler2 (s. o.) beruht.

/-- **Definition (Hamiltonkreis).** Ein Weg von `u` nach `u`, der alle Knoten aus `V \ {u}` genau
einmal und `u` zweimal (Anfang und Ende) besucht: Lässt man den ersten Knoten weg (`l.tail`), so
kommt jeder Knoten von `V` genau einmal vor. -/
def IstHamiltonkreis (G : Graph α) (l : List α) (u : α) : Prop :=
  G.IstWeg l u u ∧ l.tail.Nodup ∧ ∀ v ∈ G.V, v ∈ l.tail

/-! ## 6.4 Bäume -/

/-! Für Bäume benutzen wir Mathlibs Graphenbegriff `SimpleGraph`, weil der Beweis des Satzes
über die Kantenzahl (Existenz eines Blattes, Entfernen des Blattes) formal sehr aufwendig ist.
Dazu übersetzen wir unseren Graphen `G = (V, E)` in einen Mathlib-Graphen mit Knotentyp `V`. -/

/-- Unser Graph als Mathlib-`SimpleGraph`: `u` und `v` sind adjazent, wenn `{u, v} ∈ E`. -/
def alsSimpleGraph (G : Graph α) : SimpleGraph G.V where
  Adj u v := {u.1, v.1} ∈ G.E
  symm := ⟨fun u v h => by
    rw [Finset.pair_comm]         -- {v,u} = {u,v}
    exact h⟩
  loopless := ⟨fun u h => G.adjazent_ne h rfl⟩    -- keine Schlingen

/-- Lean kann die Adjazenz ausrechnen (nötig, damit Mathlib Grade und Kanten zählen kann). -/
instance (G : Graph α) : DecidableRel G.alsSimpleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable ({u.1, v.1} ∈ G.E))

/-- Der Grad in Mathlibs Sinn stimmt mit unserem Grad überein. -/
theorem grad_alsSimpleGraph (G : Graph α) (v : G.V) :
    G.alsSimpleGraph.degree v = G.grad v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, grad,
    ← Finset.card_map (Function.Embedding.subtype _)]
                                  -- beide Seiten zählen die Nachbarn; links als Elemente von V
  congr 1                         -- es genügt: die Nachbarmengen sind gleich ("congr 1")
  ext w
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype,
    Finset.mem_filter]
  constructor
  · rintro ⟨w', hadj, rfl⟩        -- "rintro" = intro mit Auspacken
    exact ⟨w'.2, hadj⟩
  · rintro ⟨hw, hadj⟩
    exact ⟨⟨w, hw⟩, hadj, rfl⟩

/-- Mathlibs Kantenmenge hat genauso viele Elemente wie unsere Kantenmenge `E`.
Beweis: Nach dem Handschlaglemma (bei uns und in Mathlib) ist `2·|E|` jeweils die Summe der Grade. -/
theorem kanten_alsSimpleGraph (G : Graph α) :
    G.alsSimpleGraph.edgeFinset.card = G.E.card := by
  have h1 := G.alsSimpleGraph.sum_degrees_eq_twice_card_edges   -- Mathlib: Σ deg = 2·|Kanten|
  have h2 := G.handschlag                                       -- bei uns:  Σ deg = 2·|E|
  have h3 : ∑ v : G.V, G.alsSimpleGraph.degree v = ∑ v ∈ G.V, G.grad v := by
    rw [← Finset.sum_attach G.V]  -- Summe über V als Typ = Summe über V als Menge
    exact Finset.sum_congr rfl (fun v _ => grad_alsSimpleGraph G v)   -- gleiche Grade
  omega                           -- 2·|Kanten| = 2·|E|, also |Kanten| = |E|

/-- **Baum.** Ein zusammenhängender, azyklischer Graph. Wir verwenden dafür Mathlibs Begriff
`IsTree` (dort definiert als `Connected ∧ IsAcyclic`, also genau "zusammenhängend und kreisfrei").

**Abweichung vom Skript:** Wir verwenden Mathlibs Begriffe "zusammenhängend" und "kreisfrei"
statt unserer eigenen (`Zusammenhaengend`, `Zyklisch`), weil Mathlib den Satz über die Kantenzahl
schon bewiesen hat. Dass beide Begriffspaare übereinstimmen, ist hier nicht bewiesen. -/
def Baum (G : Graph α) : Prop := G.alsSimpleGraph.IsTree

/-- **Satz** (`prop:baumkanten`). Jeder Baum mit `n` Knoten hat `n - 1` Kanten,
hier ohne Subtraktion formuliert: `|E| + 1 = |V|`.

Beweisidee im Skript (Induktion über `n`): Ein Baum mit `n + 1` Knoten hat einen Knoten vom Grad 1
(ein Blatt). Entfernt man dieses Blatt mit seiner Kante, bleibt ein Baum mit `n` Knoten, der nach
Induktionsannahme `n - 1` Kanten hat; also hatte der ursprüngliche Baum `n` Kanten.
Diesen Beweis führt Mathlib (`SimpleGraph.IsTree.card_edgeFinset`) aus; wir übertragen das Ergebnis.

**Abweichung vom Skript:** Der Beweis benutzt das Mathlib-Lemma statt der Induktion des Skripts
(Blatt finden und entfernen ist formal sehr aufwendig). Die Aussage ist ohne Subtraktion als
`|E| + 1 = |V|` formuliert; die Skript-Form steht in `baum_kanten'`. -/
theorem baum_kanten (G : Graph α) (hG : G.Baum) : G.E.card + 1 = G.V.card := by
  have h := SimpleGraph.IsTree.card_edgeFinset hG   -- Mathlib: |Kanten| + 1 = |Knoten|
  rw [kanten_alsSimpleGraph, Fintype.card_coe] at h -- übersetzen in |E| + 1 = |V|
  exact h

/-- Skript-Form: `|E| = n - 1` für einen Baum mit `n = |V|` Knoten. -/
theorem baum_kanten' (G : Graph α) (hG : G.Baum) : G.E.card = G.V.card - 1 := by
  have h := baum_kanten G hG
  omega

/-- **Wald.** Ein azyklischer (nicht notwendig zusammenhängender) Graph.

**Abweichung vom Skript:** "azyklisch" im Sinn von Mathlib (`IsAcyclic`), wie bei `Baum`. -/
def Wald (G : Graph α) : Prop := G.alsSimpleGraph.IsAcyclic

-- Skript: gerichtete Bäume / DAGs – nur Definitionen im Text, keine Sätze; nicht formalisiert.

/-! ## 6.5 Planare Graphen -/

-- Skript: Eulersche Polyederformel (g = m - n + 2) – nicht formalisiert, weil "planar" und
-- "Gebiet" Begriffe der Geometrie (Zeichnungen in der Ebene) sind, die es in Mathlib nicht gibt.

/-! ## 6.6 Bipartite Graphen -/

/-- `G` ist **bipartit**, wenn man jedem Knoten eine Farbe aus {schwarz, weiß} zuordnen kann, so dass
jede Kante einen schwarzen mit einem weißen Knoten verbindet. Die zwei Farben modellieren wir als
`Bool` (`true` = schwarz, `false` = weiß); `c : α → Bool` ist die Färbung.

**Abweichung vom Skript:** Die Farben {schwarz, weiß} sind als Wahrheitswerte `Bool` kodiert. -/
def Bipartit (G : Graph α) : Prop :=
  ∃ c : α → Bool, ∀ u v, {u, v} ∈ G.E → c u ≠ c v

/-- **Hilfssatz.** Entlang eines Weges von `x` nach `y` wechseln die Farben bei jeder Kante.
Daher hat `y` dieselbe Farbe wie `x` genau dann, wenn der Weg eine gerade Anzahl von Kanten hat. -/
theorem farbe_entlang_weg (G : Graph α) (c : α → Bool) (hc : ∀ u v, {u, v} ∈ G.E → c u ≠ c v)
    (x : α) (l : List α) (y : α) (hE : ∀ e ∈ kanten (x :: l), e ∈ G.E)
    (hy : (x :: l).getLast? = some y) :
    (c y = c x ↔ Even (kanten (x :: l)).length) := by
  induction l generalizing x with
  | nil =>
    -- Induktionsbasis: Weg [x] ohne Kanten; dann y = x und 0 Kanten (0 ist gerade).
    have hyx : x = y := by simpa using hy
    subst hyx
    simp [kanten]
  | cons z rest ih =>
    -- Induktionsschritt: Weg x, z, …, y. Die erste Kante {x, z} wechselt die Farbe.
    have hxz : c x ≠ c z := hc x z (hE {x, z} (by simp [kanten]))
    have hrest : ∀ e ∈ kanten (z :: rest), e ∈ G.E := by
      intro e he
      exact hE e (by simp [kanten, he])
    have ihz := ih z hrest (by rw [← hy]; exact List.getLast?_cons_cons.symm)
                                  -- Induktionsannahme: c y = c z ↔ Rest hat gerade Kantenzahl
    have hlen : (kanten (x :: z :: rest)).length = (kanten (z :: rest)).length + 1 := by
      simp [kanten]               -- eine Kante mehr als der Rest
    rw [hlen, Nat.even_add_one, ← ihz]
                                  -- k + 1 gerade ↔ k nicht gerade ↔ c y ≠ c z
    -- Zu zeigen: c y = c x ↔ ¬ (c y = c z), wobei c x ≠ c z. Da es nur 2 Farben gibt,
    -- prüfen wir alle Farbkombinationen durch (wie eine Wahrheitstabelle).
    cases hcx : c x <;> cases hcz : c z <;> cases hcy : c y <;> simp_all

/-- **Lemma** (`lemma:bipartit-cycle-no-odd`). Jeder Kreis in einem bipartiten Graphen hat eine
gerade Anzahl an Kanten. (Wir zeigen es sogar für jeden geschlossenen Weg von `u` nach `u`.)

Beweis wie im Skript: Die Knoten sind abwechselnd gefärbt. Hätte der Kreis ungerade viele Kanten,
so hätten Anfangs- und Endknoten verschiedene Farben -- sie sind aber gleich.

**Abweichung vom Skript:** Verallgemeinert auf jeden geschlossenen Weg (auch mit doppelten Kanten);
für Kreise im Sinn von `IstKreis` siehe `bipartit_kein_ungerader_kreis`. -/
theorem bipartit_kreis_gerade (G : Graph α) (hG : G.Bipartit) (l : List α) (u : α)
    (hweg : G.IstWeg l u u) : Even (kanten l).length := by
  obtain ⟨c, hc⟩ := hG            -- Sei c eine Schwarz-Weiß-Färbung.
  cases l with
  | nil => exact absurd hweg.anfang (by simp)   -- leere Liste: kein Weg
  | cons x rest =>
    have hx : x = u := by simpa using hweg.anfang   -- erster Knoten ist u
    subst hx
    exact (farbe_entlang_weg G c hc x rest x hweg.kanten_in_E hweg.ende).mp rfl
      -- Endknoten = Anfangsknoten hat trivialerweise dieselbe Farbe, also gerade Kantenzahl.

/-- Folgerung: Ein bipartiter Graph hat keinen Kreis mit ungerader Kantenzahl. -/
theorem bipartit_kein_ungerader_kreis (G : Graph α) (hG : G.Bipartit) (l : List α) (u : α)
    (hkreis : G.IstKreis l u) : ¬ Odd (kanten l).length := by
  rw [Nat.not_odd_iff_even]       -- "nicht ungerade" = "gerade"
  exact bipartit_kreis_gerade G hG l u hkreis.1

-- Skript: K_{3,3} ist nicht planar; K_5 und K_{3,3} sind nicht planar – nicht formalisiert, weil
-- Planarität (s. o.) nicht formalisiert ist. Der rein arithmetische Kern des Widerspruchs im Beweis
-- für K_{3,3} lässt sich aber nachrechnen:

/-- Arithmetischer Kern des Beweises "K_{3,3} ist nicht planar": Aus `4g ≤ 2m` mit `m = 9` und
der Polyederformel `g = m - n + 2 = 9 - 6 + 2` ergibt sich ein Widerspruch.

**Abweichung vom Skript:** Nur die Rechnung ist formalisiert; die Ungleichung `4g ≤ 2m` und die
Polyederformel sind hier Voraussetzungen, da Planarität nicht formalisiert ist. -/
example (g : ℕ) (h_gebiete : 4 * g ≤ 2 * 9) (h_euler : g = 9 - 6 + 2) : False := by
  omega                           -- g = 5, aber 4·5 = 20 > 18: Widerspruch.

/-! ## 6.7 Färbungen -/

/-- Eine **Knotenfärbung mit `k` Farben**: eine Abbildung `c : α → Fin k` (`Fin k = {0, …, k-1}`),
so dass adjazente Knoten verschiedene Farben haben. -/
def IstFaerbung (G : Graph α) (k : ℕ) (c : α → Fin k) : Prop :=
  ∀ u v, {u, v} ∈ G.E → c u ≠ c v

-- Skript: Vierfarbensatz – nur erwähnt (Computer-Beweis), nicht formalisiert.

/-! ## 6.8 Repräsentation von Graphen -/

/-! ### 6.8.1 Adjazenzmatrix -/

/-- **Adjazenzmatrix**: `M i j = 1`, falls `{i, j}` eine Kante ist, sonst `0`. -/
def adjMatrix (G : Graph α) (i j : α) : ℕ := if {i, j} ∈ G.E then 1 else 0

/-- Bei ungerichteten Graphen ist die Adjazenzmatrix symmetrisch: `M i j = M j i`. -/
theorem adjMatrix_symm (G : Graph α) (i j : α) : G.adjMatrix i j = G.adjMatrix j i := by
  unfold adjMatrix                -- Definition einsetzen
  rw [Finset.pair_comm]           -- {i, j} = {j, i}

/-- Der Grad eines Knotens ist die Summe der Einträge seiner Zeile in der Adjazenzmatrix. -/
theorem adjMatrix_zeilensumme (G : Graph α) (i : α) :
    ∑ j ∈ G.V, G.adjMatrix i j = G.grad i := by
  unfold adjMatrix grad           -- Definitionen einsetzen
  rw [Finset.card_filter]         -- Anzahl = Summe von "1 falls Kante, sonst 0"

-- Skript: Adjazenzlisten und implizite Repräsentation – nur Beschreibungen von Datenstrukturen,
-- keine Sätze; nicht formalisiert.

end Graph
end Graphen
end DiskreteStrukturen
