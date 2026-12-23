import DiskreteStrukturen.Chapter02_Logik
import DiskreteStrukturen.Chapter03_Beweise
import DiskreteStrukturen.Chapter04_Mengen
import DiskreteStrukturen.Chapter05_Relationen
import DiskreteStrukturen.Chapter06_Graphen
import DiskreteStrukturen.Chapter07_Algebra

/-!
# Vorspann für `lean_pruefen.py`

Hilfssätze, die die Definitionen der Skript-Formalisierung (Kapitel 2 bis 7) ausrechenbar machen.
Alles hier ist bewiesen (kein `sorry`, keine eigenen Axiome, kein `native_decide`).
-/

namespace Pruef
open DiskreteStrukturen

/-! ## Logik -/
section Logik
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel

instance {V : Type} [Fintype V] [DecidableEq V] (F : Formel V) : Decidable (Tautologie F) :=
  inferInstanceAs (Decidable (∀ B : Belegung V, wert B F = true))
instance {V : Type} [Fintype V] [DecidableEq V] (F : Formel V) : Decidable (Erfuellbar F) :=
  inferInstanceAs (Decidable (∃ B : Belegung V, wert B F = true))
instance {V : Type} [Fintype V] [DecidableEq V] (F G : Formel V) : Decidable (Aequivalent F G) :=
  inferInstanceAs (Decidable (∀ B : Belegung V, wert B F = wert B G))

/-- Anzahl der Belegungen, unter denen `F` wahr ist. -/
def modelle {n : ℕ} (F : Formel (Fin n)) : ℕ :=
  (Finset.univ.filter (fun B : Belegung (Fin n) => wert B F = true)).card

/-- Was sich aus Variablen mit Konstanten `K`, einstelligen Junktoren `U` und zweistelligen Junktoren `Z` bauen lässt. -/
inductive Baubar (K : Set Bool) (U : Set (Bool → Bool)) (Z : Set (Bool → Bool → Bool)) :
    (Belegung ℕ → Bool) → Prop
  | var (i : ℕ) : Baubar K U Z (fun B => B i)
  | konst (c : Bool) (h : c ∈ K) : Baubar K U Z (fun _ => c)
  | ein (u : Bool → Bool) (h : u ∈ U) (f : Belegung ℕ → Bool) (hf : Baubar K U Z f) :
      Baubar K U Z (fun B => u (f B))
  | zwei (z : Bool → Bool → Bool) (h : z ∈ Z) (f g : Belegung ℕ → Bool)
      (hf : Baubar K U Z f) (hg : Baubar K U Z g) : Baubar K U Z (fun B => z (f B) (g B))

/-- Junktormenge funktional vollständig: Zu jeder Formel gibt es eine gleichwertige aus diesen Junktoren. -/
def Vollstaendig (K : Set Bool) (U : Set (Bool → Bool)) (Z : Set (Bool → Bool → Bool)) : Prop :=
  ∀ F : Formel ℕ, Baubar K U Z (fun B => wert B F)

def jNicht : Bool → Bool := semNeg
def jUnd : Bool → Bool → Bool := semUnd
def jOder : Bool → Bool → Bool := semOder
def jImpl : Bool → Bool → Bool := semImpl
def jAequiv : Bool → Bool → Bool := semAequiv
def jNand : Bool → Bool → Bool := fun a b => semNeg (semUnd a b)
def jNor : Bool → Bool → Bool := fun a b => semNeg (semOder a b)

variable {K : Set Bool} {U : Set (Bool → Bool)} {Z : Set (Bool → Bool → Bool)}

theorem baubar_gleich {f g : Belegung ℕ → Bool} (hf : Baubar K U Z f) (h : ∀ B, f B = g B) : Baubar K U Z g := by
  have : f = g := funext h
  exact this ▸ hf

/-- Lassen sich `¬` und `∨` ausdrücken, so ist die Junktormenge vollständig. -/
theorem vollstaendig_aus (hn : ∀ f, Baubar K U Z f → Baubar K U Z (fun B => !f B))
    (ho : ∀ f g, Baubar K U Z f → Baubar K U Z g → Baubar K U Z (fun B => f B || g B)) : Vollstaendig K U Z := by
  intro F
  induction F with
  | wahr => exact baubar_gleich (ho _ _ (.var 0) (hn _ (.var 0))) (fun B => by simp [wert])
  | falsch => exact baubar_gleich (hn _ (ho _ _ (.var 0) (hn _ (.var 0)))) (fun B => by simp [wert])
  | var i => exact .var i
  | neg F h => exact baubar_gleich (hn _ h) (fun B => by simp only [wert]; cases wert B F <;> rfl)
  | und F G h k =>
    exact baubar_gleich (hn _ (ho _ _ (hn _ h) (hn _ k)))
      (fun B => by simp only [wert]; cases wert B F <;> cases wert B G <;> rfl)
  | oder F G h k =>
    exact baubar_gleich (ho _ _ h k) (fun B => by simp only [wert]; cases wert B F <;> cases wert B G <;> rfl)
  | xor F G h k =>
    exact baubar_gleich (ho _ _ (hn _ (ho _ _ (hn _ h) k)) (hn _ (ho _ _ h (hn _ k))))
      (fun B => by simp only [wert]; cases wert B F <;> cases wert B G <;> rfl)
  | impl F G h k =>
    exact baubar_gleich (ho _ _ (hn _ h) k) (fun B => by simp only [wert]; cases wert B F <;> cases wert B G <;> rfl)
  | aequiv F G h k =>
    exact baubar_gleich (ho _ _ (hn _ (ho _ _ h k)) (hn _ (ho _ _ (hn _ h) (hn _ k))))
      (fun B => by simp only [wert]; cases wert B F <;> cases wert B G <;> rfl)

theorem voll_nicht_und : Vollstaendig ∅ {jNicht} {jUnd} := by
  have hn : ∀ f, Baubar ∅ {jNicht} {jUnd} f → Baubar ∅ {jNicht} {jUnd} (fun B => !f B) := by
    intro f h
    refine baubar_gleich (.ein jNicht (Set.mem_singleton _) f h) fun B => ?_
    cases f B <;> rfl
  refine vollstaendig_aus hn fun f g h k => ?_
  refine baubar_gleich (hn _ (.zwei jUnd (Set.mem_singleton _) _ _ (hn f h) (hn g k))) fun B => ?_
  cases f B <;> cases g B <;> rfl
theorem voll_nicht_oder : Vollstaendig ∅ {jNicht} {jOder} := by
  have hn : ∀ f, Baubar ∅ {jNicht} {jOder} f → Baubar ∅ {jNicht} {jOder} (fun B => !f B) := by
    intro f h
    refine baubar_gleich (.ein jNicht (Set.mem_singleton _) f h) fun B => ?_
    cases f B <;> rfl
  refine vollstaendig_aus hn fun f g h k => ?_
  refine baubar_gleich (.zwei jOder (Set.mem_singleton _) f g h k) fun B => ?_
  cases f B <;> cases g B <;> rfl
theorem voll_nicht_impl : Vollstaendig ∅ {jNicht} {jImpl} := by
  have hn : ∀ f, Baubar ∅ {jNicht} {jImpl} f → Baubar ∅ {jNicht} {jImpl} (fun B => !f B) := by
    intro f h
    refine baubar_gleich (.ein jNicht (Set.mem_singleton _) f h) fun B => ?_
    cases f B <;> rfl
  refine vollstaendig_aus hn fun f g h k => ?_
  refine baubar_gleich (.zwei jImpl (Set.mem_singleton _) _ g (hn f h) k) fun B => ?_
  cases f B <;> cases g B <;> rfl
theorem voll_nand : Vollstaendig ∅ ∅ {jNand} := by
  have hn : ∀ f, Baubar ∅ ∅ {jNand} f → Baubar ∅ ∅ {jNand} (fun B => !f B) := by
    intro f h
    refine baubar_gleich (.zwei jNand (Set.mem_singleton _) f f h h) fun B => ?_
    cases f B <;> rfl
  refine vollstaendig_aus hn fun f g h k => ?_
  refine baubar_gleich (.zwei jNand (Set.mem_singleton _) _ _ (hn f h) (hn g k)) fun B => ?_
  cases f B <;> cases g B <;> rfl
theorem voll_nor : Vollstaendig ∅ ∅ {jNor} := by
  have hn : ∀ f, Baubar ∅ ∅ {jNor} f → Baubar ∅ ∅ {jNor} (fun B => !f B) := by
    intro f h
    refine baubar_gleich (.zwei jNor (Set.mem_singleton _) f f h h) fun B => ?_
    cases f B <;> rfl
  refine vollstaendig_aus hn fun f g h k => ?_
  refine baubar_gleich (hn _ (.zwei jNor (Set.mem_singleton _) f g h k)) fun B => ?_
  cases f B <;> cases g B <;> rfl
theorem voll_impl_falsch : Vollstaendig {false} ∅ {jImpl} := by
  have hn : ∀ f, Baubar {false} ∅ {jImpl} f → Baubar {false} ∅ {jImpl} (fun B => !f B) := by
    intro f h
    refine baubar_gleich (.zwei jImpl (Set.mem_singleton _) f _ h (.konst false (Set.mem_singleton _))) fun B => ?_
    cases f B <;> rfl
  refine vollstaendig_aus hn fun f g h k => ?_
  refine baubar_gleich (.zwei jImpl (Set.mem_singleton _) _ g (hn f h) k) fun B => ?_
  cases f B <;> cases g B <;> rfl

/-- Erhalten alle Junktoren den Wert w, so ist `¬A` nicht ausdrückbar. -/
theorem nicht_voll_wahr (hK : ∀ c ∈ K, c = true) (hU : ∀ u ∈ U, u true = true) (hZ : ∀ z ∈ Z, z true true = true) :
    ¬ Vollstaendig K U Z := by
  intro h
  have key : ∀ f, Baubar K U Z f → f (fun _ => true) = true := by
    intro f hf
    induction hf with
    | var i => rfl
    | konst c hc => exact hK c hc
    | ein u hu f _ ih => simp only [ih]; exact hU u hu
    | zwei z hz f g _ _ ih ik => simp only [ih, ik]; exact hZ z hz
  exact absurd (key _ (h (.neg (.var 0)))) (by decide)

/-- `{¬, ↔}` ist nicht vollständig: Über zwei Variablen ist die Anzahl der w-Zeilen immer gerade. -/
theorem nicht_voll_nicht_aequiv : ¬ Vollstaendig ∅ {jNicht} {jAequiv} := by
  intro h
  let b : Bool → Bool → Belegung ℕ := fun x y i => if i = 0 then x else if i = 1 then y else false
  have key : ∀ f, Baubar ∅ {jNicht} {jAequiv} f →
      ((f (b true true)).xor (f (b true false))).xor ((f (b false true)).xor (f (b false false))) = false := by
    intro f hf
    induction hf with
    | var i =>
      by_cases h0 : i = 0
      · subst h0; rfl
      · by_cases h1 : i = 1
        · subst h1; rfl
        · simp [b, h0, h1]
    | konst c hc => exact hc.elim
    | ein u hu f _ ih =>
      rw [Set.mem_singleton_iff] at hu; subst hu
      beta_reduce
      revert ih
      generalize f (b true true) = p; generalize f (b true false) = q
      generalize f (b false true) = r; generalize f (b false false) = s
      revert p q r s; decide
    | zwei z hz f g _ _ ih ik =>
      rw [Set.mem_singleton_iff] at hz; subst hz
      beta_reduce
      revert ih ik
      generalize f (b true true) = p; generalize f (b true false) = q
      generalize f (b false true) = r; generalize f (b false false) = s
      generalize g (b true true) = p'; generalize g (b true false) = q'
      generalize g (b false true) = r'; generalize g (b false false) = s'
      revert p q r s p' q' r' s'; decide
  exact absurd (key _ (h (.und (.var 0) (.var 1)))) (by decide)
end Logik

/-! ## Mengen -/
section Mengen
/-- Siebformel für zwei Mengen, aufgelöst nach der Vereinigung. -/
theorem sieb {α : Type} [DecidableEq α] (A B : Finset α) {a b c : ℕ}
    (ha : A.card = a) (hb : B.card = b) (hc : (A ∩ B).card = c) : (A ∪ B).card = a + b - c := by
  have := Finset.card_union_add_card_inter A B
  omega
end Mengen

/-! ## Relationen -/
section Relationen
open DiskreteStrukturen.Relationen
variable {α β γ : Type}

theorem reflexiv_coe (R : Finset (α × α)) : reflexiv (R : Set (α × α)) ↔ ∀ x, (x, x) ∈ R := Iff.rfl
theorem symmetrisch_coe (R : Finset (α × α)) :
    symmetrisch (R : Set (α × α)) ↔ ∀ x y, (x, y) ∈ R → (y, x) ∈ R := Iff.rfl
theorem transitiv_coe (R : Finset (α × α)) :
    transitiv (R : Set (α × α)) ↔ ∀ x y z, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R := Iff.rfl

/-- Komposition endlicher Relationen zum Ausrechnen. -/
def kompF [DecidableEq α] [DecidableEq β] [DecidableEq γ] (R : Finset (α × β)) (S : Finset (β × γ)) : Finset (α × γ) :=
  ((R ×ˢ S).filter (fun p => p.1.2 = p.2.1)).image (fun p => (p.1.1, p.2.2))
/-- Umkehrrelation einer endlichen Relation zum Ausrechnen. -/
def umkehrF [DecidableEq α] [DecidableEq β] (R : Finset (α × β)) : Finset (β × α) := R.image (fun p => (p.2, p.1))

theorem komp_coe [DecidableEq α] [DecidableEq β] [DecidableEq γ] (R : Finset (α × β)) (S : Finset (β × γ)) :
    komp (R : Set (α × β)) (S : Set (β × γ)) = (kompF R S : Set (α × γ)) := by
  ext ⟨x, z⟩
  simp only [komp, kompF, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨y, h, k⟩; exact ⟨((x, y), (y, z)), ⟨⟨h, k⟩, rfl⟩, rfl⟩
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨h, k⟩, e⟩, f⟩
    simp only [Prod.mk.injEq] at e f
    obtain ⟨rfl, rfl⟩ := f
    subst e
    exact ⟨b, h, k⟩
theorem umkehr_coe [DecidableEq α] [DecidableEq β] (R : Finset (α × β)) :
    umkehr (R : Set (α × β)) = (umkehrF R : Set (β × α)) := by
  ext ⟨y, x⟩
  simp only [umkehr, umkehrF, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image]
  constructor
  · intro h; exact ⟨(x, y), h, rfl⟩
  · rintro ⟨⟨a, b⟩, h, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact h

theorem komp_gleich [DecidableEq α] [DecidableEq β] [DecidableEq γ] {R : Finset (α × β)} {S : Finset (β × γ)}
    {T : Finset (α × γ)} (h : kompF R S = T) : komp (R : Set (α × β)) (S : Set (β × γ)) = (T : Set (α × γ)) := by
  rw [komp_coe, h]
theorem komp_ungleich [DecidableEq α] [DecidableEq β] [DecidableEq γ] {R : Finset (α × β)} {S : Finset (β × γ)}
    {T : Finset (α × γ)} (h : kompF R S ≠ T) : komp (R : Set (α × β)) (S : Set (β × γ)) ≠ (T : Set (α × γ)) := by
  rw [komp_coe]; exact fun k => h (Finset.coe_injective k)
theorem umkehr_gleich [DecidableEq α] [DecidableEq β] {R : Finset (α × β)} {T : Finset (β × α)} (h : umkehrF R = T) :
    umkehr (R : Set (α × β)) = (T : Set (β × α)) := by rw [umkehr_coe, h]
theorem umkehr_ungleich [DecidableEq α] [DecidableEq β] {R : Finset (α × β)} {T : Finset (β × α)} (h : umkehrF R ≠ T) :
    umkehr (R : Set (α × β)) ≠ (T : Set (β × α)) := by
  rw [umkehr_coe]; exact fun k => h (Finset.coe_injective k)

instance [Fintype α] [DecidableEq α] [DecidableEq β] (f : α → β) : Decidable (injektiv f) :=
  inferInstanceAs (Decidable (∀ x₁ x₂, x₁ ≠ x₂ → f x₁ ≠ f x₂))
instance [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) : Decidable (surjektiv f) :=
  inferInstanceAs (Decidable (∀ y, ∃ x, f x = y))
instance [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (f : α → β) : Decidable (bijektiv f) :=
  inferInstanceAs (Decidable (injektiv f ∧ surjektiv f))

theorem klasse_kongruent (n a : ℤ) : klasse (kongruent n) a = {y | y % n = a % n} := by
  ext y; exact kongruent_iff_mod n y a

theorem klassen_gleich (n a b : ℤ) : klasse (kongruent n) a = klasse (kongruent n) b ↔ a % n = b % n := by
  rw [klasse_kongruent, klasse_kongruent]
  constructor
  · intro h
    have : a ∈ {y : ℤ | y % n = a % n} := rfl
    rw [h] at this; exact this
  · intro h; rw [h]

/-- Klasse als Liste `{…, k−n, k, k+n, k+2n, …}`. -/
theorem klasse_liste {n x k : ℤ} (h : x % n = k % n) : klasse (kongruent n) x = {y | ∃ i : ℤ, y = k + n * i} := by
  rw [klasse_kongruent]; ext y
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hy
    have h1 := Int.mul_ediv_add_emod y n
    have h2 := Int.mul_ediv_add_emod k n
    exact ⟨y / n - k / n, by linear_combination h2 - h1 + hy + h⟩
  · rintro ⟨i, rfl⟩; rw [Int.add_mul_emod_self_left]; exact h.symm
theorem klasse_liste_nicht {n x k : ℤ} (h : x % n ≠ k % n) : klasse (kongruent n) x ≠ {y | ∃ i : ℤ, y = k + n * i} := by
  intro e
  have hk : k ∈ {y : ℤ | ∃ i : ℤ, y = k + n * i} := ⟨0, by ring⟩
  rw [← e, klasse_kongruent] at hk
  exact h hk.symm
/-- Die positiven Vielfachen `{v, 2v, 3v, …}` sind nie eine Klasse: dort gibt es auch negative Zahlen. -/
theorem klasse_vielfache_nicht {n x v : ℤ} (hn : 0 < n) (hv : 0 ≤ v) :
    klasse (kongruent n) x ≠ {y | ∃ i : ℤ, 1 ≤ i ∧ y = v * i} := by
  intro e
  have hm : x - n * (|x| + 1) ∈ klasse (kongruent n) x := by
    rw [klasse_kongruent]
    show (x - n * (|x| + 1)) % n = x % n
    rw [Int.sub_mul_emod_self_left]
  rw [e] at hm
  obtain ⟨i, hi, h⟩ := hm
  have h1 : 0 ≤ v * i := mul_nonneg hv (by omega)
  have h2 := le_abs_self x
  have h3 := abs_nonneg x
  nlinarith

theorem abz_vielfache : abzaehlbar {x : ℕ | 1 ≤ x ∧ 3 ∣ x} := by
  refine Or.inr ⟨fun x => x.1 / 3 - 1, ?_, ?_⟩
  · rintro ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ hne h
    apply hne
    simp only at h
    simp only [Subtype.mk.injEq]
    omega
  · intro k
    exact ⟨⟨3 * (k + 1), by constructor <;> omega⟩, by simp only; omega⟩
end Relationen

/-! ## Beweise -/
section Beweise
/-- Reste von Potenzen: `n mod m` einsetzen genügt. -/
def resteF (e m : ℕ) : Finset ℤ := (Finset.range m).image (fun x : ℕ => ((x : ℤ) ^ e) % m)
theorem reste_eq (e m : ℕ) (hm : 0 < m) : {y : ℤ | ∃ n : ℤ, n ^ e % m = y} = (resteF e m : Set ℤ) := by
  ext y
  simp only [Set.mem_setOf_eq, resteF, Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio]
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  constructor
  · rintro ⟨n, rfl⟩
    have h0 := Int.emod_nonneg n (show (m : ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos n hm'
    refine ⟨(n % m).toNat, by generalize n % (m : ℤ) = t at h0 h1; omega, ?_⟩
    rw [Int.toNat_of_nonneg h0]
    exact Int.ModEq.pow e (Int.mod_modEq n m)
  · rintro ⟨x, _, h⟩; exact ⟨x, h⟩
theorem reste_gleich {e m : ℕ} {S : Finset ℤ} (hm : 0 < m) (h : resteF e m = S) :
    {y : ℤ | ∃ n : ℤ, n ^ e % m = y} = (S : Set ℤ) := by rw [reste_eq e m hm, h]
theorem reste_ungleich {e m : ℕ} {S : Finset ℤ} (hm : 0 < m) (h : resteF e m ≠ S) :
    {y : ℤ | ∃ n : ℤ, n ^ e % m = y} ≠ (S : Set ℤ) := by
  rw [reste_eq e m hm]; exact fun k => h (Finset.coe_injective k)

/-- „Mit N Zügen aus f Sorten hat man sicher k gleiche.“ -/
def Sicher (f k N : ℕ) : Prop := ∀ z : Fin N → Fin f, ∃ c, k ≤ (Finset.univ.filter (fun x => z x = c)).card
theorem sicher_genug {f k N : ℕ} (hk : 1 ≤ k) (h : (k - 1) * f < N) : Sicher f k N := by
  intro z
  obtain ⟨c, hc⟩ := DiskreteStrukturen.Beweise.schubfachprinzip_verallgemeinert z (k - 1) (by simpa using h)
  exact ⟨c, by omega⟩
theorem sicher_nicht {f k N : ℕ} (z : Fin N → Fin f)
    (h : ∀ c, (Finset.univ.filter (fun x => z x = c)).card < k) : ¬ Sicher f k N := by
  intro hs; obtain ⟨c, hc⟩ := hs z; exact absurd hc (by have := h c; omega)

/-- „Wählt man N Zahlen aus {1, …, 2n}, sind sicher zwei aufeinanderfolgende dabei.“ -/
def SicherNachbarn (n N : ℕ) : Prop :=
  ∀ S ⊆ Finset.Icc 1 (2 * n), S.card = N → ∃ x ∈ S, x + 1 ∈ S
theorem nachbarn_genug (n N : ℕ) (h : n < N) : SicherNachbarn n N := by
  intro S hS hc
  obtain ⟨x, hx, y, hy, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := S) (t := Finset.range n) (f := fun x => (x - 1) / 2) (by simpa [hc] using h) (by
      intro x hx
      have := Finset.mem_Icc.mp (hS hx)
      simp only [Finset.coe_range, Set.mem_Iio]; omega)
  have h1 := Finset.mem_Icc.mp (hS hx)
  have h2 := Finset.mem_Icc.mp (hS hy)
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact ⟨x, hx, by have : x + 1 = y := by omega
                     rw [this]; exact hy⟩
  · exact ⟨y, hy, by have : y + 1 = x := by omega
                     rw [this]; exact hx⟩

/-- Zeile `i` des Euklidischen Algorithmus: `(a, b)`, dann immer `(b, a mod b)`. -/
def euklidZeile (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a, b)
  | i + 1 => ((euklidZeile a b i).2, (euklidZeile a b i).1 % (euklidZeile a b i).2)

/-- Rekursion aₙ₊₁ = p·aₙ + q. -/
def rekursion (a p q : ℤ) : ℕ → ℤ
  | 0 => a
  | n + 1 => p * rekursion a p q n + q
/-- Rekursion fₙ₊₂ = fₙ₊₁ + fₙ mit freien Startwerten. -/
def fibAb (a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | n + 2 => fibAb a b (n + 1) + fibAb a b n
end Beweise

/-! ## Algebra -/
section Algebra
open DiskreteStrukturen.Algebra
variable {α : Type}

/-- Die vier Gruppenaxiome einzeln. Inverse Elemente: bezüglich eines neutralen Elements. -/
def Abgeschlossen (G : Set α) (op : α → α → α) : Prop := ∀ x ∈ G, ∀ y ∈ G, op x y ∈ G
def Assoziativ (G : Set α) (op : α → α → α) : Prop := ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, op (op x y) z = op x (op y z)
def HatNeutrales (G : Set α) (op : α → α → α) : Prop := ∃ e ∈ G, IstNeutral G op e
def HatInverse (G : Set α) (op : α → α → α) : Prop := ∃ e ∈ G, IstNeutral G op e ∧ ∀ x ∈ G, ∃ y ∈ G, op x y = e ∧ op y x = e

theorem gruppe_iff (G : Set α) (op : α → α → α) :
    IstGruppe G op ↔ Abgeschlossen G op ∧ Assoziativ G op ∧ HatInverse G op :=
  ⟨fun h => ⟨h.G0, h.G1, h.G2_G3⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-- Endliche Gruppen: alle Axiome ausrechnen. -/
def gruppeF [DecidableEq α] (G : Finset α) (op : α → α → α) : Bool :=
  decide (∀ x ∈ G, ∀ y ∈ G, op x y ∈ G) && decide (∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, op (op x y) z = op x (op y z)) &&
  decide (∃ e ∈ G, (∀ x ∈ G, op e x = x ∧ op x e = x) ∧ ∀ x ∈ G, ∃ y ∈ G, op x y = e ∧ op y x = e)
theorem gruppe_endlich [DecidableEq α] (G : Finset α) (op : α → α → α) :
    IstGruppe (G : Set α) op ↔ gruppeF G op = true := by
  simp only [gruppeF, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨h.G0, h.G1⟩, h.G2_G3⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
theorem gruppe_ja [DecidableEq α] {G : Finset α} {op : α → α → α} (h : gruppeF G op = true) :
    IstGruppe (G : Set α) op := (gruppe_endlich G op).2 h
theorem gruppe_nein [DecidableEq α] {G : Finset α} {op : α → α → α} (h : gruppeF G op = false) :
    ¬ IstGruppe (G : Set α) op := fun k => by rw [(gruppe_endlich G op).1 k] at h; exact absurd h (by decide)

theorem zn_ohne_null_prim {n : ℕ} (h : n.Prime) : IstGruppe (Zn n \ {0}) (mulMod n) :=
  ((zp_koerper_iff n h.two_le).2 h).mul_gruppe.toIstGruppe
theorem zn_ohne_null_nicht {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) (han : a < n) (hbn : b < n) (h : a * b % n = 0) :
    ¬ IstGruppe (Zn n \ {0}) (mulMod n) := by
  intro k
  have := k.G0 a ⟨han, by simpa using Nat.pos_iff_ne_zero.mp ha⟩ b ⟨hbn, by simpa using Nat.pos_iff_ne_zero.mp hb⟩
  exact this.2 h
theorem zn_mal_nicht {n : ℕ} (hn : 2 ≤ n) : ¬ IstGruppe (Zn n) (mulMod n) := by
  intro k
  obtain ⟨e, he, hneu, hinv⟩ := k.G2_G3
  have h1 := (hneu 1 (show 1 < n by omega)).1
  obtain ⟨y, _, hy, _⟩ := hinv 0 (show 0 < n by omega)
  simp only [mulMod, Nat.zero_mul, Nat.zero_mod] at hy
  rw [← hy] at h1
  simp [mulMod] at h1

theorem rat_mul_gruppe : IstGruppe ({0}ᶜ : Set ℚ) (· * ·) where
  G0 := fun _ hx _ hy => mul_ne_zero hx hy
  G1 := fun x _ y _ z _ => mul_assoc x y z
  G2_G3 := ⟨1, one_ne_zero, fun x _ => ⟨one_mul x, mul_one x⟩,
    fun x hx => ⟨x⁻¹, inv_ne_zero hx, mul_inv_cancel₀ hx, inv_mul_cancel₀ hx⟩⟩
/-- `a ∗ b = a + b + c` auf ℤ ist eine Gruppe. -/
theorem stern_gruppe (c : ℤ) : IstGruppe (Set.univ : Set ℤ) (fun a b => a + b + c) where
  G0 := fun _ _ _ _ => trivial
  G1 := fun x _ y _ z _ => by ring
  G2_G3 := ⟨-c, trivial, fun x _ => ⟨by ring, by ring⟩, fun x _ => ⟨-x - 2 * c, trivial, by ring, by ring⟩⟩

/-- Ordnung: kleinstes `k ≥ 1`, bei dem die k-fache Verknüpfung `0` bzw. `1` ergibt. -/
def OrdnungAdd (n a k : ℕ) : Prop := 1 ≤ k ∧ (k * a) % n = 0 ∧ ∀ j < k, 1 ≤ j → (j * a) % n ≠ 0
def OrdnungMul (n a k : ℕ) : Prop := 1 ≤ k ∧ a ^ k % n = 1 ∧ ∀ j < k, 1 ≤ j → a ^ j % n ≠ 1
instance (n a k : ℕ) : Decidable (OrdnungAdd n a k) := by unfold OrdnungAdd; infer_instance
instance (n a k : ℕ) : Decidable (OrdnungMul n a k) := by unfold OrdnungMul; infer_instance
end Algebra

/-! ## Graphen -/
section Graphen
open DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph

/-- Graph mit Knoten `1, …, n` und den Kanten `{u, v}` für die Paare `(u, v)` aus `L`. -/
def gr (n : ℕ) (L : List (ℕ × ℕ)) (h : ∀ p ∈ L, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) : Graph ℕ where
  V := Finset.Icc 1 n
  E := (L.map (fun p => ({p.1, p.2} : Finset ℕ))).toFinset
  kante_teilmenge := by
    intro e he
    simp only [List.mem_toFinset, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    have := h p hp
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  kante_zwei := by
    intro e he
    simp only [List.mem_toFinset, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    have := h p hp
    exact Finset.card_pair (by omega)

variable {n : ℕ} {L : List (ℕ × ℕ)} {h : ∀ p ∈ L, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n}

theorem gr_kante {u v : ℕ} (hk : {u, v} ∈ (gr n L h).E) : (u, v) ∈ L ∨ (v, u) ∈ L := by
  simp only [gr, List.mem_toFinset, List.mem_map] at hk
  obtain ⟨⟨a, b⟩, hp, he⟩ := hk
  have hab := h _ hp
  have ha : a ∈ ({u, v} : Finset ℕ) := by rw [← he]; simp
  have hb : b ∈ ({u, v} : Finset ℕ) := by rw [← he]; simp
  have hu : u ∈ ({a, b} : Finset ℕ) := by
    have : u ∈ ({u, v} : Finset ℕ) := by simp
    rw [← he] at this; exact this
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hu
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp at hab
  · exact Or.inl hp
  · exact Or.inr hp
  · simp at hab
theorem gr_kante' {p : ℕ × ℕ} (hp : p ∈ L) : {p.1, p.2} ∈ (gr n L h).E := by
  simp only [gr, List.mem_toFinset, List.mem_map]; exact ⟨p, hp, rfl⟩

theorem bipartit_ja (c : ℕ → Bool) (hc : ∀ p ∈ L, c p.1 ≠ c p.2) : (gr n L h).Bipartit :=
  ⟨c, fun u v hk => by
    rcases gr_kante hk with k | k
    · exact hc _ k
    · exact (hc _ k).symm⟩
/-- Ein geschlossener Weg mit ungerader Kantenzahl widerlegt „bipartit“. -/
theorem bipartit_nein (G : Graph ℕ) (l : List ℕ) (u : ℕ) (hw : G.IstWeg l u u) (hu : (kanten l).length % 2 = 1) :
    ¬ G.Bipartit := fun hb => by
  have := bipartit_kreis_gerade G hb l u hw
  rw [Nat.even_iff] at this; omega

/-- Zusammenhang in Mathlibs Sinn, aus einer Elternfunktion mit fallender Tiefe. -/
theorem zusammen_ja (G : Graph ℕ) (w : ℕ) (hw : w ∈ G.V) (p t : ℕ → ℕ)
    (hp : ∀ v ∈ G.V, v ≠ w → p v ∈ G.V ∧ {v, p v} ∈ G.E ∧ t (p v) < t v) : G.alsSimpleGraph.Connected := by
  have key : ∀ k, ∀ v (hv : v ∈ G.V), t v = k → G.alsSimpleGraph.Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv htv
      by_cases hvw : v = w
      · subst hvw; exact SimpleGraph.Reachable.refl _
      · obtain ⟨h1, h2, h3⟩ := hp v hv hvw
        have hadj : G.alsSimpleGraph.Adj ⟨v, hv⟩ ⟨p v, h1⟩ := h2
        exact hadj.reachable.trans (ih _ (htv ▸ h3) (p v) h1 rfl)
  haveI : Nonempty G.V := ⟨⟨w, hw⟩⟩
  exact ⟨fun a b => (key _ a.1 a.2 rfl).trans (key _ b.1 b.2 rfl).symm⟩
/-- Nicht zusammenhängend: eine Knotenmenge `S`, aus der keine Kante herausführt. -/
theorem zusammen_nein (G : Graph ℕ) (S : Finset ℕ) (a b : ℕ) (ha : a ∈ G.V) (hb : b ∈ G.V) (haS : a ∈ S) (hbS : b ∉ S)
    (hS : ∀ u ∈ G.V, ∀ v ∈ G.V, {u, v} ∈ G.E → u ∈ S → v ∈ S) : ¬ G.alsSimpleGraph.Connected := by
  intro hc
  obtain ⟨w⟩ := hc.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  have : ∀ {x y : G.V}, G.alsSimpleGraph.Walk x y → x.1 ∈ S → y.1 ∈ S := by
    intro x y w
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun hx => ih (hS _ (Subtype.property _) _ (Subtype.property _) hadj hx)
  exact hbS (this w haS)

/-- Der Weg `1 – 2 – … – n`: Es gibt also Bäume mit jeder Knotenzahl `n ≥ 1`. -/
def wegGraph (n : ℕ) : Graph ℕ := gr n ((List.range (n - 1)).map (fun i => (i + 1, i + 2))) (by
  intro p hp
  simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  exact ⟨by omega, by omega, by omega⟩)
theorem baum_ja (G : Graph ℕ) (hz : G.alsSimpleGraph.Connected) (hk : G.E.card + 1 = G.V.card) : G.Baum := by
  refine (SimpleGraph.isTree_iff_connected_and_card).2 ⟨hz, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, kanten_alsSimpleGraph,
    Fintype.card_coe]
  exact hk
theorem baum_nein_anzahl (G : Graph ℕ) (hk : G.E.card + 1 ≠ G.V.card) : ¬ G.Baum := fun hb => hk (baum_kanten G hb)
theorem baum_nein_zusammen (G : Graph ℕ) (hz : ¬ G.alsSimpleGraph.Connected) : ¬ G.Baum := fun hb => hz hb.1

/-- Keine Eulertour, wenn ein Grad ungerade ist. -/
theorem eulertour_nein (G : Graph ℕ) (v : ℕ) (hv : G.grad v % 2 = 1) : ¬ G.Eulersch := fun h => by
  have := satz_euler G h v
  rw [Nat.even_iff] at this; omega
/-- Offener Eulerweg. -/
def HatOffenenEulerweg (G : Graph ℕ) : Prop := ∃ l u w, u ≠ w ∧ G.IstEulerweg l u w
theorem offen_nein_gerade (G : Graph ℕ) (hg : ∀ v ∈ G.V, G.grad v % 2 = 0) : ¬ HatOffenenEulerweg G := by
  rintro ⟨l, u, w, huw, hw⟩
  have h1 := (offener_eulerweg G l u w huw hw).1
  have hu : u ∈ G.V := by
    have := hw.1.anfang
    exact hw.1.knoten u (List.mem_of_mem_head? (by simp [this]))
  rw [Nat.odd_iff] at h1
  have := hg u hu; omega
theorem offen_nein_drei (G : Graph ℕ) (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.grad a % 2 = 1) (hb : G.grad b % 2 = 1) (hc : G.grad c % 2 = 1) : ¬ HatOffenenEulerweg G := by
  rintro ⟨l, u, w, huw, hw⟩
  have h := (offener_eulerweg G l u w huw hw).2.2
  have k : ∀ x, G.grad x % 2 = 1 → x = u ∨ x = w := by
    intro x hx
    by_contra hn
    push Not at hn
    have := h x hn.1 hn.2
    rw [Nat.even_iff] at this; omega
  rcases k a ha with r | r <;> rcases k b hb with s | s <;> rcases k c hc with t | t <;> omega

/-- Kantenzahl aus der Liste der Grade (Handschlaglemma). -/
theorem kanten_aus_graden (G : Graph ℕ) (l : List ℕ) (hl : G.V.val.map G.grad = (l : Multiset ℕ)) :
    2 * G.E.card = l.sum := by
  rw [← handschlag, Finset.sum, hl, Multiset.sum_coe]
end Graphen
end Pruef
