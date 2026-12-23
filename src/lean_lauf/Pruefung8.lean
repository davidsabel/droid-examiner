import PruefVorspann
set_option maxRecDepth 100000
set_option linter.all false
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel DiskreteStrukturen.Relationen DiskreteStrukturen.Beweise
open DiskreteStrukturen.Algebra DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph Pruef
theorem p0 : wert ![false, true] ((.aequiv (.var 1) (.impl (.neg (.var 0)) (.var 1))) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p1 : ∀ B : Fin 2 → Bool, wert B ((.und (.var 0) (.neg (.var 1))) : Formel (Fin 2)) = true ↔ B ∈ ({![true, false]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p2 : (![false, false] : Fin 2 → Bool) ∈ ({![false, false], ![true, false], ![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p3 : (![false, false] : Fin 2 → Bool) ∈ ({![false, false], ![false, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p4 : modelle ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) = 3 :=
  by decide +kernel
theorem p5 : (∃ x ∈ ({7, 8, 9} : Finset ℕ), (2 ∣ x)) :=
  by decide +kernel
theorem p6 : Fintype.card (Belegung (Fin 2)) = 4 :=
  (Fintype.card_fun).trans (by decide +kernel)
theorem p7 : modelle ((.und (.oder (.neg (.var 0)) (.var 1)) (.var 2)) : Formel (Fin 3)) = 3 :=
  by decide +kernel
theorem p8 : ¬ (Aequivalent ((.neg (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.aequiv (.neg (.var 0)) (.und (.neg (.var 0)) (.neg (.var 0)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p9 : ¬ (Aequivalent ((.neg (.impl (.var 0) (.var 1))) : Formel (Fin 2)) ((.impl (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p10 : ¬ (Aequivalent ((.neg (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.neg (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p11 : ¬ (Aequivalent ((.neg (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.und (.var 1) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p12 : ¬ (Vollstaendig ∅ ∅ {jOder}) :=
  nicht_voll_wahr (by simp) (by simp) (by simp [jNicht, jUnd, jOder, jImpl, jAequiv, jNand, jNor, semNeg, semUnd, semOder, semImpl, semAequiv])
theorem p13 : Fintype.card ((Fin 1 → Bool) → Bool) = 4 :=
  (Fintype.card_fun).trans ((congrArg (_ ^ ·) Fintype.card_fun).trans (by decide +kernel))
theorem p14 : ¬ (Aequivalent ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) ((.neg (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p15 : ¬ (Erfuellbar ((.oder (.impl (.var 0) (.oder (.var 1) (.var 1))) (.var 0)) : Formel (Fin 2)) ∧ ¬ Tautologie ((.oder (.impl (.var 0) (.oder (.var 1) (.var 1))) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p16 : ¬ (Tautologie ((.oder (.var 0) (.oder (.und (.var 1) (.neg (.var 0))) (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p17 : ¬ (¬ Erfuellbar ((.aequiv (.aequiv (.neg (.var 0)) (.impl (.neg (.var 1)) (.var 0))) (.oder (.neg (.var 0)) (.oder (.var 1) (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p18 : Erfuellbar ((.oder (.aequiv (.neg (.var 1)) (.und (.var 1) (.var 0))) (.neg (.var 1))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.oder (.aequiv (.neg (.var 1)) (.und (.var 1) (.var 0))) (.neg (.var 1))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p19 : Tautologie ((.impl (.und (.oder (.var 0) (.var 1)) (.neg (.var 0))) (.var 1)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p20 : (∃ x ∈ ({1, 2, 3, 4, 5} : Finset ℕ), (∀ y ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ((x + y) ≥ 6))) :=
  by decide +kernel
theorem p21 : ¬ (((∀ x ≥ 1, (2 ∣ x)) ∨ (∀ x ≥ 1, (¬ 2 ∣ x)))) :=
  fun h => h.elim (fun h => absurd (h 1 (by decide)) (by decide)) (fun h => absurd (h 2 (by decide)) (by decide))
theorem p22 : ¬ ∀ P : Fin 2 → Fin 2 → Bool, ((¬ (∃ x, ∀ y, (P x y = true))) ↔ (∃ x, ∃ y, ¬ (P x y = true))) :=
  by decide +kernel
theorem p23 : ((Finset.Icc 1 36).filter (fun x => ((3 ∣ x) ∧ (2 ∣ x)))).card = 6 :=
  by decide +kernel
theorem p24 : (∅ : Finset ℕ) ⊆ ({1, 4, 5, 9} : Finset ℕ) :=
  by decide +kernel
theorem p25 : ¬ ((.inr (∅ : Finset ℕ) : ℕ ⊕ Finset ℕ) ∈ ({.inl 2, .inl 8} : Finset (ℕ ⊕ Finset ℕ))) :=
  by decide +kernel
theorem p26 : ¬ (({1, 2, 3, 4, 7} : Finset ℕ) ∪ ({7, 8} : Finset ℕ) = ({8} : Finset ℕ)) :=
  by decide +kernel
theorem p27 : ¬ (({2, 3, 4, 5, 6} : Finset ℕ) ∩ ({6, 7, 9} : Finset ℕ) = ({7, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p28 : ({3, 9} : Finset ℕ) ∩ ({2, 3, 4, 8, 9} : Finset ℕ) = ({3, 9} : Finset ℕ) :=
  by decide +kernel
theorem p29 : ¬ (({5, 6, 9} : Finset ℕ) ∩ ({8, 9} : Finset ℕ) = ({8} : Finset ℕ)) :=
  by decide +kernel
theorem p30 : ({4, 7, 8} : Finset ℕ) ∪ ({2, 3, 4, 9} : Finset ℕ) = ({2, 3, 4, 7, 8, 9} : Finset ℕ) :=
  by decide +kernel
theorem p31 : ¬ (({1, 2, 5, 6, 7} : Finset ℕ) ∩ ({3, 5} : Finset ℕ) = ({1, 2, 3, 5, 6, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p32 : ({1, 2, 4, 6, 8} : Finset ℕ) ∪ ({2, 3, 5, 6, 7} : Finset ℕ) = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) :=
  by decide +kernel
theorem p33 : 6 ∈ ({6, 7} : Finset ℕ) :=
  by decide +kernel
theorem p34 : 1 ∈ ({1, 3, 4, 5, 6, 8, 9} : Finset ℕ) :=
  by decide +kernel
theorem p35 : ((({1, 4, 5, 6, 7, 8} : Finset ℕ) ∩ ({6, 8, 9} : Finset ℕ)) ∪ ({2, 3, 4, 7, 9} : Finset ℕ)).card = 7 :=
  by decide +kernel
theorem p36 : ∀ {α : Type} (A B C U : Set α), A ⊆ B → A ∩ B = A :=
  by
  intro α A B C U
  first
  | exact fun h => Set.inter_eq_left.mpr h
  | (ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff]; tauto)
theorem p37 : ∀ (α : Type) (A B : Set α) (x : α), (x ∈ A ∪ B ↔ (x ∈ A ∨ x ∈ B)) :=
  fun α A B x => by first | exact Iff.rfl | exact Set.ext_iff
theorem p38 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (x ∈ A \ B ↔ (x ∈ A ∧ x ∈ B)) :=
  by decide +kernel
theorem p39 : (({1, 7} : Finset ℕ) ×ˢ ({2, 4, 9} : Finset ℕ)).card = 6 :=
  by decide +kernel
theorem p40 : ¬ ((3, 201) ∈ ({3, 5} : Finset ℕ) ×ˢ ({197, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p41 : ¬ ((3, 200) ∈ ({2, 3} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p42 : (3, 198) ∈ ({2, 3} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ) :=
  by decide +kernel
theorem p43 : ¬ ((5, 198) ∈ ({2, 5} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p44 : (4, 200) ∈ ({1, 4} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ) :=
  by decide +kernel
theorem p45 : ¬ ((199, 5) ∈ ({4, 5} : Finset ℕ) ×ˢ ({197, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p46 : ∀ A B : Finset ℕ, A.card = 3 → B.card = 1 → Disjoint A B → (A ∪ B).powerset.card = 16 :=
  by
  intro A B ha hb hd
  have h := Finset.card_union_of_disjoint hd
  rw [Finset.card_powerset, h, ha, hb]; norm_num
theorem p47 : ∀ A B : Finset ℕ, A.card = 3 → B.card = 1 → (A ∩ B).card = 1 → (A ∪ B).powerset.card = 8 :=
  by intro A B ha hb hc; have h := sieb A B ha hb hc; rw [Finset.card_powerset, h]; norm_num
theorem p48 : ¬ ((((Finset.range 8).filter (fun m => m.testBit 2)) \ (((Finset.range 8).filter (fun m => m.testBit 0)) \ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({2, 3, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p49 : ((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 0)) \ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({0, 2, 3, 4, 6, 7} : Finset ℕ) :=
  by decide +kernel
theorem p50 : ¬ (((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 2))) = ({0, 1, 4, 5} : Finset ℕ)) :=
  by decide +kernel
theorem p51 : ¬ ((((Finset.range 4).filter (fun m => m.testBit 1)) \ ((Finset.range 4).filter (fun m => m.testBit 0))) = ({3} : Finset ℕ)) :=
  by decide +kernel
theorem p52 : ¬ (((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 0)) ∩ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({6, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p53 : (((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 0))) ∪ (((Finset.range 8).filter (fun m => m.testBit 2)) \ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({0, 2, 4, 5, 6} : Finset ℕ) :=
  by decide +kernel
theorem p54 : (((Finset.range 4) \ ((Finset.range 4).filter (fun m => m.testBit 1))) \ ((Finset.range 4).filter (fun m => m.testBit 0))) = ({0} : Finset ℕ) :=
  by decide +kernel
theorem p55 : (Finset.powersetCard 2 (Finset.range 8)).card = 28 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p56 : ∃ A B : Finset ℕ, A.card = 13 ∧ B.card = 9 ∧ (A ∩ B).card = 5 :=
  ⟨Finset.range 13, Finset.Ico 8 17, by decide +kernel⟩
theorem p57 : ∃ A B : Finset ℕ, A.card = 7 ∧ B.card = 3 ∧ (A ∩ B).card = 1 :=
  ⟨Finset.range 7, Finset.Ico 6 9, by decide +kernel⟩
theorem p58 : ∃ A B : Finset ℕ, A.card = 13 ∧ B.card = 7 ∧ (A ∩ B).card = 6 :=
  ⟨Finset.range 13, Finset.Ico 7 14, by decide +kernel⟩
theorem p59 : ¬ (∀ s ∈ ([0] : List ℤ), (-1 : ℤ) ^ (({1, 2} : Finset (Fin 4)).card + 1) = s) :=
  by decide +kernel
theorem p60 : ¬ (∀ s ∈ ([1, -1] : List ℤ), (-1 : ℤ) ^ (({0, 1} : Finset (Fin 3)).card + 1) = s) :=
  by decide +kernel
theorem p61 : ∀ A B : Finset ℕ, A.card = 14 → B.card = 12 → (A ∩ B).card = 5 → (A ∪ B).card = 21 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p62 : ∀ A B : Finset ℕ, A.card = 12 → B.card = 6 → (A ∩ B).card = 3 → (A ∪ B).card = 15 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p63 : ((Finset.Icc 1 12).filter (fun x => 2 ∣ x ∨ 3 ∣ x)).card = 8 :=
  by decide +kernel
theorem p64 : ¬ (transitiv (({(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3))) :=
  fun h => absurd ((transitiv_coe _).1 h) (by decide +kernel)
theorem p65 : ¬ (symmetrisch (({(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3))) :=
  fun h => absurd ((symmetrisch_coe _).1 h) (by decide +kernel)
theorem p66 : ((Finset.Icc 1 14).image (fun x => (Finset.Icc 1 14).filter (fun y => y % 5 = x % 5))).card = 5 :=
  by decide +kernel
theorem p67 : ((Finset.Icc 1 5 ×ˢ Finset.Icc 1 5).filter (fun p => (2 ∣ (p.1 + p.2)))).card = 13 :=
  by decide +kernel
theorem p68 : ¬ (surjektiv (![1, 2, 1] : Fin 3 → Fin 4)) :=
  by decide +kernel
theorem p69 : Function.Injective (fun x : ℝ => 2 * x) :=
  fun a b h => by simp only at h; linarith
theorem p70 : ¬ (abzaehlbar (Set.Ico (0 : ℝ) 1)) :=
  ueberabzaehlbare_mengen.2.1
theorem p71 : ¬ (komp (({(1000, 2), (1001, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1004), (3, 1004), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1001, 1003), (1001, 1004), (1002, 1003), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p72 : ¬ (komp (({(1000, 3), (1000, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (2, 1003), (4, 1003), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1004), (1001, 1005), (1002, 1003), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p73 : komp (({(1000, 4), (1001, 3), (1002, 2), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (0, 1004), (3, 1004), (4, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1001, 1004), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p74 : komp (({(1000, 3), (1000, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (2, 1006), (3, 1003), (4, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1006), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p75 : komp (({(1000, 4), (1001, 2), (1002, 1), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1005), (1, 1006), (3, 1004), (3, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1002, 1005), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p76 : (1001, 1003) ∈ komp (({(1001, 3), (1002, 1), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (1, 1006), (2, 1005), (3, 1003), (5, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p77 : ¬ ((1001, 1005) ∈ komp (({(1000, 4), (1001, 2), (1001, 4), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (2, 1004), (2, 1006), (5, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p78 : (komp (({(1000, 1), (1000, 4), (1001, 2), (1002, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (4, 1005), (4, 1006), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 4 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p79 : ∀ a b c d e f : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ e → 1 ≤ f → (a + 2 * b = c + 2 * d) → (c + 2 * d = e + 2 * f) → (a + 2 * b = e + 2 * f) :=
  by
  intro a b c d e f ha hb hc hd he hf
  first
  | rfl
  | exact fun h => h.symm
  | exact fun h k => h.trans k
  | exact fun h k => k.symm
  | omega
  | exact fun h => Ne.symm h
  | (intro h; rwa [abs_sub_comm])
  | simp
theorem p80 : ¬ (((5 : ℤ) * (6 : ℤ) = (7 : ℤ) * (7 : ℤ))) :=
  by decide +kernel
theorem p81 : ((3 : ℤ) + (6 : ℤ) = (2 : ℤ) + (7 : ℤ)) :=
  by decide +kernel
theorem p82 : ¬ (((5 : ℤ) + 2 * (4 : ℤ) = (6 : ℤ) + 2 * (7 : ℤ))) :=
  by decide +kernel
theorem p83 : ((6 : ℤ) * (3 : ℤ) = (3 : ℤ) * (6 : ℤ)) :=
  by decide +kernel
theorem p84 : ¬ (((4 : ℤ) + 2 * (6 : ℤ) = (5 : ℤ) + 2 * (7 : ℤ))) :=
  by decide +kernel
theorem p85 : ¬ (umkehr (({(1, 2), (2, 3), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (2, 3), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p86 : ¬ (umkehr (({(2, 1), (2, 4), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 1), (2, 4), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p87 : ¬ (umkehr (({(1011, 1012), (1011, 1015), (1013, 1014)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1011, 1012), (1011, 1015), (1014, 1013)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p88 : umkehr (({(1, 3), (2, 1), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (1, 4), (2, 4), (3, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p89 : ¬ (umkehr (({(1011, 1012), (1013, 1014), (1017, 1018)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1014, 1013), (1018, 1017)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p90 : ¬ (umkehr (({(1007, 1008), (1013, 1014), (1013, 1019)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1007, 1008), (1013, 1014), (1013, 1019)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p91 : ¬ ((5, 4) ∈ umkehr (({(1, 3), (3, 2), (5, 3), (5, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p92 : ¬ (komp (({(2, 2), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p93 : komp (({(2, 1), (2, 2), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1), (2, 2), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 1), (2, 2), (3, 1), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p94 : ¬ (komp (({(1, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p95 : ¬ (komp (({(3, 2), (3, 3), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(3, 2), (3, 3), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(3, 2), (3, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p96 : ¬ (komp (({(1, 1), (1, 4), (3, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (1, 4), (3, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (1, 4), (3, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p97 : komp (({(1, 4), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 4), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (1, 3), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p98 : ¬ ((1001, 4) ∈ ({(1001, 1), (1002, 1), (1002, 3), (1002, 4)} : Finset (ℕ × ℕ)) ∧ (4, 1005) ∈ ({(0, 1003), (1, 1003), (1, 1005), (2, 1006), (5, 1005)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p99 : (1000, 4) ∈ ({(1000, 4), (1001, 2), (1001, 3)} : Finset (ℕ × ℕ)) ∧ (4, 1003) ∈ ({(0, 1006), (2, 1004), (4, 1003), (5, 1005)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p100 : ¬ ((1000, 4) ∈ ({(1000, 1), (1000, 2), (1001, 2), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (4, 1004) ∈ ({(0, 1003), (2, 1004), (2, 1005), (5, 1005)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p101 : ¬ ((1001, 1) ∈ ({(1000, 1), (1000, 3), (1001, 1), (1001, 3)} : Finset (ℕ × ℕ)) ∧ (1, 1006) ∈ ({(0, 1004), (3, 1003), (3, 1006), (4, 1006), (5, 1004)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p102 : ¬ ((1001, 2) ∈ ({(1001, 2), (1001, 3), (1002, 2)} : Finset (ℕ × ℕ)) ∧ (2, 1006) ∈ ({(1, 1004), (3, 1005), (3, 1006), (4, 1005), (5, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p103 : ¬ ((1000, 4) ∈ ({(1000, 1), (1002, 1), (1002, 2), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (4, 1006) ∈ ({(0, 1005), (1, 1006), (2, 1006), (4, 1004)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p104 : ¬ ((36 : ℤ) % 4 = 2) :=
  by decide +kernel
theorem p105 : ¬ ((17 : ℤ) % 7 = 5) :=
  by decide +kernel
theorem p106 : ¬ ((22 : ℤ) % 7 = 4) :=
  by decide +kernel
theorem p107 : (29 : ℤ) % 4 = 1 :=
  by decide +kernel
theorem p108 : ¬ ((-9 : ℤ) % 8 = 1) :=
  by decide +kernel
theorem p109 : klasse (kongruent 6) (22) = klasse (kongruent 6) (40) :=
  (klassen_gleich _ _ _).2 (by decide +kernel)
theorem p110 : ¬ (klasse (kongruent 5) 9 = {y | ∃ i : ℤ, 1 ≤ i ∧ y = 4 * i}) :=
  klasse_vielfache_nicht (by decide) (by decide)
theorem p111 : ¬ (klasse (kongruent 4) 7 = {y | ∃ i : ℤ, y = 0 + 4 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p112 : ¬ (klasse (kongruent 4) 4 = {y | ∃ i : ℤ, y = 2 + 4 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p113 : ¬ (klasse (kongruent 3) 4 = {y | ∃ i : ℤ, y = 2 + 3 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p114 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(1, 3), (2, 6), (4, 5)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(1, 3), (2, 6), (4, 5)} : Finset (ℕ × ℕ)))))).card = 3) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(1, 3), (2, 6), (4, 5)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(1, 3), (2, 6), (4, 5)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(1, 3), (2, 6), (4, 5)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(1, 3), (2, 6), (4, 5)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(1, 3), (2, 6), (4, 5)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(1, 3), (2, 6), (4, 5)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p115 : ¬ (bijektiv (![3, 3, 3, 2] : Fin 4 → Fin 4)) :=
  by decide +kernel
theorem p116 : bijektiv (![1, 2, 0, 3] : Fin 4 → Fin 4) :=
  by decide +kernel
theorem p117 : {z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x - 1} = {x : ℕ | x % 2 = 1} :=
  by
  ext x; constructor
  · rintro ⟨y, h, rfl⟩; show _ % 2 = 1; omega
  · intro h; have h' : x % 2 = 1 := h; exact ⟨(x + 1) / 2, by omega, by omega⟩
theorem p118 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ x < 4 ∧ z = 4 * x} = {x : ℕ | 1 ≤ x ∧ 4 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 16
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 64, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p119 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 8, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p120 : ¬ (Aequivalent ((.und (.oder (.var 0) (.var 1)) (.oder (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.var 1) : Formel (Fin 2))) :=
  by decide +kernel
theorem p121 : (fun k : ℕ => k + 1) 29 = 30 :=
  by decide +kernel
theorem p122 : (fun k : ℕ => k + 5) 13 = 18 :=
  by decide +kernel
theorem p123 : Nat.Prime (4 ^ 2 + 4 + 41) :=
  by norm_num
theorem p124 : Nat.Prime (18 ^ 2 + 18 + 41) :=
  by norm_num
theorem p125 : Nat.Prime (32 ^ 2 + 32 + 41) :=
  by norm_num
theorem p126 : Nat.Prime (46 ^ 2 + 46 + 41) :=
  by norm_num
theorem p127 : Nat.Prime (60 ^ 2 + 60 + 41) :=
  by norm_num
theorem p128 : Nat.Prime (74 ^ 2 + 74 + 41) :=
  by norm_num
theorem p129 : Nat.Prime (88 ^ 2 + 88 + 41) :=
  by norm_num
theorem p130 : Nat.factorial 2 < 3 ^ 2 :=
  by decide
theorem p131 : ¬ (Nat.factorial 16 < 3 ^ 16) :=
  by decide
theorem p132 : ¬ (Nat.factorial 30 < 3 ^ 30) :=
  by decide
theorem p133 : ¬ (Nat.factorial 44 < 3 ^ 44) :=
  by decide
theorem p134 : ¬ (Nat.factorial 58 < 3 ^ 58) :=
  by decide
theorem p135 : ¬ (Nat.factorial 72 < 3 ^ 72) :=
  by decide
theorem p136 : ¬ (Nat.factorial 86 < 3 ^ 86) :=
  by decide
theorem p137 : 1 ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 97, 99} : Finset ℕ) :=
  by decide +kernel
theorem p138 : ¬ ((13 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p139 : ¬ ((27 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p140 : ¬ ((41 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p141 : ¬ ((55 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p142 : ¬ ((69 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p143 : ¬ ((83 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p144 : ¬ ((97 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p145 : ¬ Nat.Prime (2 ^ 10 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p146 : ¬ Nat.Prime (2 ^ 24 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 97 (by norm_num); norm_num at this
theorem p147 : ¬ Nat.Prime (2 ^ 38 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p148 : ¬ Nat.Prime (2 ^ 52 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p149 : ¬ Nat.Prime (2 ^ 66 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p150 : ¬ Nat.Prime (2 ^ 80 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 65537 (by norm_num); norm_num at this
theorem p151 : ¬ Nat.Prime (2 ^ 94 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p152 : Nat.Prime (7 ^ 2 - 7 + 11) :=
  by norm_num
theorem p153 : Nat.Prime (21 ^ 2 - 21 + 11) :=
  by norm_num
theorem p154 : Nat.Prime (35 ^ 2 - 35 + 11) :=
  by norm_num
theorem p155 : ¬ Nat.Prime (49 ^ 2 - 49 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p156 : Nat.Prime (63 ^ 2 - 63 + 11) :=
  by norm_num
theorem p157 : ¬ Nat.Prime (77 ^ 2 - 77 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p158 : ¬ Nat.Prime (91 ^ 2 - 91 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 59 (by norm_num); norm_num at this
theorem p159 : (euklidZeile 56 44 2) = (12, 8) ∧ 12 / 8 = 1 ∧ 12 % 8 = 4 :=
  by decide +kernel
theorem p160 : (euklidZeile 40 24 2) = (16, 8) ∧ 16 / 8 = 2 ∧ 16 % 8 = 0 :=
  by decide +kernel
theorem p161 : (euklidZeile 128 56 0) = (128, 56) ∧ 128 / 56 = 2 ∧ 128 % 56 = 16 :=
  by decide +kernel
theorem p162 : Nat.gcd 225 144 = 9 :=
  by decide +kernel
theorem p163 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (8 : ℕ) = y} = (({0, 1, 3, 4, 5, 6, 7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p164 : {y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({0, 1, 4} : Finset ℤ) : Set ℤ) :=
  reste_gleich (by decide) (by decide +kernel)
theorem p165 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({0, 1, 2, 4, 7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p166 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({5} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p167 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (4 : ℕ) = y} = (({3} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p168 : ¬ ∀ n : ℤ, 1 ≤ n → (10 : ℤ) ∣ n * (n + 1) * (n + 2) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p169 : SicherNachbarn 5 6 :=
  nachbarn_genug 5 6 (by decide)
theorem p170 : ∀ n ≥ 1, summe (fun i => i) n = n * (n + 1) / 2 :=
  fun n hn => by rw [gauss_summe' n hn, mul_comm]
theorem p171 : ¬ (∀ n ≥ 1, summe (fun i => 2 * i) n = n * (n + 1) * (2 * n + 1) / 6) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p172 : summe (fun i => i) 5 = 15 :=
  by decide +kernel
theorem p173 : rekursion 2 2 (3) 3 = 37 :=
  by decide +kernel
theorem p174 : fibAb 0 3 4 = 9 :=
  by decide +kernel
theorem p175 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 4, ∀ y ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => (2 * a + b) % 4) x y = (fun a b : ℤ => (2 * a + b) % 4) y x) :=
  by decide +kernel
theorem p176 : 1 ∈ Finset.Ico (0 : ℤ) 7 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 7, (∀ x ∈ Finset.Ico (0 : ℤ) 7, (fun a b : ℤ => (a * b) % 7) x y = x ∧ (fun a b : ℤ => (a * b) % 7) y x = x) ↔ y = 1 :=
  by decide +kernel
theorem p177 : 8 ∈ Finset.range 10 ∧ ∀ y ∈ Finset.range 10, (addMod 10 2 y = 0 ∧ addMod 10 y 2 = 0) ↔ y = 8 :=
  by decide +kernel
theorem p178 : OrdnungMul 11 9 5 :=
  by decide +kernel
theorem p179 : OrdnungAdd 17 4 17 :=
  by decide +kernel
theorem p180 : IstGruppe (Zn 12) (addMod 12) :=
  (zn_add_gruppe 12 (by decide)).toIstGruppe
theorem p181 : 4 ∈ Finset.range 13 ∧ ∀ y ∈ Finset.range 13, ((11 * y + 4) % 13 = 9) ↔ y = 4 :=
  by decide +kernel
theorem p182 : 3 ∈ Finset.range 7 ∧ ∀ y ∈ Finset.range 7, ((6 * y + 3) % 7 = 0) ↔ y = 3 :=
  by decide +kernel
theorem p183 : Nat.gcd 144 96 = 48 :=
  by decide +kernel
theorem p184 : 4 ^ 2 % 10 = 6 :=
  by decide +kernel
theorem p185 : IstGruppe ({0}ᶜ : Set ℚ) (· * ·) :=
  rat_mul_gruppe
theorem p186 : ¬ HatInverse ({n | 1 ≤ n} : Set ℕ) max :=
  fun ⟨e, _, hn, hi⟩ => by
  have he := (hn 1 (show 1 ≤ 1 by decide)).1
  obtain ⟨y, hy, h1, h2⟩ := hi 2 (show 1 ≤ 2 by decide)
  try simp only at he h1
  omega
theorem p187 : ¬ HatInverse (Set.univ : Set (Set ℕ)) (· ∪ ·) :=
  fun ⟨e, _, hn, hi⟩ => by
  have he := (hn ∅ trivial).1
  obtain ⟨y, hy, h1, h2⟩ := hi {1} trivial
  try simp only at he h1
  try simp only [Set.union_empty] at he
  rw [he] at h1
  have h3 : (1 : ℕ) ∈ ({1} ∪ y : Set ℕ) := Or.inl rfl
  try simp only at h1
  rw [h1] at h3; exact h3
theorem p188 : ∀ e : ℤ, (∀ a : ℤ, a + e + (1) = a ∧ e + a + (1) = a) ↔ e = -1 :=
  fun e => ⟨fun h => by have := (h 0).1; omega, fun h a => by omega⟩
theorem p189 : ∀ e : ℤ, (∀ a : ℤ, a + e + (2) = a ∧ e + a + (2) = a) ↔ e = -2 :=
  fun e => ⟨fun h => by have := (h 0).1; omega, fun h a => by omega⟩
theorem p190 : ¬ (∀ a b : ℝ, b ≠ 0 → (a + ((0 : ℝ) / 1) = a ∧ b * ((0 : ℝ) / 1) = b ∧ ((0 : ℝ) / 1) + a = a ∧ ((0 : ℝ) / 1) * b = b)) :=
  fun h => by have := h 1 1 one_ne_zero; norm_num at this
theorem p191 : ¬ ((4 : ℝ) + ((1 : ℝ) / 4) = 0 ∧ (7 : ℝ) * ((1 : ℝ) / 7) = 1) :=
  by norm_num
theorem p192 : ¬ ((5 : ℝ) + ((5 : ℝ) / 1) = 0 ∧ (4 : ℝ) * ((1 : ℝ) / 4) = 1) :=
  by norm_num
theorem p193 : ¬ ((5 : ℝ) + ((5 : ℝ) / 6) + 5 * ((5 : ℝ) / 6) = 0) :=
  by norm_num
theorem p194 : ¬ ((fun x y => (![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → Fin 3) x y) 0 2 = 2 ∧ (fun x y => (![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → Fin 3) x y) 2 0 = 2) :=
  by decide +kernel
theorem p195 : ¬ ((∀ x, (fun x y => (![![3, 2, 1, 0], ![2, 0, 3, 1], ![1, 3, 0, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) 2 x = x ∧ (fun x y => (![![3, 2, 1, 0], ![2, 0, 3, 1], ![1, 3, 0, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) x 2 = x)) :=
  by decide +kernel
theorem p196 : IstGruppe ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) (fun x y => (![![2, 3, 1, 0], ![3, 2, 0, 1], ![1, 0, 3, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) :=
  gruppe_ja (by decide +kernel)
theorem p197 : ¬ ((fun x y => (![![3, 2, 0, 1], ![2, 3, 1, 0], ![0, 1, 2, 3], ![1, 0, 3, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 0 2 = 2 ∧ (fun x y => (![![3, 2, 0, 1], ![2, 3, 1, 0], ![0, 1, 2, 3], ![1, 0, 3, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 2 0 = 2) :=
  by decide +kernel
theorem p198 : (gr 5 [(1, 3), (2, 4), (2, 5), (3, 4)] (by decide)).V.filter (fun v => (gr 5 [(1, 3), (2, 4), (2, 5), (3, 4)] (by decide)).grad v % 2 = 1) = ({1, 5} : Finset ℕ) :=
  by decide +kernel
theorem p199 : (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)).V.filter (fun v => (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)).grad v % 2 = 1) = ({2, 4} : Finset ℕ) :=
  by decide +kernel
theorem p200 : (gr 5 [(1, 2), (2, 4), (3, 4), (3, 5)] (by decide)).V.filter (fun v => (gr 5 [(1, 2), (2, 4), (3, 4), (3, 5)] (by decide)).grad v % 2 = 1) = ({1, 5} : Finset ℕ) :=
  by decide +kernel
theorem p201 : (gr 7 [(1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7), (4, 6), (4, 7)] (by decide)).grad 3 = 6 :=
  by decide +kernel
theorem p202 : ¬ ((.inl ({(2, 3), (3, 1), (4, 3), (5, 1), (5, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(2, 3), (3, 5), (4, 3), (5, 1), (5, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p203 : ¬ ((.inl ({(2, 1), (2, 4), (3, 1), (3, 4), (5, 2)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(2, 1), (2, 4), (3, 1), (5, 1), (5, 2)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p204 : ¬ ((.inr ({{1, 3}, {1, 4}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 4}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p205 : ¬ ((.inr ({{1, 3}, {1, 4}, {2, 3}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 3}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p206 : ¬ ((.inr ({{1, 2}, {2, 4}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 4}, {2, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p207 : ¬ ((.inl ({(1, 2), (1, 3), (2, 4), (4, 3), (4, 5), (5, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 2), (1, 5), (2, 4), (4, 3), (4, 5), (5, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p208 : ¬ ((gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)).E = ({{1, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p209 : (gr 5 [(1, 2), (1, 4), (2, 5), (3, 4), (3, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p210 : ¬ ((gr 5 [(1, 2), (1, 3), (2, 4), (3, 5)] (by decide)).E = ({{1, 3}, {2, 4}, {3, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p211 : ¬ ((gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 5}, {2, 3}, {2, 4}, {2, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p212 : ¬ ((gr 4 [(1, 2), (1, 3), (1, 4), (2, 3)] (by decide)).E = ({{1, 2}, {1, 4}, {2, 3}, {2, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p213 : ¬ (({3, 4} : Finset ℕ) ∈ (gr 6 [(1, 2), (1, 3), (1, 5), (1, 6), (2, 4), (4, 5), (4, 6)] (by decide)).E) :=
  by decide +kernel
theorem p214 : ¬ (({1, 5} : Finset ℕ) ∈ (gr 5 [(1, 2), (1, 3), (1, 4), (2, 3), (3, 4), (3, 5)] (by decide)).E) :=
  by decide +kernel
theorem p215 : (gr 6 [(1, 2), (1, 6), (2, 3), (3, 4), (4, 5), (5, 6)] (by decide)).Eulersch :=
  ⟨[1, 6, 5, 4, 3, 2, 1], 1, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem p216 : (gr 4 [(1, 2), (1, 4), (2, 3), (3, 4)] (by decide)).E.card = 4 :=
  by decide +kernel
theorem p217 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([4, 3, 3, 3, 3, 2] : List ℕ) : Multiset ℕ) → G.E.card = 9 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([4, 3, 3, 3, 3, 2] : List ℕ).sum = 18 := by decide
  omega
theorem p218 : (gr 6 [(1, 5), (2, 5), (3, 5), (3, 6), (4, 5)] (by decide)).V.val.map (gr 6 [(1, 5), (2, 5), (3, 5), (3, 6), (4, 5)] (by decide)).grad = (([4, 2, 1, 1, 1, 1] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p219 : ¬ (ZnSternFin 6 = ({4, 5} : Finset ℕ)) :=
  by decide +kernel
theorem p220 : ZnSternFin 9 = ({1, 2, 4, 5, 7, 8} : Finset ℕ) :=
  by decide +kernel
theorem p221 : 9 ∈ ZnSternFin 10 ∧ ∀ y ∈ ZnSternFin 10, (mulMod 10 9 y = 1) ↔ y = 9 :=
  by decide +kernel
theorem p222 : ¬ ((¬ (gr 4 [(1, 2), (2, 3), (2, 4), (3, 4)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 4 [(1, 2), (2, 3), (2, 4), (3, 4)] (by decide)))) :=
  by
  have t : ¬ (gr 4 [(1, 2), (2, 3), (2, 4), (3, 4)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 4 [(1, 2), (2, 3), (2, 4), (3, 4)] (by decide)) := ⟨[2, 4, 3, 2, 1], 2, 1, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p223 : (gr 4 [(1, 2), (1, 4), (2, 3), (3, 4)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 2, 1] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 2, 1] : List ℕ).getD v 0) (by decide +kernel)
theorem p224 : ¬ ((gr 6 [(1, 4), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 6 [(1, 4), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : ¬ HatOffenenEulerweg (gr 6 [(1, 4), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)) := offen_nein_drei _ 1 2 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  tauto
theorem p225 : (gr 7 [(1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (6, 7)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 6, 7, 1, 1, 1, 1] : List ℕ).getD v 0) (fun v => ([0, 0, 2, 2, 1, 1, 1, 1] : List ℕ).getD v 0) (by decide +kernel)
theorem p226 : ¬ ((¬ (gr 6 [(1, 2), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 6 [(1, 2), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] (by decide)))) :=
  by
  have t : ¬ (gr 6 [(1, 2), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 6 [(1, 2), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] (by decide)) := ⟨[4, 6, 5, 2, 6, 3, 4, 2, 1], 4, 1, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p227 : (gr 6 [(1, 2), (1, 3), (1, 5), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 1, 3, 1, 3] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 1, 2, 1, 2] : List ℕ).getD v 0) (by decide +kernel)
theorem p228 : (gr 4 [(1, 2), (1, 4), (2, 3), (3, 4)] (by decide)).Bipartit :=
  bipartit_ja (fun v => decide (v ∈ ({2, 4} : Finset ℕ))) (by decide +kernel)
theorem p229 : ∃ G : Graph ℕ, G.Baum ∧ G.V.card = 7 :=
  ⟨wegGraph 7, baum_ja _ (zusammen_ja _ 1 (by decide +kernel) (fun v => v - 1) (fun v => v) (by decide +kernel)) (by decide +kernel), by decide +kernel⟩
theorem p230 : (gr 6 [(1, 2), (1, 3), (2, 5), (2, 6), (3, 4)] (by decide)).Baum :=
  baum_ja _ (zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 1, 3, 2, 2] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 1, 2, 2, 2] : List ℕ).getD v 0) (by decide +kernel)) (by decide +kernel)
theorem p231 : ∃ A B C : Finset ℕ, (A).card = 12 ∧ (B).card = 12 ∧ (C).card = 12 ∧ (A ∩ B).card = 5 ∧ (A ∩ C).card = 5 ∧ (B ∩ C).card = 5 ∧ (A ∩ B ∩ C).card = 2 ∧ (A ∪ B ∪ C).card = 23 :=
  ⟨({0, 1, 2, 3, 12, 13, 14, 15, 16, 17, 21, 22} : Finset ℕ), ({4, 5, 6, 7, 12, 13, 14, 18, 19, 20, 21, 22} : Finset ℕ), ({8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22} : Finset ℕ), by decide +kernel⟩
theorem p232 : ∃ A B C : Finset ℕ, (A).card = 7 ∧ (B).card = 12 ∧ (C).card = 7 ∧ (A ∩ B).card = 4 ∧ (A ∩ C).card = 4 ∧ (B ∩ C).card = 4 ∧ (A ∩ B ∩ C).card = 2 ∧ (A ∪ B ∪ C).card = 16 :=
  ⟨({0, 8, 9, 10, 11, 14, 15} : Finset ℕ), ({1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15} : Finset ℕ), ({7, 10, 11, 12, 13, 14, 15} : Finset ℕ), by decide +kernel⟩
theorem p233 : ∃ A B C : Finset ℕ, (A).card = 8 ∧ (B).card = 8 ∧ (C).card = 8 ∧ (A ∩ B).card = 4 ∧ (A ∩ C).card = 4 ∧ (B ∩ C).card = 4 ∧ (A ∩ B ∩ C).card = 3 ∧ (A ∪ B ∪ C).card = 15 :=
  ⟨({0, 1, 2, 9, 10, 12, 13, 14} : Finset ℕ), ({3, 4, 5, 9, 11, 12, 13, 14} : Finset ℕ), ({6, 7, 8, 10, 11, 12, 13, 14} : Finset ℕ), by decide +kernel⟩
theorem p234 : ∃ A B C : Finset ℕ, (A).card = 14 ∧ (B).card = 11 ∧ (C).card = 13 ∧ (A ∩ B).card = 6 ∧ (A ∩ C).card = 6 ∧ (B ∩ C).card = 6 ∧ (A ∩ B ∩ C).card = 3 ∧ (A ∪ B ∪ C).card = 23 :=
  ⟨({0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 16, 20, 21, 22} : Finset ℕ), ({5, 6, 11, 12, 13, 17, 18, 19, 20, 21, 22} : Finset ℕ), ({7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22} : Finset ℕ), by decide +kernel⟩
theorem p235 : ∀ A B C : Finset ℕ, (A).card = 9 → (B).card = 11 → (C).card = 15 → (A ∩ B).card = 5 → (A ∩ C).card = 5 → (B ∩ C).card = 6 → (A ∪ B ∪ C).card = 21 → (A ∩ B ∩ C).card = 2 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p236 : ∀ A B : Finset ℕ, (A).card = 5 → (B).card = 2 → (A ∪ B).card = 6 → (A ∩ B).card = 1 :=
  by
  intro A B h0 h1 h2
  have h := Finset.card_union_add_card_inter A B
  push_cast at *
  omega
theorem p237 : ¬ (((2) : ℝ) ∈ Set.Ioo ((2) : ℝ) ((7) : ℝ)) :=
  by norm_num [Set.mem_Ioo]
theorem p238 : ¬ (∀ A B : Finset ℕ, (A ∩ B) ∩ (B) = ∅) :=
  fun h => by
  have h1 := h {1} {1}
  have h2 := h {1} ∅
  have h3 := h ∅ {1}
  revert h1 h2 h3
  decide
theorem p239 : Fintype.card (Fin 5 × Fin 4) = 20 :=
  by simp
theorem p240 : (4, 1) ∈ ({(1, 3), (2, 1), (2, 3), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p241 : ({(2, 4), (3, 4), (4, 3)} : Finset (ℕ × ℕ)) ⊆ ({(2, 3), (2, 4), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(2, 3), (2, 4), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(2, 3), (2, 4), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(2, 3), (2, 4), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(2, 3), (2, 4), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)).powerset, ({(2, 4), (3, 4), (4, 3)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(2, 3), (2, 4), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p242 : ({(2, 3), (2, 4), (4, 1)} : Finset (ℕ × ℕ)) ⊆ ({(2, 1), (2, 3), (2, 4), (4, 1)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(2, 1), (2, 3), (2, 4), (4, 1)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(2, 1), (2, 3), (2, 4), (4, 1)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(2, 1), (2, 3), (2, 4), (4, 1)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(2, 1), (2, 3), (2, 4), (4, 1)} : Finset (ℕ × ℕ)).powerset, ({(2, 3), (2, 4), (4, 1)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(2, 1), (2, 3), (2, 4), (4, 1)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p243 : ¬ (∀ t : ℝ, (fun x : ℝ => x / 6 - (2)) (6 * t + (2)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p244 : ¬ (∀ t : ℝ, (fun x : ℝ => 6 * x - (1)) (6 * t + (1)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p245 : ¬ (∀ t : ℝ, (fun x : ℝ => (x + (2)) / 4) (4 * t + (2)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p246 : ∃ f : Fin 15 → Fin 5, ∀ c, (Finset.univ.filter (fun x => f x = c)).card < 4 :=
  ⟨fun i => ⟨i.1 % 5, Nat.mod_lt _ (by decide +kernel)⟩, by decide +kernel⟩
theorem p247 : ∃ f : Fin 5 → Fin 4, ∀ c, (Finset.univ.filter (fun x => f x = c)).card < 3 :=
  ⟨fun i => ⟨i.1 % 4, Nat.mod_lt _ (by decide +kernel)⟩, by decide +kernel⟩
theorem p248 : ∀ n ∈ Finset.Icc 4 40, n.factorial > n ^ 2 :=
  by decide +kernel
theorem p249 : ∀ n ∈ Finset.Icc 4 40, 2 ^ n > 3 * n :=
  by decide +kernel
theorem p250 : (([[0, 1, 1, 1, 0], [1, 0, 0, 0, 0], [1, 0, 0, 1, 1], [1, 0, 1, 0, 0], [0, 0, 1, 0, 0]] : List (List ℕ)).map List.sum).sum = 2 * 5 :=
  by decide +kernel
theorem p251 : (((Finset.Icc 1 5) ×ˢ (Finset.Icc 1 5)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 5), (2, 3), (2, 5), (3, 4), (3, 5)} : Finset (ℕ × ℕ)))).card = 5 :=
  by decide +kernel
theorem p252 : (((Finset.Icc 1 4) ×ˢ (Finset.Icc 1 4)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 4), (2, 3), (3, 4)} : Finset (ℕ × ℕ)))).card = 3 :=
  by decide +kernel
theorem p253 : ∃ f : Fin 5 → Fin 3, ∀ e ∈ ([(0, 2), (0, 3), (0, 4), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p254 : ∃ f : Fin 4 → Fin 3, ∀ e ∈ ([(0, 2), (0, 3), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p255 : ∃ f : Fin 5 → Fin 5, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 1), (1, 0), (1, 3), (1, 4), (2, 4), (3, 1), (4, 1), (4, 2)] : List (Fin 5 × Fin 5))) = decide ((f u, f v) ∈ ([(0, 1), (0, 2), (0, 4), (1, 0), (2, 0), (2, 3), (3, 2), (4, 0)] : List (Fin 5 × Fin 5))) :=
  ⟨![1, 0, 3, 4, 2], by decide +kernel⟩
theorem p256 : ∃ f : Fin 4 → Fin 4, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 1), (1, 0), (1, 3), (2, 3), (3, 1), (3, 2)] : List (Fin 4 × Fin 4))) = decide ((f u, f v) ∈ ([(0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (3, 1)] : List (Fin 4 × Fin 4))) :=
  ⟨![2, 0, 3, 1], by decide +kernel⟩
theorem p257 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.aequiv (.und (.und (.var 0) (.var 1)) (.neg (.var 1))) (.var 1)) : Formel (Fin 2))) = [true, false, true, false] :=
  by decide +kernel
theorem p258 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.oder (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) = [true, true, false, true] :=
  by decide +kernel
theorem p259 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.oder (.impl (.neg (.var 0)) (.var 1)) (.var 0)) : Formel (Fin 2))) = [false, true, true, true] :=
  by decide +kernel
theorem p260 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.oder (.impl (.var 0) (.var 0)) (.oder (.var 1) (.var 1))) : Formel (Fin 2))) = [true, true, true, true] :=
  by decide +kernel
theorem p261 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c = 1) ∧ (c ≠ 0 → c = 2)) ↔ c = 0) :=
  by decide +kernel
theorem p262 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c = 1) ∧ (c ≠ 2 → c = 1)) ↔ c = 2) :=
  by decide +kernel
theorem p263 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c = 0) ∧ (c ≠ 2 → c ≠ 0)) ↔ c = 0) :=
  by decide +kernel
theorem p264 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c = 2) ∧ (c ≠ 0 → c ≠ 2)) ↔ c = 0) :=
  by decide +kernel
theorem p265 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c ≠ 1) ∧ (c ≠ 0 → c = 1)) ↔ c = 2) :=
  by decide +kernel
theorem p266 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c ≠ 0) ∧ (c ≠ 0 → c ≠ 1)) ↔ c = 0) :=
  by decide +kernel
theorem p267 : ∀ B : Fin 3 → Bool, wert B ((.und (.oder (.var 0) (.var 1)) (.var 2)) : Formel (Fin 3)) = wert B ((.und (.oder (.var 0) (.var 1)) (.var 2)) : Formel (Fin 3)) :=
  by decide +kernel
theorem p268 : wert ![true, false] ((.und (.var 0) (.var 1)) : Formel (Fin 2)) = false :=
  by decide +kernel
theorem p269 : ((Finset.Icc 1 24).filter (fun x => ((5 ∣ x) ∧ (2 ∣ x)))).card = 2 :=
  by decide +kernel
theorem p270 : ((Finset.Icc 1 24).filter (fun x => (¬ (5 ∣ x)))).card = 20 :=
  by decide +kernel
theorem p271 : ∀ {α : Type} (A B C U : Set α), (A ∪ B) \ C = (A \ C) ∪ (B \ C) :=
  by
  intro α A B C U
  first
  | exact fun h => Set.inter_eq_left.mpr h
  | (ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff]; tauto)
theorem p272 : ((Finset.Icc 1 12).filter (fun x => 3 ∣ x ∨ 5 ∣ x)).card = 6 :=
  by decide +kernel
theorem p273 : ((Finset.Icc 1 24).filter (fun x => 3 ∣ x ∨ 5 ∣ x)).card = 11 :=
  by decide +kernel
theorem p274 : ((Finset.Icc 1 11).image (fun x => (Finset.Icc 1 11).filter (fun y => y % 3 = x % 3))).card = 3 :=
  by decide +kernel
theorem p275 : ((Finset.Icc 1 12).image (fun x => (Finset.Icc 1 12).filter (fun y => y % 5 = x % 5))).card = 5 :=
  by decide +kernel
theorem p276 : Function.Injective (fun x : ℝ => 2 * x) ∧ Function.Surjective (fun x : ℝ => 2 * x) :=
  ⟨fun a b h => by simp only at h; linarith, fun y => ⟨y / 2, by simp only; ring⟩⟩
theorem p277 : ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → (a + b = a + b) :=
  by
  intro a b ha hb
  first
  | rfl
  | exact fun h => h.symm
  | exact fun h k => h.trans k
  | exact fun h k => k.symm
  | omega
  | exact fun h => Ne.symm h
  | (intro h; rwa [abs_sub_comm])
  | simp
theorem p278 : ∀ a b c d : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → (a * b ≠ c * d) → (c * d ≠ a * b) :=
  by
  intro a b c d ha hb hc hd
  first
  | rfl
  | exact fun h => h.symm
  | exact fun h k => h.trans k
  | exact fun h k => k.symm
  | omega
  | exact fun h => Ne.symm h
  | (intro h; rwa [abs_sub_comm])
  | simp
theorem p279 : ¬ (klasse (kongruent 5) 5 = {y | ∃ i : ℤ, y = 1 + 5 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p280 : ¬ (klasse (kongruent 6) 10 = {y | ∃ i : ℤ, y = 3 + 6 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p281 : {x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ x = 9 * y} = {x : ℕ | 1 ≤ x ∧ 9 ∣ x} :=
  by
  ext x; constructor
  · rintro ⟨h, y, _, rfl⟩; exact ⟨h, Dvd.intro _ rfl⟩
  · rintro ⟨h, y, rfl⟩; exact ⟨h, y, by omega, rfl⟩
theorem p282 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 3, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p283 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ 1 < x ∧ z = 2 * x + 1} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 8, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p284 : 2 ^ 1 > 1 ^ 2 :=
  by decide
theorem p285 : 2 ^ 15 > 15 ^ 2 :=
  by decide
theorem p286 : 2 ^ 29 > 29 ^ 2 :=
  by decide
theorem p287 : 2 ^ 43 > 43 ^ 2 :=
  by decide
theorem p288 : 2 ^ 57 > 57 ^ 2 :=
  by decide
theorem p289 : 2 ^ 71 > 71 ^ 2 :=
  by decide
theorem p290 : 2 ^ 85 > 85 ^ 2 :=
  by decide
theorem p291 : 2 ^ 99 > 99 ^ 2 :=
  by decide
theorem p292 : ¬ ∀ n : ℤ, 1 ≤ n → (8 : ℤ) ∣ n * (n + 1) * (n + 2) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p293 : ¬ ∀ n : ℤ, 1 ≤ n → (4 : ℤ) ∣ n ^ 3 - n :=
  fun h => absurd (h 2 (by decide)) (by decide)
theorem p294 : ¬ Sicher 5 3 10 :=
  sicher_nicht (fun x => ⟨x.1 % 5, Nat.mod_lt _ (by decide)⟩) (by decide +kernel)
theorem p295 : rekursion 0 1 (3) 2 = 6 :=
  by decide +kernel
theorem p296 : rekursion 0 2 (1) 2 = 3 :=
  by decide +kernel
theorem p297 : rekursion 0 1 (1) 3 = 3 :=
  by decide +kernel
theorem p298 : rekursion 0 1 (-1) 2 = -2 :=
  by decide +kernel
theorem p299 : rekursion 3 2 (3) 3 = 45 :=
  by decide +kernel
theorem p300 : ∀ x ∈ Finset.Ico (0 : ℤ) 5, ∀ y ∈ Finset.Ico (0 : ℤ) 5, ∀ z ∈ Finset.Ico (0 : ℤ) 5, (fun a b : ℤ => (a + b) % 5) ((fun a b : ℤ => (a + b) % 5) x y) z = (fun a b : ℤ => (a + b) % 5) x ((fun a b : ℤ => (a + b) % 5) y z) :=
  by decide +kernel
theorem p301 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 5, ∀ y ∈ Finset.Ico (0 : ℤ) 5, ∀ z ∈ Finset.Ico (0 : ℤ) 5, (fun a b : ℤ => (a - b) % 5) ((fun a b : ℤ => (a - b) % 5) x y) z = (fun a b : ℤ => (a - b) % 5) x ((fun a b : ℤ => (a - b) % 5) y z)) :=
  by decide +kernel
theorem p302 : ∀ x ∈ Finset.Ico (0 : ℤ) 6, ∀ y ∈ Finset.Ico (0 : ℤ) 6, ∀ z ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (a * b) % 6) ((fun a b : ℤ => (a * b) % 6) x y) z = (fun a b : ℤ => (a * b) % 6) x ((fun a b : ℤ => (a * b) % 6) y z) :=
  by decide +kernel
theorem p303 : 1 ∈ Finset.Ico (0 : ℤ) 8 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 8, (∀ x ∈ Finset.Ico (0 : ℤ) 8, (fun a b : ℤ => (a * b) % 8) x y = x ∧ (fun a b : ℤ => (a * b) % 8) y x = x) ↔ y = 1 :=
  by decide +kernel
theorem p304 : 3 ∈ Finset.Ico (0 : ℤ) 7 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 7, (∀ x ∈ Finset.Ico (0 : ℤ) 7, (fun a b : ℤ => (a + b + 4) % 7) x y = x ∧ (fun a b : ℤ => (a + b + 4) % 7) y x = x) ↔ y = 3 :=
  by decide +kernel
theorem p305 : ¬ (IstGruppe (Zn 6) (mulMod 6)) :=
  zn_mal_nicht (by decide)
theorem p306 : IstGruppe (Zn 9) (addMod 9) :=
  (zn_add_gruppe 9 (by decide)).toIstGruppe
theorem p307 : IstKoerper (Zn 7) (addMod 7) (mulMod 7) 0 :=
  (zp_koerper_iff 7 (by decide)).2 (by norm_num)
theorem p308 : 4 ^ 4 % 7 = 4 :=
  by decide +kernel
theorem p309 : HatNeutrales (Set.univ : Set ℤ) (· * ·) :=
  ⟨1, trivial, fun x _ => ⟨one_mul x, mul_one x⟩⟩
theorem p310 : (gr 8 [(1, 2), (1, 8), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)] (by decide)).E.card = 8 :=
  by decide +kernel
theorem p311 : 2 ∈ ZnSternFin 11 ∧ ∀ y ∈ ZnSternFin 11, (mulMod 11 6 y = 1) ↔ y = 2 :=
  by decide +kernel
theorem p312 : 10 ∈ ZnSternFin 13 ∧ ∀ y ∈ ZnSternFin 13, (mulMod 13 4 y = 1) ↔ y = 10 :=
  by decide +kernel
theorem p313 : ¬ (Aequivalent ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) ((.oder (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p314 : ¬ (Aequivalent ((.impl (.var 1) (.var 0)) : Formel (Fin 2)) ((.oder (.var 1) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p315 : Aequivalent ((.impl (.oder (.neg (.var 2)) (.neg (.var 0))) (.var 1)) : Formel (Fin 3)) ((.impl (.oder (.neg (.var 2)) (.neg (.var 0))) (.var 1)) : Formel (Fin 3)) :=
  by decide +kernel
theorem p316 : ¬ (Aequivalent ((.aequiv (.neg (.var 1)) (.var 0)) : Formel (Fin 2)) ((.aequiv (.var 1) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p317 : ¬ (Aequivalent ((.impl (.und (.neg (.var 0)) (.neg (.var 1))) (.var 2)) : Formel (Fin 3)) ((.impl (.und (.neg (.var 0)) (.neg (.var 1))) (.neg (.var 2))) : Formel (Fin 3))) :=
  by decide +kernel
theorem p318 : ¬ (Aequivalent ((.impl (.var 1) (.var 0)) : Formel (Fin 2)) ((.oder (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p319 : ¬ (Aequivalent ((.impl (.und (.var 1) (.neg (.var 0))) (.neg (.var 2))) : Formel (Fin 3)) ((.impl (.oder (.neg (.var 0)) (.neg (.var 1))) (.var 2)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p320 : ¬ (Aequivalent ((.impl (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) ((.aequiv (.var 1) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p321 : ¬ (Aequivalent ((.impl (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.aequiv (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p322 : ¬ (Aequivalent ((.impl (.und (.neg (.var 1)) (.neg (.var 0))) (.var 2)) : Formel (Fin 3)) ((.impl (.oder (.neg (.var 0)) (.neg (.var 1))) (.var 2)) : Formel (Fin 3))) :=
  by decide +kernel

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut alle : Array Name := #[]
  for i in [0:323] do
    let n := Name.mkSimple s!"p{i}"
    unless env.contains n do throwError "Satz {n} fehlt"
    for a in (← Lean.collectAxioms n) do
      unless alle.contains a do alle := alle.push a
  logInfo m!"Sätze p0 bis p322 vorhanden. Verwendete AXIOME {alle.toList}"
