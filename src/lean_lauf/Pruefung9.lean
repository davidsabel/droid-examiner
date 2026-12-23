import PruefVorspann
set_option maxRecDepth 100000
set_option linter.all false
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel DiskreteStrukturen.Relationen DiskreteStrukturen.Beweise
open DiskreteStrukturen.Algebra DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph Pruef
theorem p0 : wert ![true, true] ((.oder (.und (.var 0) (.neg (.var 1))) (.var 1)) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p1 : (![true, false] : Fin 2 → Bool) ∈ ({![true, false]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p2 : ∀ B : Fin 2 → Bool, wert B ((.impl (.impl (.var 0) (.var 1)) (.var 0)) : Formel (Fin 2)) = true ↔ B ∈ ({![true, false], ![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p3 : ∀ B : Fin 2 → Bool, wert B ((.und (.und (.neg (.var 1)) (.var 0)) (.oder (.var 0) (.var 0))) : Formel (Fin 2)) = true ↔ B ∈ ({![true, false]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p4 : modelle ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) = 3 :=
  by decide +kernel
theorem p5 : (∃ x ∈ ({2, 3, 7, 9} : Finset ℕ), (2 ∣ x)) :=
  by decide +kernel
theorem p6 : modelle ((.aequiv (.impl (.var 0) (.var 0)) (.und (.var 1) (.neg (.var 2)))) : Formel (Fin 3)) = 2 :=
  by decide +kernel
theorem p7 : modelle ((.oder (.und (.var 0) (.var 1)) (.und (.var 1) (.var 2))) : Formel (Fin 3)) = 3 :=
  by decide +kernel
theorem p8 : ¬ (Aequivalent ((.neg (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.aequiv (.oder (.var 1) (.var 1)) (.oder (.var 1) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p9 : ¬ (Aequivalent ((.neg (.impl (.var 0) (.var 1))) : Formel (Fin 2)) ((.impl (.var 0) (.aequiv (.var 0) (.neg (.var 0)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p10 : ¬ (Aequivalent ((.neg (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.und (.neg (.var 1)) (.neg (.neg (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p11 : Aequivalent ((.oder (.var 0) (.und (.var 1) (.var 2))) : Formel (Fin 3)) ((.und (.oder (.var 0) (.var 1)) (.oder (.var 0) (.var 2))) : Formel (Fin 3)) :=
  by decide +kernel
theorem p12 : ¬ (¬ (Vollstaendig ∅ ∅ {jNor})) :=
  not_not_intro voll_nor
theorem p13 : Fintype.card ((Fin 2 → Bool) → Bool) = 16 :=
  (Fintype.card_fun).trans ((congrArg (_ ^ ·) Fintype.card_fun).trans (by decide +kernel))
theorem p14 : ¬ (Aequivalent ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) ((.und (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p15 : ¬ (¬ Erfuellbar ((.oder (.impl (.var 0) (.oder (.var 1) (.var 1))) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p16 : Erfuellbar ((.oder (.var 0) (.oder (.und (.var 1) (.neg (.var 0))) (.var 0))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.oder (.var 0) (.oder (.und (.var 1) (.neg (.var 0))) (.var 0))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p17 : Tautologie ((.impl (.und (.oder (.var 1) (.var 1)) (.neg (.var 0))) (.aequiv (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p18 : ¬ (¬ Erfuellbar ((.oder (.aequiv (.neg (.var 1)) (.und (.var 1) (.var 0))) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p19 : ¬ ((∃ x ∈ ({0, 1, 2, 3, 4} : Finset ℕ), ((x * x) = 3))) :=
  by decide +kernel
theorem p20 : ¬ ((∀ x ∈ ({0, 1, 2, 3, 4} : Finset ℕ), (∃ y ∈ ({0, 1, 2, 3, 4} : Finset ℕ), ((x + y) = 3)))) :=
  by decide +kernel
theorem p21 : (∀ x ≥ 1, (2 ∣ x) ∨ (¬ 2 ∣ x)) :=
  fun x _ => em _
theorem p22 : ∀ (α : Type) (P : α → α → Prop), ((¬ (∃ x, ∀ y, P x y)) ↔ (∀ x, ∃ y, ¬ P x y)) :=
  fun α P => by simp only [not_forall, not_exists]
theorem p23 : ((Finset.Icc 1 30).filter (fun x => ((5 ∣ x) ∧ (2 ∣ x)))).card = 3 :=
  by decide +kernel
theorem p24 : ({2} : Finset ℕ) ⊆ ({2, 6, 8, 9} : Finset ℕ) :=
  by decide +kernel
theorem p25 : ({1, 6} : Finset ℕ) ⊆ ({1, 6} : Finset ℕ) :=
  by decide +kernel
theorem p26 : ({1, 2, 3, 4, 7} : Finset ℕ) ∪ ({7, 8} : Finset ℕ) = ({1, 2, 3, 4, 7, 8} : Finset ℕ) :=
  by decide +kernel
theorem p27 : ({2, 3, 4, 5, 6} : Finset ℕ) ∩ ({6, 7, 9} : Finset ℕ) = ({6} : Finset ℕ) :=
  by decide +kernel
theorem p28 : ¬ (({3, 9} : Finset ℕ) ∩ ({2, 3, 4, 8, 9} : Finset ℕ) = ({2, 3, 4, 8, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p29 : ({5, 6, 9} : Finset ℕ) ∩ ({8, 9} : Finset ℕ) = ({9} : Finset ℕ) :=
  by decide +kernel
theorem p30 : ¬ (({4, 7, 8} : Finset ℕ) ∪ ({2, 3, 4, 9} : Finset ℕ) = ({2, 3, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p31 : ¬ (({1, 2, 5, 6, 7} : Finset ℕ) ∩ ({3, 5} : Finset ℕ) = ({3} : Finset ℕ)) :=
  by decide +kernel
theorem p32 : 1 ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) :=
  by decide +kernel
theorem p33 : ({1, 2, 3, 4, 5, 7} : Finset ℕ) ∩ ({2, 3, 5, 9} : Finset ℕ) = ({2, 3, 5} : Finset ℕ) :=
  by decide +kernel
theorem p34 : ({6, 7, 8, 9} : Finset ℕ) ∩ ({1, 2, 4, 5, 7, 8} : Finset ℕ) = ({7, 8} : Finset ℕ) :=
  by decide +kernel
theorem p35 : (((Finset.Icc 1 10) \ ({1, 2, 3, 6, 7, 8} : Finset ℕ)) ∩ ({1, 5, 6, 9} : Finset ℕ)).card = 2 :=
  by decide +kernel
theorem p36 : ∀ {α : Type} (A B C U : Set α), A \ (B ∪ C) = (A \ B) ∩ (A \ C) :=
  by
  intro α A B C U
  first
  | exact fun h => Set.inter_eq_left.mpr h
  | (ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff]; tauto)
theorem p37 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (x ∈ A ∪ B ↔ (x ∈ A ∧ x ∉ B)) :=
  by decide +kernel
theorem p38 : ∀ (α : Type) (A B : Set α) (x : α), (x ∈ A \ B ↔ (x ∈ A ∧ x ∉ B)) :=
  fun α A B x => by first | exact Iff.rfl | exact Set.ext_iff
theorem p39 : (({4, 9} : Finset ℕ) ×ˢ ({1, 2, 9} : Finset ℕ)).card = 6 :=
  by decide +kernel
theorem p40 : ¬ ((199, 3) ∈ ({3, 5} : Finset ℕ) ×ˢ ({197, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p41 : ¬ ((4, 199) ∈ ({2, 3} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p42 : ¬ ((3, 198) ∈ ({3, 5} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p43 : ¬ ((199, 5) ∈ ({2, 5} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p44 : ¬ ((197, 3) ∈ ({3, 4} : Finset ℕ) ×ˢ ({197, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p45 : ¬ ((5, 198) ∈ ({4, 5} : Finset ℕ) ×ˢ ({197, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p46 : ∃ A B : Finset ℕ, A.card = 3 ∧ B.card = 1 ∧ (A ∩ B).card = 0 :=
  ⟨Finset.range 3, Finset.Ico 3 4, by decide +kernel⟩
theorem p47 : ∃ A B : Finset ℕ, A.card = 3 ∧ B.card = 1 ∧ (A ∩ B).card = 1 :=
  ⟨Finset.range 3, Finset.Ico 2 3, by decide +kernel⟩
theorem p48 : (((Finset.range 8).filter (fun m => m.testBit 1)) \ (((Finset.range 8).filter (fun m => m.testBit 0)) ∩ ((Finset.range 8).filter (fun m => m.testBit 2)))) = ({2, 3, 6} : Finset ℕ) :=
  by decide +kernel
theorem p49 : ((Finset.range 4) \ (((Finset.range 4).filter (fun m => m.testBit 0)) \ ((Finset.range 4).filter (fun m => m.testBit 1)))) = ({0, 2, 3} : Finset ℕ) :=
  by decide +kernel
theorem p50 : ¬ ((((Finset.range 8).filter (fun m => m.testBit 2)) ∪ ((Finset.range 8).filter (fun m => m.testBit 1))) = ({0, 1, 4, 5} : Finset ℕ)) :=
  by decide +kernel
theorem p51 : ¬ ((((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 0))) \ ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({2} : Finset ℕ)) :=
  by decide +kernel
theorem p52 : ¬ (((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 2)) ∩ ((Finset.range 8).filter (fun m => m.testBit 0)))) = ({6, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p53 : ¬ ((((Finset.range 4).filter (fun m => m.testBit 0)) \ ((Finset.range 4).filter (fun m => m.testBit 1))) = ({0, 1} : Finset ℕ)) :=
  by decide +kernel
theorem p54 : (((Finset.range 8).filter (fun m => m.testBit 1)) \ ((Finset.range 8).filter (fun m => m.testBit 2))) = ({2, 3} : Finset ℕ) :=
  by decide +kernel
theorem p55 : (Finset.powersetCard 2 (Finset.range 6)).card = 15 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p56 : ∀ A B : Finset ℕ, A.card = 4 → B.card = 7 → (A ∩ B).card = 3 → (A ∪ B).card = 8 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p57 : ∀ A B : Finset ℕ, A.card = 11 → B.card = 12 → (A ∩ B).card = 6 → (A ∪ B).card = 17 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p58 : ∀ A B : Finset ℕ, A.card = 12 → B.card = 8 → (A ∩ B).card = 4 → (A ∪ B).card = 16 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p59 : ¬ (∀ s ∈ ([1] : List ℤ), (-1 : ℤ) ^ (({1, 2} : Finset (Fin 4)).card + 1) = s) :=
  by decide +kernel
theorem p60 : (Finset.powersetCard 4 (Finset.range 5)).card = 5 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p61 : ∃ A B : Finset ℕ, A.card = 14 ∧ B.card = 12 ∧ (A ∩ B).card = 5 :=
  ⟨Finset.range 14, Finset.Ico 9 21, by decide +kernel⟩
theorem p62 : ∃ A B : Finset ℕ, A.card = 12 ∧ B.card = 6 ∧ (A ∩ B).card = 3 :=
  ⟨Finset.range 12, Finset.Ico 9 15, by decide +kernel⟩
theorem p63 : ((Finset.Icc 1 24).filter (fun x => 2 ∣ x ∨ 3 ∣ x)).card = 16 :=
  by decide +kernel
theorem p64 : reflexiv (({(0, 0), (1, 0), (1, 1), (2, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) :=
  (reflexiv_coe _).2 (by decide +kernel)
theorem p65 : reflexiv (({(0, 0), (1, 1), (1, 2), (2, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) :=
  (reflexiv_coe _).2 (by decide +kernel)
theorem p66 : ((Finset.Icc 1 7).image (fun x => (Finset.Icc 1 7).filter (fun y => y % 4 = x % 4))).card = 4 :=
  by decide +kernel
theorem p67 : ((Finset.Icc 1 4 ×ˢ Finset.Icc 1 4).filter (fun p => (p.1 ≤ p.2))).card = 10 :=
  by decide +kernel
theorem p68 : injektiv (![2, 1, 0] : Fin 3 → Fin 3) :=
  by decide +kernel
theorem p69 : ¬ (Function.Injective (fun x : ℕ+ => x ^ 2) ∧ Function.Surjective (fun x : ℕ+ => x ^ 2)) :=
  by
  first
  | exact fun h => absurd h.1 (fun a b h => by
  have h1 := congrArg PNat.val h
  simp only [PNat.pow_coe] at h1
  exact PNat.eq (Nat.pow_left_injective (by norm_num : 2 ≠ 0) h1))
  | exact fun h => absurd h.2 (fun h => by
  obtain ⟨x, hx⟩ := h 2
  have h1 := congrArg PNat.val hx
  simp only [PNat.pow_coe, PNat.val_ofNat] at h1
  have h2 : (x : ℕ) ≤ 1 := by nlinarith
  generalize (x : ℕ) = n at h1 h2
  interval_cases n <;> omega)
theorem p70 : ¬ (komp (({(1000, 1), (1001, 2), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (1, 1004), (3, 1005), (4, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1004), (1000, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p71 : ¬ (komp (({(1000, 2), (1001, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1004), (3, 1004), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1001, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p72 : komp (({(1000, 1), (1000, 3), (1001, 1), (1001, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (3, 1005), (4, 1003), (4, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1000, 1005), (1001, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p73 : ¬ (komp (({(1000, 4), (1001, 3), (1002, 2), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (0, 1004), (3, 1004), (4, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1001, 1005), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p74 : ¬ (komp (({(1000, 3), (1000, 4), (1002, 1), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1003), (2, 1006), (3, 1006), (4, 1005), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1005), (1000, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p75 : ¬ (komp (({(1000, 4), (1001, 2), (1002, 1), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1005), (1, 1006), (3, 1004), (3, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1001, 1005), (1002, 1005), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p76 : (1002, 1005) ∈ komp (({(1000, 2), (1001, 3), (1002, 1), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1005), (3, 1004), (5, 1003), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p77 : (1002, 1005) ∈ komp (({(1000, 4), (1001, 3), (1001, 4), (1002, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1004), (1, 1004), (1, 1005), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p78 : (komp (({(1000, 2), (1001, 2), (1001, 3), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (2, 1005), (3, 1004), (4, 1004), (5, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 4 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p79 : ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → (|a - a| ≤ 1) :=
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
theorem p80 : ¬ (((5 : ℤ) * (6 : ℤ) = (4 : ℤ) * (3 : ℤ))) :=
  by decide +kernel
theorem p81 : ¬ (((3 : ℤ) + 2 * (5 : ℤ) = (5 : ℤ) + 2 * (6 : ℤ))) :=
  by decide +kernel
theorem p82 : ¬ (((5 : ℤ) + 2 * (4 : ℤ) = (3 : ℤ) + 2 * (4 : ℤ))) :=
  by decide +kernel
theorem p83 : ¬ (((6 : ℤ) * (3 : ℤ) = (4 : ℤ) * (4 : ℤ))) :=
  by decide +kernel
theorem p84 : ((4 : ℤ) + 2 * (6 : ℤ) = (2 : ℤ) + 2 * (7 : ℤ)) :=
  by decide +kernel
theorem p85 : ¬ (umkehr (({(1, 2), (2, 3), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (2, 3), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p86 : ¬ (umkehr (({(2, 1), (2, 4), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p87 : ¬ (umkehr (({(1011, 1012), (1011, 1015), (1013, 1014)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1011, 1012), (1011, 1015), (1013, 1014)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p88 : ¬ (umkehr (({(1, 3), (2, 1), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (2, 1), (2, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p89 : ¬ (umkehr (({(1011, 1012), (1013, 1014), (1017, 1018)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1011, 1012), (1013, 1014), (1017, 1018)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p90 : ¬ (umkehr (({(1007, 1008), (1013, 1014), (1013, 1019)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1007, 1008), (1013, 1014), (1019, 1013)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p91 : (2, 4) ∈ umkehr (({(2, 4), (3, 2), (4, 2), (5, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p92 : ¬ (komp (({(2, 2), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p93 : ¬ (komp (({(2, 1), (2, 2), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1), (2, 2), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 1), (2, 2), (3, 1), (3, 2), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p94 : ¬ (komp (({(1, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p95 : ¬ (komp (({(3, 2), (3, 3), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(3, 2), (3, 3), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(3, 2), (3, 3), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p96 : ¬ (komp (({(1, 1), (1, 4), (3, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (1, 4), (3, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (1, 3), (1, 4), (3, 1), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p97 : ¬ (komp (({(1, 4), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 4), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p98 : (1001, 1) ∈ ({(1001, 1), (1002, 1), (1002, 3), (1002, 4)} : Finset (ℕ × ℕ)) ∧ (1, 1005) ∈ ({(0, 1003), (1, 1003), (1, 1005), (2, 1006), (5, 1005)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p99 : ¬ ((1000, 2) ∈ ({(1000, 4), (1001, 2), (1001, 3)} : Finset (ℕ × ℕ)) ∧ (2, 1003) ∈ ({(0, 1006), (2, 1004), (4, 1003), (5, 1005)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p100 : ¬ ((1000, 1) ∈ ({(1000, 1), (1000, 2), (1001, 2), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (1, 1004) ∈ ({(0, 1003), (2, 1004), (2, 1005), (5, 1005)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p101 : ¬ ((1001, 2) ∈ ({(1000, 1), (1000, 3), (1001, 1), (1001, 3)} : Finset (ℕ × ℕ)) ∧ (2, 1006) ∈ ({(0, 1004), (3, 1003), (3, 1006), (4, 1006), (5, 1004)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p102 : ¬ ((1001, 1) ∈ ({(1001, 2), (1001, 3), (1002, 2)} : Finset (ℕ × ℕ)) ∧ (1, 1006) ∈ ({(1, 1004), (3, 1005), (3, 1006), (4, 1005), (5, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p103 : ¬ ((1000, 5) ∈ ({(1000, 1), (1002, 1), (1002, 2), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (5, 1006) ∈ ({(0, 1005), (1, 1006), (2, 1006), (4, 1004)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p104 : ¬ ((36 : ℤ) % 4 = 5) :=
  by decide +kernel
theorem p105 : ¬ ((17 : ℤ) % 7 = 6) :=
  by decide +kernel
theorem p106 : ¬ ((22 : ℤ) % 7 = 0) :=
  by decide +kernel
theorem p107 : ¬ ((29 : ℤ) % 4 = 3) :=
  by decide +kernel
theorem p108 : ¬ ((-9 : ℤ) % 8 = 3) :=
  by decide +kernel
theorem p109 : ¬ (klasse (kongruent 6) (15) = klasse (kongruent 6) (17)) :=
  fun h => absurd ((klassen_gleich _ _ _).1 h) (by decide +kernel)
theorem p110 : klasse (kongruent 5) 9 = {y | ∃ i : ℤ, y = 4 + 5 * i} :=
  klasse_liste (by decide +kernel)
theorem p111 : ¬ (klasse (kongruent 4) 7 = {y | ∃ i : ℤ, 1 ≤ i ∧ y = 3 * i}) :=
  klasse_vielfache_nicht (by decide) (by decide)
theorem p112 : klasse (kongruent 4) 4 = {y | ∃ i : ℤ, y = 0 + 4 * i} :=
  klasse_liste (by decide +kernel)
theorem p113 : ¬ (klasse (kongruent 3) 3 = {y | ∃ i : ℤ, y = 2 + 3 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p114 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(1, 3), (1, 6), (2, 5), (3, 6)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(1, 3), (1, 6), (2, 5), (3, 6)} : Finset (ℕ × ℕ)))))).card = 3) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(1, 3), (1, 6), (2, 5), (3, 6)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(1, 3), (1, 6), (2, 5), (3, 6)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(1, 3), (1, 6), (2, 5), (3, 6)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(1, 3), (1, 6), (2, 5), (3, 6)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(1, 3), (1, 6), (2, 5), (3, 6)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(1, 3), (1, 6), (2, 5), (3, 6)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p115 : ¬ (surjektiv (![1, 1, 1, 1] : Fin 4 → Fin 4)) :=
  by decide +kernel
theorem p116 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = x + x} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 6, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p117 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 5, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p118 : {x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ x = 4 * y} = {x : ℕ | 1 ≤ x ∧ 4 ∣ x} :=
  by
  ext x; constructor
  · rintro ⟨h, y, _, rfl⟩; exact ⟨h, Dvd.intro _ rfl⟩
  · rintro ⟨h, y, rfl⟩; exact ⟨h, y, by omega, rfl⟩
theorem p119 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = x + x} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 8, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p120 : ¬ (Aequivalent ((.neg (.oder (.neg (.var 0)) (.neg (.var 1)))) : Formel (Fin 2)) ((.und (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p121 : (fun k : ℕ => k + 4) 25 = 29 :=
  by decide +kernel
theorem p122 : ¬ (Aequivalent (.impl (.var 0) (.var 1) : Formel (Fin 2)) (.impl (.var 1) (.var 0))) :=
  by decide +kernel
theorem p123 : Nat.Prime (5 ^ 2 + 5 + 41) :=
  by norm_num
theorem p124 : Nat.Prime (19 ^ 2 + 19 + 41) :=
  by norm_num
theorem p125 : Nat.Prime (33 ^ 2 + 33 + 41) :=
  by norm_num
theorem p126 : Nat.Prime (47 ^ 2 + 47 + 41) :=
  by norm_num
theorem p127 : Nat.Prime (61 ^ 2 + 61 + 41) :=
  by norm_num
theorem p128 : Nat.Prime (75 ^ 2 + 75 + 41) :=
  by norm_num
theorem p129 : ¬ Nat.Prime (89 ^ 2 + 89 + 41) :=
  by intro h; have := h.eq_one_or_self_of_dvd 83 (by norm_num); norm_num at this
theorem p130 : Nat.factorial 3 < 3 ^ 3 :=
  by decide
theorem p131 : ¬ (Nat.factorial 17 < 3 ^ 17) :=
  by decide
theorem p132 : ¬ (Nat.factorial 31 < 3 ^ 31) :=
  by decide
theorem p133 : ¬ (Nat.factorial 45 < 3 ^ 45) :=
  by decide
theorem p134 : ¬ (Nat.factorial 59 < 3 ^ 59) :=
  by decide
theorem p135 : ¬ (Nat.factorial 73 < 3 ^ 73) :=
  by decide
theorem p136 : ¬ (Nat.factorial 87 < 3 ^ 87) :=
  by decide
theorem p137 : (0 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p138 : (14 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p139 : (28 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p140 : (42 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p141 : (56 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p142 : (70 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p143 : (84 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p144 : (98 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p145 : ¬ Nat.Prime (2 ^ 11 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p146 : ¬ Nat.Prime (2 ^ 25 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p147 : ¬ Nat.Prime (2 ^ 39 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p148 : ¬ Nat.Prime (2 ^ 53 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p149 : ¬ Nat.Prime (2 ^ 67 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p150 : ¬ Nat.Prime (2 ^ 81 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p151 : ¬ Nat.Prime (2 ^ 95 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p152 : Nat.Prime (8 ^ 2 - 8 + 11) :=
  by norm_num
theorem p153 : ¬ Nat.Prime (22 ^ 2 - 22 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p154 : ¬ Nat.Prime (36 ^ 2 - 36 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 31 (by norm_num); norm_num at this
theorem p155 : ¬ Nat.Prime (50 ^ 2 - 50 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 23 (by norm_num); norm_num at this
theorem p156 : ¬ Nat.Prime (64 ^ 2 - 64 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 13 (by norm_num); norm_num at this
theorem p157 : ¬ Nat.Prime (78 ^ 2 - 78 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p158 : ¬ Nat.Prime (92 ^ 2 - 92 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 83 (by norm_num); norm_num at this
theorem p159 : (euklidZeile 87 51 4).1 / (euklidZeile 87 51 4).2 = 2 :=
  by decide +kernel
theorem p160 : (euklidZeile 60 42 0).1 / (euklidZeile 60 42 0).2 = 1 :=
  by decide +kernel
theorem p161 : (euklidZeile 192 104 1).1 % (euklidZeile 192 104 1).2 = 16 :=
  by decide +kernel
theorem p162 : Nat.gcd 80 36 = 4 :=
  by decide +kernel
theorem p163 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (8 : ℕ) = y} = (({1, 2, 4} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p164 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p165 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({2, 4, 7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p166 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (4 : ℕ) = y} = (({0, 1, 3} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p167 : ¬ ∀ n : ℤ, 1 ≤ n → (9 : ℤ) ∣ n ^ 2 + n :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p168 : ¬ ∀ n : ℤ, 1 ≤ n → (2 : ℤ) ∣ n ^ 3 + 2 * n :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p169 : ¬ SicherNachbarn 5 5 :=
  fun h => absurd (h ((Finset.range 5).image (fun i => 2 * i + 1)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem p170 : ¬ (∀ n ≥ 1, summe (fun i => i) n = n * (n + 1) * (2 * n + 1) / 6) :=
  fun h => absurd (h 2 (by decide)) (by decide)
theorem p171 : ¬ (∀ n ≥ 1, summe (fun i => 2 * i - 1) n = n ^ 2 + 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p172 : (1 + summe (fun i => 2 ^ i) 4) = 31 :=
  by decide +kernel
theorem p173 : rekursion 0 2 (-1) 3 = -7 :=
  by decide +kernel
theorem p174 : fibAb 0 2 3 = 4 :=
  by decide +kernel
theorem p175 : ∀ x ∈ Finset.Ico (0 : ℤ) 5, ∀ y ∈ Finset.Ico (0 : ℤ) 5, (fun a b : ℤ => max a b) x y = (fun a b : ℤ => max a b) y x :=
  by decide +kernel
theorem p176 : 8 ∈ Finset.Ico (0 : ℤ) 9 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 9, (∀ x ∈ Finset.Ico (0 : ℤ) 9, (fun a b : ℤ => min a b) x y = x ∧ (fun a b : ℤ => min a b) y x = x) ↔ y = 8 :=
  by decide +kernel
theorem p177 : 6 ∈ Finset.Ico 1 7 ∧ ∀ y ∈ Finset.Ico 1 7, (mulMod 7 6 y = 1 ∧ mulMod 7 y 6 = 1) ↔ y = 6 :=
  by decide +kernel
theorem p178 : OrdnungAdd 6 4 3 :=
  by decide +kernel
theorem p179 : OrdnungAdd 10 4 5 :=
  by decide +kernel
theorem p180 : ¬ (IstGruppe (Zn 12 \ {0}) (mulMod 12)) :=
  zn_ohne_null_nicht (a := 2) (b := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem p181 : 7 ∈ Finset.range 13 ∧ ∀ y ∈ Finset.range 13, ((5 * y + 6) % 13 = 2) ↔ y = 7 :=
  by decide +kernel
theorem p182 : 1 ∈ Finset.range 13 ∧ ∀ y ∈ Finset.range 13, ((3 * y + 12) % 13 = 2) ↔ y = 1 :=
  by decide +kernel
theorem p183 : Nat.gcd 27 21 = 3 :=
  by decide +kernel
theorem p184 : 3 ^ 4 % 5 = 1 :=
  by decide +kernel
theorem p185 : ¬ (IstGruppe (Set.univ : Set ℤ) (· * ·)) :=
  fun h => absurd ((gruppe_iff _ _).1 h).2.2 (fun ⟨e, _, hn, hi⟩ => by
  have he := (hn 1 trivial).1
  obtain ⟨y, hy, h1, h2⟩ := hi 2 trivial
  try simp only at he h1
  simp only [mul_one] at he; omega)
theorem p186 : Abgeschlossen ({n | 1 ≤ n} : Set ℕ) max :=
  fun x hx y _ => le_trans hx (le_max_left x y)
theorem p187 : HatInverse ({-2, -1, 0, 1, 2} : Set ℤ) (· + ·) :=
  ⟨0, by simp, fun x _ => ⟨zero_add x, add_zero x⟩, fun x hx => ⟨-x, by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *; omega, by simp, by simp⟩⟩
theorem p188 : IstGruppe (Set.univ : Set ℤ) (fun a b => a + b + (-1)) :=
  stern_gruppe (-1)
theorem p189 : IstGruppe (Set.univ : Set ℤ) (fun a b => a + b + (6)) :=
  stern_gruppe (6)
theorem p190 : ¬ ((3 : ℝ) + ((-3 : ℝ) / 1) + 3 * ((-3 : ℝ) / 1) = 0) :=
  by norm_num
theorem p191 : ¬ ((4 : ℝ) + ((4 : ℝ) / 1) = 0 ∧ (7 : ℝ) * ((1 : ℝ) / 7) = 1) :=
  by norm_num
theorem p192 : ¬ ((7 : ℝ) + ((1 : ℝ) / 7) + 7 * ((1 : ℝ) / 7) = 0) :=
  by norm_num
theorem p193 : ¬ ((5 : ℝ) + ((1 : ℝ) / 5) + 5 * ((1 : ℝ) / 5) = 0) :=
  by norm_num
theorem p194 : (fun x y => (![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → Fin 3) x y) 0 1 = 2 ∧ (fun x y => (![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → Fin 3) x y) 1 0 = 2 :=
  by decide +kernel
theorem p195 : ¬ ((∀ x, (fun x y => (![![3, 2, 1, 0], ![2, 0, 3, 1], ![1, 3, 0, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) 1 x = x ∧ (fun x y => (![![3, 2, 1, 0], ![2, 0, 3, 1], ![1, 3, 0, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) x 1 = x)) :=
  by decide +kernel
theorem p196 : ¬ (IstGruppe ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) (fun x y => (![![2, 0, 1], ![0, 1, 2], ![1, 1, 0]] : Fin 3 → Fin 3 → Fin 3) x y)) :=
  gruppe_nein (by decide +kernel)
theorem p197 : ¬ ((fun x y => (![![3, 2, 0, 1], ![2, 3, 1, 0], ![0, 1, 2, 3], ![1, 0, 3, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 0 0 = 2 ∧ (fun x y => (![![3, 2, 0, 1], ![2, 3, 1, 0], ![0, 1, 2, 3], ![1, 0, 3, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 0 0 = 2) :=
  by decide +kernel
theorem p198 : 1 ∈ ({1, 5} : Finset ℕ) :=
  by decide +kernel
theorem p199 : 2 ∈ ({2, 4} : Finset ℕ) :=
  by decide +kernel
theorem p200 : (gr 4 [(1, 2), (1, 3), (1, 4), (2, 4)] (by decide)).V.filter (fun v => (gr 4 [(1, 2), (1, 3), (1, 4), (2, 4)] (by decide)).grad v % 2 = 1) = ({1, 3} : Finset ℕ) :=
  by decide +kernel
theorem p201 : (gr 7 [(1, 5), (1, 7), (2, 5), (2, 6), (3, 4), (3, 5), (4, 7), (5, 6)] (by decide)).grad 2 = 2 :=
  by decide +kernel
theorem p202 : ¬ ((.inl ({(2, 3), (3, 1), (4, 3), (5, 1), (5, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 3), (2, 3), (4, 3), (5, 1), (5, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p203 : (.inl ({(2, 1), (2, 4), (3, 1), (3, 4), (5, 2)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(2, 1), (2, 4), (3, 1), (3, 4), (5, 2)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p204 : ¬ ((.inr ({{1, 3}, {1, 4}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 3), (1, 4), (2, 3), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p205 : (.inr ({{1, 3}, {1, 4}, {2, 3}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 3}, {1, 4}, {2, 3}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p206 : ¬ ((.inr ({{1, 2}, {2, 4}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 2), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p207 : ¬ ((.inl ({(1, 2), (1, 3), (2, 4), (4, 3), (4, 5), (5, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 2), (2, 4), (3, 1), (4, 3), (4, 5), (5, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p208 : ¬ ((gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)).E = ({{1, 4}, {2, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p209 : ¬ ((gr 5 [(1, 2), (1, 3), (1, 5), (2, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 5}, {2, 5}, {3, 4}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p210 : (gr 5 [(1, 2), (1, 3), (2, 4), (3, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {2, 4}, {3, 5}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p211 : (gr 5 [(1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p212 : ¬ ((gr 5 [(1, 3), (1, 5), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)] (by decide)).E = ({{1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p213 : ({1, 3} : Finset ℕ) ∈ (gr 6 [(1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 6)] (by decide)).E :=
  by decide +kernel
theorem p214 : ¬ (({2, 5} : Finset ℕ) ∈ (gr 6 [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)] (by decide)).E) :=
  by decide +kernel
theorem p215 : ∀ v ∈ (gr 9 [(1, 2), (1, 9), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)] (by decide)).V, (gr 9 [(1, 2), (1, 9), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)] (by decide)).grad v = 2 :=
  by decide +kernel
theorem p216 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([3, 3, 3, 2, 1] : List ℕ) : Multiset ℕ) → G.E.card = 6 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([3, 3, 3, 2, 1] : List ℕ).sum = 12 := by decide
  omega
theorem p217 : (gr 6 [(1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (5, 6)] (by decide)).V.val.map (gr 6 [(1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (5, 6)] (by decide)).grad = (([4, 3, 3, 3, 3, 2] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p218 : (gr 6 [(1, 2), (1, 4), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5)] (by decide)).V.val.map (gr 6 [(1, 2), (1, 4), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5)] (by decide)).grad = (([4, 3, 3, 3, 3, 2] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p219 : ¬ (ZnSternFin 6 = ({1} : Finset ℕ)) :=
  by decide +kernel
theorem p220 : ¬ (ZnSternFin 8 = ({3, 5, 6, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p221 : ((({4, 5, 6, 7} : Finset ℕ) ×ˢ ({4, 5, 6, 7} : Finset ℕ)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 ≠ 1)).card = 1 :=
  by decide +kernel
theorem p222 : (HatOffenenEulerweg (gr 4 [(1, 2), (2, 3), (2, 4), (3, 4)] (by decide)) ∧ ¬ (gr 4 [(1, 2), (2, 3), (2, 4), (3, 4)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 4 [(1, 2), (2, 3), (2, 4), (3, 4)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 4 [(1, 2), (2, 3), (2, 4), (3, 4)] (by decide)) := ⟨[2, 4, 3, 2, 1], 2, 1, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p223 : ¬ ((¬ (gr 4 [(1, 2), (1, 4), (2, 3), (3, 4)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 4 [(1, 2), (1, 4), (2, 3), (3, 4)] (by decide)))) :=
  by
  have t : (gr 4 [(1, 2), (1, 4), (2, 3), (3, 4)] (by decide)).Eulersch := ⟨[1, 4, 3, 2, 1], 1, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  have o : ¬ HatOffenenEulerweg (gr 4 [(1, 2), (1, 4), (2, 3), (3, 4)] (by decide)) := offen_nein_gerade _ (by decide +kernel)
  tauto
theorem p224 : ¬ ((HatOffenenEulerweg (gr 6 [(1, 4), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)) ∧ ¬ (gr 6 [(1, 4), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch)) :=
  by
  have t : ¬ (gr 6 [(1, 4), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : ¬ HatOffenenEulerweg (gr 6 [(1, 4), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)) := offen_nein_drei _ 1 2 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  tauto
theorem p225 : (HatOffenenEulerweg (gr 7 [(1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (6, 7)] (by decide)) ∧ ¬ (gr 7 [(1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (6, 7)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 7 [(1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (6, 7)] (by decide)).Eulersch := eulertour_nein _ 4 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 7 [(1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (6, 7)] (by decide)) := ⟨[6, 7, 3, 2, 6, 1, 7, 4, 5, 1, 4], 6, 4, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p226 : ¬ ((gr 6 [(1, 2), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 6 [(1, 2), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 6 [(1, 2), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] (by decide)) := ⟨[4, 6, 5, 2, 6, 3, 4, 2, 1], 4, 1, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p227 : (¬ (gr 6 [(1, 2), (1, 3), (1, 5), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 6 [(1, 2), (1, 3), (1, 5), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide))) :=
  by
  have t : ¬ (gr 6 [(1, 2), (1, 3), (1, 5), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : ¬ HatOffenenEulerweg (gr 6 [(1, 2), (1, 3), (1, 5), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)) := offen_nein_drei _ 1 4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  tauto
theorem p228 : (gr 5 [(1, 3), (2, 3), (2, 5), (3, 4)] (by decide)).Bipartit :=
  bipartit_ja (fun v => decide (v ∈ ({3, 5} : Finset ℕ))) (by decide +kernel)
theorem p229 : (gr 7 [(1, 2), (1, 5), (1, 6), (2, 3), (2, 7), (3, 4)] (by decide)).Baum :=
  baum_ja _ (zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 2, 3, 1, 1, 2] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 2, 3, 1, 1, 2] : List ℕ).getD v 0) (by decide +kernel)) (by decide +kernel)
theorem p230 : ¬ (gr 5 [(1, 4), (2, 4), (2, 5), (3, 5), (4, 5)] (by decide)).Baum :=
  baum_nein_anzahl _ (by decide +kernel)
theorem p231 : ∀ A B C : Finset ℕ, (A).card = 9 → (B).card = 9 → (C).card = 9 → (A ∩ B).card = 3 → (A ∩ C).card = 3 → (B ∩ C).card = 3 → (A ∩ B ∩ C).card = 2 → (A ∪ B ∪ C).card = 20 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p232 : ∀ A B C : Finset ℕ, (A).card = 11 → (B).card = 9 → (C).card = 11 → (A ∩ B).card = 4 → (A ∩ C).card = 4 → (B ∩ C).card = 4 → (A ∩ B ∩ C).card = 3 → (A ∪ B ∪ C).card = 22 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p233 : ∀ A B C : Finset ℕ, (A).card = 7 → (B).card = 5 → (C).card = 7 → (A ∩ B).card = 3 → (A ∩ C).card = 3 → (B ∩ C).card = 3 → (A ∩ B ∩ C).card = 2 → (A ∪ B ∪ C).card = 12 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p234 : ∀ A B : Finset ℕ, (A).card = 7 → (A ∩ B).card = 5 → (A ∪ B).card = 9 → (B).card = 7 :=
  by
  intro A B h0 h1 h2
  have h := Finset.card_union_add_card_inter A B
  push_cast at *
  omega
theorem p235 : ∃ A B C : Finset ℕ, (A).card = 9 ∧ (B).card = 11 ∧ (C).card = 15 ∧ (A ∩ B).card = 5 ∧ (A ∩ C).card = 5 ∧ (B ∩ C).card = 6 ∧ (A ∩ B ∩ C).card = 2 ∧ (A ∪ B ∪ C).card = 21 :=
  ⟨({0, 9, 10, 11, 12, 13, 14, 19, 20} : Finset ℕ), ({1, 2, 9, 10, 11, 15, 16, 17, 18, 19, 20} : Finset ℕ), ({3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20} : Finset ℕ), by decide +kernel⟩
theorem p236 : ∃ A B : Finset ℕ, A.card = 5 ∧ B.card = 2 ∧ (A ∩ B).card = 1 :=
  ⟨Finset.range 5, Finset.Ico 4 6, by decide +kernel⟩
theorem p237 : ¬ (((3) : ℝ) ∈ Set.Ioo ((3) : ℝ) ((9) : ℝ)) :=
  by norm_num [Set.mem_Ioo]
theorem p238 : ∀ A B : Finset ℕ, (A \ B) ∩ (A ∩ B) = ∅ :=
  by intro A B; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty]; tauto
theorem p239 : Fintype.card (Fin 3 × Fin 5 × Fin 6) = 90 :=
  by simp
theorem p240 : ({(1, 4), (3, 2), (4, 2)} : Finset (ℕ × ℕ)) ⊆ ({(1, 2), (1, 4), (3, 2), (4, 2)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(1, 2), (1, 4), (3, 2), (4, 2)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(1, 2), (1, 4), (3, 2), (4, 2)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(1, 2), (1, 4), (3, 2), (4, 2)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(1, 2), (1, 4), (3, 2), (4, 2)} : Finset (ℕ × ℕ)).powerset, ({(1, 4), (3, 2), (4, 2)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(1, 2), (1, 4), (3, 2), (4, 2)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p241 : (3, 3) ∈ ({(2, 3), (2, 4), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p242 : ({(2, 1), (2, 3), (2, 4), (4, 1)} : Finset (ℕ × ℕ)).card = 4 :=
  by decide +kernel
theorem p243 : ¬ (∀ t : ℝ, (fun x : ℝ => (x + (2)) / 6) (6 * t + (2)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p244 : ∀ t : ℝ, (fun x : ℝ => (x - (1)) / 6) (6 * t + (1)) = t :=
  by intro t; ring
theorem p245 : ¬ (∀ t : ℝ, (fun x : ℝ => 4 * x - (2)) (4 * t + (2)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p246 : ∀ f : Fin 5 → Fin 4, ∃ c, 2 ≤ (Finset.univ.filter (fun x => f x = c)).card :=
  fun f => by
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := 1) f (by simp)
  exact ⟨c, hc⟩
theorem p247 : ∀ f : Fin 4 → Fin 3, ∃ c, 2 ≤ (Finset.univ.filter (fun x => f x = c)).card :=
  fun f => by
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := 1) f (by simp)
  exact ⟨c, hc⟩
theorem p248 : ¬ ((fun n : ℕ => n.factorial > n ^ 2) 3) :=
  by decide +kernel
theorem p249 : ¬ ((fun n : ℕ => 2 ^ n > 3 * n) 3) :=
  by decide +kernel
theorem p250 : (([[0, 1, 1], [1, 0, 0], [1, 0, 0]] : List (List ℕ)).getD 0 []).sum = 2 :=
  by decide +kernel
theorem p251 : (((Finset.Icc 1 6) ×ˢ (Finset.Icc 1 6)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (5, 6)} : Finset (ℕ × ℕ)))).card = 7 :=
  by decide +kernel
theorem p252 : (((Finset.Icc 1 5) ×ˢ (Finset.Icc 1 5)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 4), (2, 4), (2, 5), (3, 4), (4, 5)} : Finset (ℕ × ℕ)))).card = 5 :=
  by decide +kernel
theorem p253 : ¬ (∃ f : Fin 5 → Fin 2, ∀ e ∈ ([(0, 2), (0, 3), (0, 4), (1, 2), (3, 4)] : List (Fin 5 × Fin 5)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p254 : ¬ (∃ f : Fin 4 → Fin 2, ∀ e ∈ ([(0, 2), (0, 3), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p255 : ∃ f : Fin 4 → Fin 4, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 1), (0, 2), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (3, 1)] : List (Fin 4 × Fin 4))) = decide ((f u, f v) ∈ ([(0, 2), (0, 3), (1, 2), (2, 0), (2, 1), (2, 3), (3, 0), (3, 2)] : List (Fin 4 × Fin 4))) :=
  ⟨![0, 2, 3, 1], by decide +kernel⟩
theorem p256 : ∃ f : Fin 4 → Fin 4, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 2), (1, 3), (2, 0), (2, 3), (3, 1), (3, 2)] : List (Fin 4 × Fin 4))) = decide ((f u, f v) ∈ ([(0, 3), (1, 2), (2, 1), (2, 3), (3, 0), (3, 2)] : List (Fin 4 × Fin 4))) :=
  ⟨![0, 1, 3, 2], by decide +kernel⟩
theorem p257 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.impl (.var 1) (.var 1)) : Formel (Fin 2))) = [true, true, true, true] :=
  by decide +kernel
theorem p258 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.neg (.oder (.neg (.var 0)) (.var 1))) : Formel (Fin 2))) = [false, false, true, false] :=
  by decide +kernel
theorem p259 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.impl (.var 1) (.oder (.impl (.neg (.var 0)) (.var 1)) (.var 0))) : Formel (Fin 2))) = [true, true, true, true] :=
  by decide +kernel
theorem p260 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.impl (.var 1) (.oder (.impl (.var 0) (.var 0)) (.oder (.var 1) (.var 1)))) : Formel (Fin 2))) = [true, true, true, true] :=
  by decide +kernel
theorem p261 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c = 1) ∧ (c ≠ 0 → c = 2)) ↔ c = 1) :=
  by decide +kernel
theorem p262 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c ≠ 1) ∧ (c ≠ 1 → c ≠ 2)) ↔ c = 2) :=
  by decide +kernel
theorem p263 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c = 0) ∧ (c ≠ 2 → c ≠ 0)) ↔ c = 2) :=
  by decide +kernel
theorem p264 : ∀ c : Fin 3, ((c ≠ 1 → c = 2) ∧ (c ≠ 0 → c ≠ 2)) ↔ c = 1 :=
  by decide +kernel
theorem p265 : ∀ c : Fin 3, ((c ≠ 0 → c ≠ 1) ∧ (c ≠ 1 → c = 2)) ↔ c = 2 :=
  by decide +kernel
theorem p266 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c ≠ 0) ∧ (c ≠ 0 → c ≠ 1)) ↔ c = 1) :=
  by decide +kernel
theorem p267 : ∀ B : Fin 3 → Bool, wert B ((.oder (.und (.var 0) (.var 1)) (.var 2)) : Formel (Fin 3)) = wert B ((.oder (.und (.var 0) (.var 1)) (.var 2)) : Formel (Fin 3)) :=
  by decide +kernel
theorem p268 : ¬ (Aequivalent ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) ((.impl (.var 1) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p269 : ((Finset.Icc 1 20).filter (fun x => (3 ∣ x))).card = 6 :=
  by decide +kernel
theorem p270 : ((Finset.Icc 1 36).filter (fun x => (¬ (4 ∣ x)))).card = 27 :=
  by decide +kernel
theorem p271 : ¬ ∀ A B C U : Finset ℕ, A \ (B ∩ C) = (A \ B) ∩ (A \ C) :=
  fun h => absurd (h ({0} : Finset ℕ) (∅ : Finset ℕ) ({0} : Finset ℕ) {0, 1, 2, 3, 4}) (by decide)
theorem p272 : ((Finset.Icc 1 12).filter (fun x => 5 ∣ x ∨ 2 ∣ x)).card = 7 :=
  by decide +kernel
theorem p273 : ((Finset.Icc 1 24).filter (fun x => 5 ∣ x ∨ 3 ∣ x)).card = 11 :=
  by decide +kernel
theorem p274 : ((Finset.Icc 1 7).image (fun x => (Finset.Icc 1 7).filter (fun y => y % 5 = x % 5))).card = 5 :=
  by decide +kernel
theorem p275 : ((Finset.Icc 1 7).image (fun x => (Finset.Icc 1 7).filter (fun y => y % 3 = x % 3))).card = 3 :=
  by decide +kernel
theorem p276 : ¬ (Function.Injective (fun x : ℤ => x ^ 2) ∧ Function.Surjective (fun x : ℤ => x ^ 2)) :=
  by
  first
  | exact fun h => absurd h.1 (fun h => absurd (h (show (1 : ℤ) ^ 2 = (-1) ^ 2 by norm_num)) (by norm_num))
  | exact fun h => absurd h.2 (fun h => by obtain ⟨x, hx⟩ := h (-1); simp only at hx; nlinarith [sq_nonneg x])
theorem p277 : ¬ (∀ a b c d e f : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ e → 1 ≤ f → (a * b ≠ c * d) → (c * d ≠ e * f) → (a * b ≠ e * f)) :=
  fun h => absurd (h 1 1 1 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
theorem p278 : ¬ (∀ a b c d e f : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ e → 1 ≤ f → (|a - c| ≤ 1) → (|c - e| ≤ 1) → (|a - e| ≤ 1)) :=
  fun h => absurd (h 1 1 2 1 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
theorem p279 : ¬ (klasse (kongruent 5) 5 = {y | ∃ i : ℤ, y = 2 + 5 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p280 : ¬ (klasse (kongruent 6) 10 = {y | ∃ i : ℤ, 1 ≤ i ∧ y = 4 * i}) :=
  klasse_vielfache_nicht (by decide) (by decide)
theorem p281 : ¬ ({x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ y = 9 * x} = {x : ℕ | 1 ≤ x ∧ 9 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 9, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p282 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = x + x} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 3, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p283 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 8, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p284 : ¬ (2 ^ 2 > 2 ^ 2) :=
  by decide
theorem p285 : 2 ^ 16 > 16 ^ 2 :=
  by decide
theorem p286 : 2 ^ 30 > 30 ^ 2 :=
  by decide
theorem p287 : 2 ^ 44 > 44 ^ 2 :=
  by decide
theorem p288 : 2 ^ 58 > 58 ^ 2 :=
  by decide
theorem p289 : 2 ^ 72 > 72 ^ 2 :=
  by decide
theorem p290 : 2 ^ 86 > 86 ^ 2 :=
  by decide
theorem p291 : ¬ ∀ n : ℤ, 1 ≤ n → (12 : ℤ) ∣ n ^ 3 - n :=
  fun h => absurd (h 2 (by decide)) (by decide)
theorem p292 : ¬ ∀ n : ℤ, 1 ≤ n → (10 : ℤ) ∣ n ^ 3 + 2 * n :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p293 : ¬ ∀ n : ℤ, 1 ≤ n → (10 : ℤ) ∣ n * (n + 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p294 : Sicher 3 3 7 :=
  sicher_genug (by decide) (by decide)
theorem p295 : rekursion 0 1 (-1) 3 = -3 :=
  by decide +kernel
theorem p296 : rekursion 0 1 (0) 3 = 0 :=
  by decide +kernel
theorem p297 : rekursion 1 1 (0) 2 = 1 :=
  by decide +kernel
theorem p298 : rekursion 2 2 (2) 3 = 30 :=
  by decide +kernel
theorem p299 : rekursion 0 1 (3) 3 = 9 :=
  by decide +kernel
theorem p300 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 3, ∀ y ∈ Finset.Ico (0 : ℤ) 3, (fun a b : ℤ => (a - b) % 3) x y = (fun a b : ℤ => (a - b) % 3) y x) :=
  by decide +kernel
theorem p301 : ∀ x ∈ Finset.Ico (0 : ℤ) 3, ∀ y ∈ Finset.Ico (0 : ℤ) 3, (fun a b : ℤ => (a + b) % 3) x y = (fun a b : ℤ => (a + b) % 3) y x :=
  by decide +kernel
theorem p302 : 1 ∈ Finset.Ico (0 : ℤ) 5 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 5, (∀ x ∈ Finset.Ico (0 : ℤ) 5, (fun a b : ℤ => (a + b + 4) % 5) x y = x ∧ (fun a b : ℤ => (a + b + 4) % 5) y x = x) ↔ y = 1 :=
  by decide +kernel
theorem p303 : 4 ∈ Finset.Ico (0 : ℤ) 9 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 9, (∀ x ∈ Finset.Ico (0 : ℤ) 9, (fun a b : ℤ => (a + b + 5) % 9) x y = x ∧ (fun a b : ℤ => (a + b + 5) % 9) y x = x) ↔ y = 4 :=
  by decide +kernel
theorem p304 : 1 ∈ Finset.Ico (0 : ℤ) 6 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 6, (∀ x ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (a + b + 5) % 6) x y = x ∧ (fun a b : ℤ => (a + b + 5) % 6) y x = x) ↔ y = 1 :=
  by decide +kernel
theorem p305 : ¬ (IstGruppe (Zn 14 \ {0}) (mulMod 14)) :=
  zn_ohne_null_nicht (a := 2) (b := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem p306 : ¬ (IstGruppe (Zn 12) (mulMod 12)) :=
  zn_mal_nicht (by decide)
theorem p307 : ¬ (IstKoerper (Zn 14) (addMod 14) (mulMod 14) 0) :=
  fun h => absurd ((zp_koerper_iff 14 (by decide)).1 h) (by norm_num)
theorem p308 : 2 ^ 2 % 10 = 4 :=
  by decide +kernel
theorem p309 : Assoziativ (Set.univ : Set ℤ) (· * ·) :=
  fun x _ y _ z _ => mul_assoc x y z
theorem p310 : (gr 3 [(1, 2), (1, 3), (2, 3)] (by decide)).E.card = 3 :=
  by decide +kernel
theorem p311 : 4 ∈ ZnSternFin 7 ∧ ∀ y ∈ ZnSternFin 7, (mulMod 7 2 y = 1) ↔ y = 4 :=
  by decide +kernel
theorem p312 : 6 ∈ ZnSternFin 13 ∧ ∀ y ∈ ZnSternFin 13, (mulMod 13 11 y = 1) ↔ y = 6 :=
  by decide +kernel
theorem p313 : ¬ (Aequivalent ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) ((.impl (.var 0) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p314 : ¬ (Aequivalent ((.und (.var 1) (.var 0)) : Formel (Fin 2)) ((.impl (.var 1) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p315 : ¬ (Aequivalent ((.impl (.oder (.neg (.var 2)) (.neg (.var 0))) (.var 1)) : Formel (Fin 3)) ((.impl (.aequiv (.neg (.var 2)) (.neg (.var 0))) (.var 1)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p316 : ¬ (Aequivalent ((.aequiv (.neg (.var 1)) (.var 0)) : Formel (Fin 2)) ((.und (.neg (.var 1)) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p317 : ¬ (Aequivalent ((.aequiv (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2)) ((.und (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p318 : ¬ (Aequivalent ((.und (.var 1) (.var 0)) : Formel (Fin 2)) ((.aequiv (.neg (.var 1)) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p319 : Aequivalent ((.impl (.und (.var 1) (.neg (.var 0))) (.neg (.var 2))) : Formel (Fin 3)) ((.impl (.und (.var 1) (.neg (.var 0))) (.neg (.var 2))) : Formel (Fin 3)) :=
  by decide +kernel
theorem p320 : ¬ (Aequivalent ((.impl (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) ((.impl (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p321 : ¬ (Aequivalent ((.aequiv (.und (.var 0) (.var 2)) (.var 1)) : Formel (Fin 3)) ((.impl (.oder (.neg (.var 0)) (.neg (.var 2))) (.var 1)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p322 : ¬ (Aequivalent ((.impl (.und (.neg (.var 1)) (.neg (.var 0))) (.var 2)) : Formel (Fin 3)) ((.impl (.und (.var 0) (.var 1)) (.var 2)) : Formel (Fin 3))) :=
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
