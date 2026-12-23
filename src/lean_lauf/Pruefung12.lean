import PruefVorspann
set_option maxRecDepth 100000
set_option linter.all false
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel DiskreteStrukturen.Relationen DiskreteStrukturen.Beweise
open DiskreteStrukturen.Algebra DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph Pruef
theorem p0 : wert ![true, true] ((.und (.aequiv (.var 0) (.var 0)) (.neg (.neg (.var 1)))) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p1 : ∀ B : Fin 3 → Bool, wert B ((.und (.neg (.var 2)) (.impl (.var 0) (.neg (.var 1)))) : Formel (Fin 3)) = false ↔ B ∈ ({![false, false, true], ![false, true, true], ![true, false, true], ![true, true, false], ![true, true, true]} : Finset (Fin 3 → Bool)) :=
  by decide +kernel
theorem p2 : ∀ B : Fin 2 → Bool, wert B ((.oder (.und (.neg (.var 0)) (.var 0)) (.var 1)) : Formel (Fin 2)) = true ↔ B ∈ ({![false, true], ![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p3 : wert ![false, false] ((.aequiv (.var 0) (.var 1)) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p4 : ¬ ((∀ x ∈ ({2, 4, 8} : Finset ℕ), (x > 3))) :=
  by decide +kernel
theorem p5 : ¬ ((∃ x ∈ ({3, 7, 8, 9} : Finset ℕ), (x < 2))) :=
  by decide +kernel
theorem p6 : modelle ((.oder (.und (.neg (.var 1)) (.var 0)) (.neg (.var 2))) : Formel (Fin 3)) = 5 :=
  by decide +kernel
theorem p7 : modelle ((.impl (.und (.var 0) (.neg (.var 1))) (.neg (.var 2))) : Formel (Fin 3)) = 7 :=
  by decide +kernel
theorem p8 : ¬ (Aequivalent ((.neg (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.aequiv (.var 1) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p9 : ¬ (Aequivalent ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.neg (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p10 : ¬ (Aequivalent ((.neg (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.oder (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p11 : Aequivalent ((.und (.var 0) (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.var 0) : Formel (Fin 2)) :=
  by decide +kernel
theorem p12 : ¬ (Vollstaendig ∅ ∅ {jImpl}) :=
  nicht_voll_wahr (by simp) (by simp) (by simp [jNicht, jUnd, jOder, jImpl, jAequiv, jNand, jNor, semNeg, semUnd, semOder, semImpl, semAequiv])
theorem p13 : Aequivalent ((.und (.var 0) (.var 1)) : Formel (Fin 2)) ((.neg (.oder (.neg (.var 0)) (.neg (.var 1)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p14 : Tautologie ((.impl (.und (.var 0) (.und (.var 0) (.var 1))) (.var 0)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p15 : ¬ Erfuellbar ((.und (.neg (.neg (.var 0))) (.und (.neg (.neg (.var 1))) (.neg (.var 0)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p16 : ¬ (Erfuellbar ((.oder (.var 1) (.impl (.var 1) (.und (.var 0) (.var 0)))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.oder (.var 1) (.impl (.var 1) (.und (.var 0) (.var 0)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p17 : Tautologie ((.oder (.und (.var 1) (.aequiv (.neg (.var 1)) (.var 0))) (.aequiv (.neg (.var 1)) (.neg (.var 1)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p18 : ¬ (¬ Erfuellbar ((.impl (.neg (.oder (.var 1) (.neg (.var 0)))) (.oder (.und (.var 0) (.var 1)) (.oder (.var 0) (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p19 : (∃ x ∈ ({0, 1, 2, 3} : Finset ℕ), (∀ y ∈ ({0, 1, 2, 3} : Finset ℕ), ((x + y) ≥ 2))) :=
  by decide +kernel
theorem p20 : (∃ y ∈ ({0, 1, 2, 3, 4} : Finset ℕ), (∀ x ∈ ({0, 1, 2, 3, 4} : Finset ℕ), (x ≤ y))) :=
  by decide +kernel
theorem p21 : ¬ ∀ P Q : Fin 2 → Bool, ((∃ x, (P x = true) ∨ (Q x = true)) ↔ ((∃ x, (P x = true)) ∧ (∃ x, (Q x = true)))) :=
  by decide +kernel
theorem p22 : ∀ (α : Type) (P : α → α → Prop), ((¬ (∃ x, ∃ y, P x y)) ↔ (∀ x, ∀ y, ¬ P x y)) :=
  fun α P => by simp only [not_forall, not_exists]
theorem p23 : ((Finset.Icc 1 30).filter (fun x => (3 ∣ x))).card = 10 :=
  by decide +kernel
theorem p24 : (.inl 5 : ℕ ⊕ Finset ℕ) ∈ ({.inl 5, .inl 8, .inl 9} : Finset (ℕ ⊕ Finset ℕ)) :=
  by decide +kernel
theorem p25 : (.inl 3 : ℕ ⊕ Finset ℕ) ∈ ({.inl 3, .inl 4, .inl 5, .inl 7, .inl 8} : Finset (ℕ ⊕ Finset ℕ)) :=
  by decide +kernel
theorem p26 : ¬ (({4, 5} : Finset ℕ) ∩ ({5, 9} : Finset ℕ) = ({9} : Finset ℕ)) :=
  by decide +kernel
theorem p27 : ¬ (({1, 2, 5, 6, 7} : Finset ℕ) ∩ ({2, 7} : Finset ℕ) = ({1, 2, 5, 6, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p28 : ¬ (({1, 2, 5, 7, 8} : Finset ℕ) ∪ ({1, 4, 6, 8, 9} : Finset ℕ) = ({1, 8} : Finset ℕ)) :=
  by decide +kernel
theorem p29 : ¬ (({1, 3, 5, 8} : Finset ℕ) ∩ ({4, 5, 7} : Finset ℕ) = ({4, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p30 : ({4, 7, 8} : Finset ℕ) \ ({1, 2, 4, 5, 9} : Finset ℕ) = ({7, 8} : Finset ℕ) :=
  by decide +kernel
theorem p31 : ¬ (({1, 3, 6} : Finset ℕ) ∪ ({1, 2, 5, 8} : Finset ℕ) = ({1} : Finset ℕ)) :=
  by decide +kernel
theorem p32 : ({2, 3, 5, 6, 8} : Finset ℕ) \ ({3, 5, 6, 7} : Finset ℕ) = ({2, 8} : Finset ℕ) :=
  by decide +kernel
theorem p33 : 7 ∈ ({7} : Finset ℕ) :=
  by decide +kernel
theorem p34 : 1 ∈ ({1, 2, 3, 4, 5, 7, 9} : Finset ℕ) :=
  by decide +kernel
theorem p35 : ((({3, 6, 8} : Finset ℕ) ∪ ({1, 2, 4, 7} : Finset ℕ)) ∩ ({1, 3, 4, 5, 6, 7} : Finset ℕ)).card = 5 :=
  by decide +kernel
theorem p36 : ∀ {α : Type} (A B C U : Set α), (U \ (A ∩ B)) = (U \ (A)) ∪ (U \ (B)) :=
  by
  intro α A B C U
  first
  | exact fun h => Set.inter_eq_left.mpr h
  | (ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff]; tauto)
theorem p37 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (A = B ↔ (x ∈ A ∧ x ∈ B)) :=
  by decide +kernel
theorem p38 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (x ∈ A ∪ B ↔ (x ∈ A ∧ x ∈ B)) :=
  by decide +kernel
theorem p39 : (({2, 5, 6, 7} : Finset ℕ) ×ˢ ({2, 5, 6, 7} : Finset ℕ)).card = 16 :=
  by decide +kernel
theorem p40 : (1, 197) ∈ ({1, 3} : Finset ℕ) ×ˢ ({197, 200} : Finset ℕ) :=
  by decide +kernel
theorem p41 : ¬ ((2, 201) ∈ ({2, 4} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p42 : ¬ ((2, 200) ∈ ({3, 5} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p43 : ¬ ((198, 1) ∈ ({1, 2} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p44 : (3, 197) ∈ ({3, 4} : Finset ℕ) ×ˢ ({197, 199} : Finset ℕ) :=
  by decide +kernel
theorem p45 : ¬ ((197, 1) ∈ ({1, 4} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ)) :=
  by decide +kernel
theorem p46 : ∀ A B : Finset ℕ, A.card = 1 → B.card = 4 → (A ×ˢ B).powerset.card = 16 :=
  by intro A B ha hb; rw [Finset.card_powerset, Finset.card_product, ha, hb]; norm_num
theorem p47 : ∀ A B : Finset ℕ, A.card = 2 → B.card = 3 → Disjoint A B → (A ∪ B).powerset.card = 32 :=
  by
  intro A B ha hb hd
  have h := Finset.card_union_of_disjoint hd
  rw [Finset.card_powerset, h, ha, hb]; norm_num
theorem p48 : ¬ (((((Finset.range 8).filter (fun m => m.testBit 0)) ∩ ((Finset.range 8).filter (fun m => m.testBit 2))) ∪ ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({0, 1, 3, 4, 5, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p49 : ¬ (((Finset.range 4) \ ((Finset.range 4).filter (fun m => m.testBit 0))) = ({0, 2, 3} : Finset ℕ)) :=
  by decide +kernel
theorem p50 : (((Finset.range 4).filter (fun m => m.testBit 0)) ∪ ((Finset.range 4).filter (fun m => m.testBit 1))) = ({1, 2, 3} : Finset ℕ) :=
  by decide +kernel
theorem p51 : ¬ ((((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1))) ∪ ((Finset.range 8).filter (fun m => m.testBit 0))) = ({2} : Finset ℕ)) :=
  by decide +kernel
theorem p52 : ((Finset.range 4) \ (((Finset.range 4).filter (fun m => m.testBit 0)) ∪ ((Finset.range 4).filter (fun m => m.testBit 1)))) = ({0} : Finset ℕ) :=
  by decide +kernel
theorem p53 : ¬ ((((Finset.range 4) \ ((Finset.range 4).filter (fun m => m.testBit 0))) ∩ ((Finset.range 4).filter (fun m => m.testBit 1))) = ({0, 1} : Finset ℕ)) :=
  by decide +kernel
theorem p54 : ((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 1)) \ ((Finset.range 8).filter (fun m => m.testBit 2)))) = ({0, 1, 4, 5, 6, 7} : Finset ℕ) :=
  by decide +kernel
theorem p55 : (Finset.powersetCard 3 (Finset.range 5)).card = 10 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p56 : ∃ A B : Finset ℕ, A.card = 10 ∧ B.card = 7 ∧ (A ∩ B).card = 6 :=
  ⟨Finset.range 10, Finset.Ico 4 11, by decide +kernel⟩
theorem p57 : ∃ A B : Finset ℕ, A.card = 6 ∧ B.card = 7 ∧ (A ∩ B).card = 3 :=
  ⟨Finset.range 6, Finset.Ico 3 10, by decide +kernel⟩
theorem p58 : ∃ A B : Finset ℕ, A.card = 7 ∧ B.card = 4 ∧ (A ∩ B).card = 1 :=
  ⟨Finset.range 7, Finset.Ico 6 10, by decide +kernel⟩
theorem p59 : ∀ s ∈ ([-1] : List ℤ), (-1 : ℤ) ^ (({1, 3} : Finset (Fin 5)).card + 1) = s :=
  by decide +kernel
theorem p60 : ∀ A B : Finset ℕ, A.card = 7 → B.card = 7 → (A ∩ B).card = 3 → (A ∪ B).card = 11 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p61 : ∀ A B : Finset ℕ, A.card = 9 → B.card = 9 → (A ∩ B).card = 1 → (A ∪ B).card = 17 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p62 : ∀ A B : Finset ℕ, A.card = 8 → B.card = 5 → (A ∩ B).card = 1 → (A ∪ B).card = 12 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p63 : ((Finset.Icc 1 15).filter (fun x => 3 ∣ x ∨ 2 ∣ x)).card = 10 :=
  by decide +kernel
theorem p64 : transitiv (({(0, 2), (2, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) :=
  (transitiv_coe _).2 (by decide +kernel)
theorem p65 : ((Finset.Icc 1 13).image (fun x => (Finset.Icc 1 13).filter (fun y => y % 4 = x % 4))).card = 4 :=
  by decide +kernel
theorem p66 : ((Finset.Icc 1 5 ×ˢ Finset.Icc 1 5).filter (fun p => (p.1 ≤ p.2))).card = 15 :=
  by decide +kernel
theorem p67 : injektiv (![0, 2, 1] : Fin 3 → Fin 4) :=
  by decide +kernel
theorem p68 : ¬ (bijektiv (![0, 0, 2, 1] : Fin 4 → Fin 3)) :=
  by decide +kernel
theorem p69 : ¬ (Function.Injective (fun x : ℤ => x ^ 2)) :=
  fun h => absurd (h (show (1 : ℤ) ^ 2 = (-1) ^ 2 by norm_num)) (by norm_num)
theorem p70 : komp (({(1000, 1), (1001, 2), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (1, 1004), (3, 1005), (4, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p71 : ¬ (komp (({(1000, 1), (1000, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (1, 1006), (4, 1003), (4, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1002, 1003), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p72 : ¬ (komp (({(1000, 1), (1000, 3), (1001, 1), (1001, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (3, 1005), (4, 1003), (4, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1001, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p73 : komp (({(1000, 2), (1001, 2), (1002, 1), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1006), (2, 1003), (5, 1003), (5, 1004), (5, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1001, 1003), (1002, 1003), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p74 : ¬ (komp (({(1000, 3), (1000, 4), (1002, 1), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1003), (2, 1006), (3, 1006), (4, 1005), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1005), (1000, 1006), (1002, 1003), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p75 : ¬ (komp (({(1000, 2), (1001, 1), (1001, 4), (1002, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (1, 1006), (3, 1004), (5, 1003), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1001, 1003), (1001, 1006), (1002, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p76 : ¬ ((1000, 1004) ∈ komp (({(1001, 3), (1001, 4), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (2, 1003), (3, 1003), (4, 1003), (5, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p77 : (komp (({(1000, 2), (1002, 1), (1002, 3), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1004), (0, 1006), (1, 1004), (3, 1003), (3, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 3 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p78 : (komp (({(1000, 4), (1001, 1), (1001, 3), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (3, 1005), (4, 1005), (5, 1003), (5, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 2 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p79 : ∀ a b c d e f : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ e → 1 ≤ f → (max a b = max c d) → (max c d = max e f) → (max a b = max e f) :=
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
theorem p80 : ¬ (((5 : ℤ) * (4 : ℤ) = (4 : ℤ) * (3 : ℤ))) :=
  by decide +kernel
theorem p81 : ¬ (((3 : ℤ) + 2 * (5 : ℤ) = (5 : ℤ) + 2 * (3 : ℤ))) :=
  by decide +kernel
theorem p82 : ¬ (((6 : ℤ) - (2 : ℤ) = (6 : ℤ) - (5 : ℤ))) :=
  by decide +kernel
theorem p83 : ¬ ((({(3 : ℤ), (4 : ℤ)} : Finset ℤ) = {(1 : ℤ), (5 : ℤ)})) :=
  by decide +kernel
theorem p84 : ¬ ((({(2 : ℤ), (5 : ℤ)} : Finset ℤ) = {(6 : ℤ), (5 : ℤ)})) :=
  by decide +kernel
theorem p85 : umkehr (({(1, 2), (1, 3), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (2, 1), (3, 1), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p86 : ¬ (umkehr (({(1, 3), (1, 4), (3, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (1, 4), (3, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p87 : ¬ (umkehr (({(2, 1), (3, 1), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (2, 1), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p88 : ¬ (umkehr (({(1, 2), (2, 3), (3, 2), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 1), (2, 3), (3, 2), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p89 : ¬ (umkehr (({(2, 4), (3, 1), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 4), (3, 1), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p90 : ¬ (umkehr (({(1007, 1008), (1013, 1014), (1017, 1018)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1007, 1008), (1014, 1013), (1017, 1018)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p91 : ¬ ((1, 2) ∈ umkehr (({(1, 2), (2, 3), (4, 5), (5, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p92 : ¬ (komp (({(1, 2), (1, 3), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 2), (1, 3), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p93 : ¬ (komp (({(3, 3), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(3, 3), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(3, 3), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p94 : komp (({(1, 4), (2, 3), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 4), (2, 3), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (2, 2), (3, 3), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p95 : ¬ (komp (({(1, 3), (2, 2), (2, 3), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 3), (2, 2), (2, 3), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p96 : ¬ (komp (({(1, 3), (2, 1), (2, 2), (2, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 3), (2, 1), (2, 2), (2, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 1), (2, 2), (2, 3), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p97 : ¬ (komp (({(1, 2), (1, 3), (3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 2), (1, 3), (3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (2, 2), (3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p98 : ¬ ((1001, 3) ∈ ({(1000, 1), (1001, 1), (1001, 2)} : Finset (ℕ × ℕ)) ∧ (3, 1006) ∈ ({(0, 1003), (1, 1004), (1, 1006), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p99 : ¬ ((1000, 4) ∈ ({(1000, 1), (1000, 4), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (4, 1006) ∈ ({(1, 1006), (2, 1003), (4, 1004), (5, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p100 : ¬ ((1002, 1) ∈ ({(1000, 3), (1002, 3), (1002, 4)} : Finset (ℕ × ℕ)) ∧ (1, 1003) ∈ ({(0, 1003), (0, 1004), (0, 1006), (3, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p101 : ¬ ((1002, 3) ∈ ({(1001, 2), (1001, 3), (1002, 2)} : Finset (ℕ × ℕ)) ∧ (3, 1006) ∈ ({(0, 1005), (2, 1006), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p102 : ¬ ((1001, 1) ∈ ({(1000, 2), (1001, 2), (1001, 4), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (1, 1004) ∈ ({(0, 1006), (1, 1003), (1, 1005), (2, 1006), (4, 1004)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p103 : ¬ ((-17 : ℤ) % 2 = 0) :=
  by decide +kernel
theorem p104 : (-9 : ℤ) % 3 = 0 :=
  by decide +kernel
theorem p105 : ¬ ((-16 : ℤ) % 3 = -1) :=
  by decide +kernel
theorem p106 : ¬ ((-16 : ℤ) % 5 = 6) :=
  by decide +kernel
theorem p107 : (55 : ℤ) % 3 = 1 :=
  by decide +kernel
theorem p108 : ¬ ((54 : ℤ) % 8 = 8) :=
  by decide +kernel
theorem p109 : klasse (kongruent 6) (29) = klasse (kongruent 6) (35) :=
  (klassen_gleich _ _ _).2 (by decide +kernel)
theorem p110 : ¬ (klasse (kongruent 4) 5 = {y | ∃ i : ℤ, y = 0 + 4 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p111 : ¬ (klasse (kongruent 6) 11 = {y | ∃ i : ℤ, 1 ≤ i ∧ y = 5 * i}) :=
  klasse_vielfache_nicht (by decide) (by decide)
theorem p112 : ¬ (klasse (kongruent 6) 6 = {y | ∃ i : ℤ, y = 2 + 6 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p113 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(2, 3), (2, 6), (3, 6)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(2, 3), (2, 6), (3, 6)} : Finset (ℕ × ℕ)))))).card = 4) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(2, 3), (2, 6), (3, 6)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(2, 3), (2, 6), (3, 6)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(2, 3), (2, 6), (3, 6)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(2, 3), (2, 6), (3, 6)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(2, 3), (2, 6), (3, 6)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(2, 3), (2, 6), (3, 6)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p114 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(1, 6), (3, 5)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(1, 6), (3, 5)} : Finset (ℕ × ℕ)))))).card = 4) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(1, 6), (3, 5)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(1, 6), (3, 5)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(1, 6), (3, 5)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(1, 6), (3, 5)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(1, 6), (3, 5)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(1, 6), (3, 5)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p115 : ¬ (injektiv (![3, 3, 3, 3] : Fin 4 → Fin 5)) :=
  by decide +kernel
theorem p116 : ¬ ({x : ℕ | 1 ≤ x ∧ 1 ≤ x ^ 2} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 2
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 12, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p117 : {x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ x = 6 * y} = {x : ℕ | 1 ≤ x ∧ 6 ∣ x} :=
  by
  ext x; constructor
  · rintro ⟨h, y, _, rfl⟩; exact ⟨h, Dvd.intro _ rfl⟩
  · rintro ⟨h, y, rfl⟩; exact ⟨h, y, by omega, rfl⟩
theorem p118 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 2, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p119 : ¬ ({x : ℕ | 1 ≤ x ∧ 1 ≤ x ^ 2} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 2
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 8, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p120 : ¬ (Aequivalent ((.neg (.oder (.neg (.var 0)) (.neg (.var 1)))) : Formel (Fin 2)) ((.oder (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p121 : (fun k : ℕ => k + 2) 11 = 13 :=
  by decide +kernel
theorem p122 : Aequivalent (.impl (.var 0) (.var 1) : Formel (Fin 2)) (.impl (.neg (.var 1)) (.neg (.var 0))) :=
  by decide +kernel
theorem p123 : Nat.Prime (8 ^ 2 + 8 + 41) :=
  by norm_num
theorem p124 : Nat.Prime (22 ^ 2 + 22 + 41) :=
  by norm_num
theorem p125 : Nat.Prime (36 ^ 2 + 36 + 41) :=
  by norm_num
theorem p126 : Nat.Prime (50 ^ 2 + 50 + 41) :=
  by norm_num
theorem p127 : Nat.Prime (64 ^ 2 + 64 + 41) :=
  by norm_num
theorem p128 : Nat.Prime (78 ^ 2 + 78 + 41) :=
  by norm_num
theorem p129 : Nat.Prime (92 ^ 2 + 92 + 41) :=
  by norm_num
theorem p130 : Nat.factorial 6 < 3 ^ 6 :=
  by decide
theorem p131 : ¬ (Nat.factorial 20 < 3 ^ 20) :=
  by decide
theorem p132 : ¬ (Nat.factorial 34 < 3 ^ 34) :=
  by decide
theorem p133 : ¬ (Nat.factorial 48 < 3 ^ 48) :=
  by decide
theorem p134 : ¬ (Nat.factorial 62 < 3 ^ 62) :=
  by decide
theorem p135 : ¬ (Nat.factorial 76 < 3 ^ 76) :=
  by decide
theorem p136 : ¬ (Nat.factorial 90 < 3 ^ 90) :=
  by decide
theorem p137 : ¬ ((3 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p138 : ¬ ((17 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p139 : ¬ ((31 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p140 : ¬ ((45 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p141 : ¬ ((59 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p142 : ¬ ((73 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p143 : ¬ ((87 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p144 : Nat.Prime (2 ^ 0 + 1) :=
  by norm_num
theorem p145 : ¬ Nat.Prime (2 ^ 14 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p146 : ¬ Nat.Prime (2 ^ 28 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p147 : ¬ Nat.Prime (2 ^ 42 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p148 : ¬ Nat.Prime (2 ^ 56 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 257 (by norm_num); norm_num at this
theorem p149 : ¬ Nat.Prime (2 ^ 70 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p150 : ¬ Nat.Prime (2 ^ 84 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p151 : ¬ Nat.Prime (2 ^ 98 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p152 : ¬ Nat.Prime (11 ^ 2 - 11 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p153 : ¬ Nat.Prime (25 ^ 2 - 25 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 13 (by norm_num); norm_num at this
theorem p154 : Nat.Prime (39 ^ 2 - 39 + 11) :=
  by norm_num
theorem p155 : Nat.Prime (53 ^ 2 - 53 + 11) :=
  by norm_num
theorem p156 : ¬ Nat.Prime (67 ^ 2 - 67 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p157 : Nat.Prime (81 ^ 2 - 81 + 11) :=
  by norm_num
theorem p158 : Nat.Prime (95 ^ 2 - 95 + 11) :=
  by norm_num
theorem p159 : (euklidZeile 28 20 1) = (20, 8) ∧ 20 / 8 = 2 ∧ 20 % 8 = 4 :=
  by decide +kernel
theorem p160 : (euklidZeile 160 88 3) = (16, 8) ∧ 16 / 8 = 2 ∧ 16 % 8 = 0 :=
  by decide +kernel
theorem p161 : (euklidZeile 104 80 2) = (24, 8) ∧ 24 / 8 = 3 ∧ 24 % 8 = 0 :=
  by decide +kernel
theorem p162 : Nat.gcd 57 51 = 3 :=
  by decide +kernel
theorem p163 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (3 : ℕ) = y} = (({0, 1, 2} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p164 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (4 : ℕ) = y} = (({0} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p165 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (8 : ℕ) = y} = (({7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p166 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (5 : ℕ) = y} = (({2, 3} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p167 : ∀ n : ℤ, (3 : ℤ) ∣ n ^ 3 - n :=
  fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by
  push_cast
  generalize (n : ZMod 3) = x
  revert x; decide)
theorem p168 : SicherNachbarn 3 4 :=
  nachbarn_genug 3 4 (by decide)
theorem p169 : Sicher 4 2 5 :=
  sicher_genug (by decide) (by decide)
theorem p170 : ∀ n ≥ 1, summe (fun i => 2 * i) n = n * (n + 1) :=
  fun n _ => by
  have h : ∀ m, summe (fun i => 2 * i) m = m * (m + 1) := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => show summe _ k + _ = _; rw [ih]; ring
  exact h n
theorem p171 : ¬ (∀ n ≥ 1, (1 + summe (fun i => 2 ^ i) n) = n ^ 2) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p172 : summe (fun i => i) 6 = 21 :=
  by decide +kernel
theorem p173 : rekursion 0 2 (2) 2 = 6 :=
  by decide +kernel
theorem p174 : ∀ x ∈ Finset.Ico (0 : ℤ) 4, ∀ y ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => (a + b + 1) % 4) x y = (fun a b : ℤ => (a + b + 1) % 4) y x :=
  by decide +kernel
theorem p175 : ∀ x ∈ Finset.Ico (0 : ℤ) 6, ∀ y ∈ Finset.Ico (0 : ℤ) 6, ∀ z ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => max a b) ((fun a b : ℤ => max a b) x y) z = (fun a b : ℤ => max a b) x ((fun a b : ℤ => max a b) y z) :=
  by decide +kernel
theorem p176 : 0 ∈ Finset.Ico (0 : ℤ) 7 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 7, (∀ x ∈ Finset.Ico (0 : ℤ) 7, (fun a b : ℤ => max a b) x y = x ∧ (fun a b : ℤ => max a b) y x = x) ↔ y = 0 :=
  by decide +kernel
theorem p177 : 6 ∈ Finset.Ico 1 13 ∧ ∀ y ∈ Finset.Ico 1 13, (mulMod 13 11 y = 1 ∧ mulMod 13 y 11 = 1) ↔ y = 6 :=
  by decide +kernel
theorem p178 : OrdnungAdd 9 4 9 :=
  by decide +kernel
theorem p179 : ¬ (IstGruppe (Zn 2) (mulMod 2)) :=
  zn_mal_nicht (by decide)
theorem p180 : ¬ (IstKoerper (Zn 21) (addMod 21) (mulMod 21) 0) :=
  fun h => absurd ((zp_koerper_iff 21 (by decide)).1 h) (by norm_num)
theorem p181 : 10 ∈ Finset.range 13 ∧ ∀ y ∈ Finset.range 13, ((7 * y + 6) % 13 = 11) ↔ y = 10 :=
  by decide +kernel
theorem p182 : 2 ∈ Finset.range 7 ∧ ∀ y ∈ Finset.range 7, ((4 * y + 6) % 7 = 0) ↔ y = 2 :=
  by decide +kernel
theorem p183 : Nat.gcd 165 66 = 33 :=
  by decide +kernel
theorem p184 : 4 ^ 3 % 10 = 4 :=
  by decide +kernel
theorem p185 : ¬ (IstGruppe ({-2, -1, 0, 1, 2} : Set ℤ) (· + ·)) :=
  fun h => absurd ((gruppe_iff _ _).1 h).1 (fun h => absurd (h 2 (by simp) 1 (by simp)) (by norm_num))
theorem p186 : ¬ Abgeschlossen ({-1, 0, 1} : Set ℤ) (· + ·) :=
  fun h => absurd (h 1 (by simp) 1 (by simp)) (by norm_num)
theorem p187 : HatNeutrales ({-2, -1, 0, 1, 2} : Set ℤ) (· + ·) :=
  ⟨0, by simp, fun x _ => ⟨zero_add x, add_zero x⟩⟩
theorem p188 : ∀ e : ℤ, (∀ a : ℤ, a + e + (4) = a ∧ e + a + (4) = a) ↔ e = -4 :=
  fun e => ⟨fun h => by have := (h 0).1; omega, fun h a => by omega⟩
theorem p189 : ∀ e : ℤ, (∀ a : ℤ, a + e + (-3) = a ∧ e + a + (-3) = a) ↔ e = 3 :=
  fun e => ⟨fun h => by have := (h 0).1; omega, fun h a => by omega⟩
theorem p190 : (3 : ℝ) + ((-3 : ℝ) / 4) + 3 * ((-3 : ℝ) / 4) = 0 :=
  by norm_num
theorem p191 : ¬ ((2 : ℝ) + ((-2 : ℝ) / 1) + 2 * ((-2 : ℝ) / 1) = 0) :=
  by norm_num
theorem p192 : ¬ ((7 : ℝ) + ((-7 : ℝ) / 1) + 7 * ((-7 : ℝ) / 1) = 0) :=
  by norm_num
theorem p193 : (∀ x, (fun x y => (![![1, 3, 0, 2], ![3, 2, 1, 0], ![0, 1, 2, 3], ![2, 0, 3, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 2 x = x ∧ (fun x y => (![![1, 3, 0, 2], ![3, 2, 1, 0], ![0, 1, 2, 3], ![2, 0, 3, 1]] : Fin 4 → Fin 4 → Fin 4) x y) x 2 = x) :=
  by decide +kernel
theorem p194 : IstGruppe ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) (fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) :=
  gruppe_ja (by decide +kernel)
theorem p195 : (∀ x, (fun x y => (![![2, 0, 3, 1], ![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 3, 0, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 1 x = x ∧ (fun x y => (![![2, 0, 3, 1], ![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 3, 0, 2]] : Fin 4 → Fin 4 → Fin 4) x y) x 1 = x) :=
  by decide +kernel
theorem p196 : ¬ ((fun x y => (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) x y) 1 1 = 0 ∧ (fun x y => (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) x y) 1 1 = 0) :=
  by decide +kernel
theorem p197 : ¬ ((fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 2 0 = 0 ∧ (fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 0 2 = 0) :=
  by decide +kernel
theorem p198 : (gr 6 [(1, 2), (2, 3), (2, 5), (3, 4), (3, 6), (4, 5)] (by decide)).V.filter (fun v => (gr 6 [(1, 2), (2, 3), (2, 5), (3, 4), (3, 6), (4, 5)] (by decide)).grad v % 2 = 1) = ({1, 2, 3, 6} : Finset ℕ) :=
  by decide +kernel
theorem p199 : (gr 7 [(1, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)] (by decide)).V.filter (fun v => (gr 7 [(1, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)] (by decide)).grad v % 2 = 1) = ({2, 3, 4, 7} : Finset ℕ) :=
  by decide +kernel
theorem p200 : 1 ∈ ({1, 4} : Finset ℕ) :=
  by decide +kernel
theorem p201 : (gr 4 [(1, 2), (1, 4), (2, 3), (3, 4)] (by decide)).grad 4 = 2 :=
  by decide +kernel
theorem p202 : ¬ ((.inl ({(1, 5), (3, 2), (3, 4), (4, 2), (4, 5), (5, 2)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 5), (3, 1), (3, 2), (3, 4), (4, 5), (5, 2)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p203 : ¬ ((.inl ({(1, 2), (2, 3), (3, 1), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 3}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p204 : ¬ ((.inr ({{1, 4}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 4), (2, 3), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p205 : (.inl ({(1, 4), (3, 2), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 4), (3, 2), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p206 : ¬ ((.inl ({(1, 2), (1, 3), (4, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 3), (2, 4), (4, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p207 : ¬ ((.inr ({{1, 3}, {1, 4}, {2, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 3), (1, 4), (2, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p208 : (gr 4 [(1, 4), (2, 4), (3, 4)] (by decide)).E = ({{1, 4}, {2, 4}, {3, 4}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p209 : ¬ ((gr 5 [(1, 2), (1, 3), (1, 5), (2, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {2, 5}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p210 : ¬ ((gr 4 [(1, 2), (1, 4), (3, 4)] (by decide)).E = ({{1, 2}, {1, 4}, {2, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p211 : ¬ ((gr 5 [(1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 4}, {2, 4}, {3, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p212 : ¬ ((gr 5 [(1, 3), (1, 5), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)] (by decide)).E = ({{1, 3}, {1, 5}, {2, 3}, {2, 4}, {3, 4}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p213 : ({1, 3} : Finset ℕ) ∈ (gr 4 [(1, 3), (1, 4), (2, 4)] (by decide)).E :=
  by decide +kernel
theorem p214 : (K 3).E.card = 3 :=
  (K_kanten 3 (by decide)).trans (by decide +kernel)
theorem p215 : ¬ (gr 7 [(1, 2), (1, 7), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)] (by decide)).Bipartit :=
  bipartit_nein _ [1, 2, 3, 4, 5, 6, 7, 1] 1 ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
theorem p216 : (gr 5 [(1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)] (by decide)).V.val.map (gr 5 [(1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)] (by decide)).grad = (([3, 3, 3, 3, 2] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p217 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([3, 2, 1, 1, 1] : List ℕ) : Multiset ℕ) → G.E.card = 4 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([3, 2, 1, 1, 1] : List ℕ).sum = 8 := by decide
  omega
theorem p218 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([3, 3, 2, 1, 1] : List ℕ) : Multiset ℕ) → G.E.card = 5 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([3, 3, 2, 1, 1] : List ℕ).sum = 10 := by decide
  omega
theorem p219 : ¬ (ZnSternFin 12 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ)) :=
  by decide +kernel
theorem p220 : ¬ (ZnSternFin 8 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p221 : ((({5, 6, 7, 8, 9} : Finset ℕ) ×ˢ ({5, 6, 7, 8, 9} : Finset ℕ)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 = 1)).card = 8 :=
  by decide +kernel
theorem p222 : ¬ ((gr 6 [(1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (2, 5), (4, 5), (4, 6)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 6 [(1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (2, 5), (4, 5), (4, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 6 [(1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (2, 5), (4, 5), (4, 6)] (by decide)) := ⟨[2, 5, 4, 6, 1, 4, 2, 3, 1], 2, 1, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p223 : (gr 7 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (5, 7), (6, 7)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 3, 1, 2, 1, 3, 3] : List ℕ).getD v 0) (fun v => ([0, 0, 2, 1, 3, 1, 2, 2] : List ℕ).getD v 0) (by decide +kernel)
theorem p224 : (¬ (gr 7 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 5), (4, 6), (4, 7), (5, 6)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 7 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 5), (4, 6), (4, 7), (5, 6)] (by decide))) :=
  by
  have t : ¬ (gr 7 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 5), (4, 6), (4, 7), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : ¬ HatOffenenEulerweg (gr 7 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 5), (4, 6), (4, 7), (5, 6)] (by decide)) := offen_nein_drei _ 1 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  tauto
theorem p225 : (gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 1, 2, 1] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 1, 2, 1] : List ℕ).getD v 0) (by decide +kernel)
theorem p226 : ¬ ((gr 5 [(1, 4), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 5 [(1, 4), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)] (by decide)).Eulersch := eulertour_nein _ 4 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 5 [(1, 4), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)] (by decide)) := ⟨[5, 4, 2, 3, 5, 1, 4], 5, 4, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p227 : (gr 5 [(1, 4), (2, 4), (3, 4), (4, 5)] (by decide)).Bipartit :=
  bipartit_ja (fun v => decide (v ∈ ({4} : Finset ℕ))) (by decide +kernel)
theorem p228 : (gr 7 [(1, 5), (2, 5), (3, 7), (4, 7), (5, 6), (5, 7)] (by decide)).Bipartit :=
  bipartit_ja (fun v => decide (v ∈ ({5, 3, 4} : Finset ℕ))) (by decide +kernel)
theorem p229 : ∀ G : Graph ℕ, G.Baum → G.V.card = 12 → G.E.card = 11 :=
  fun G h hn => by have := baum_kanten G h; omega
theorem p230 : (gr 7 [(1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)] (by decide)).E.card = 12 :=
  by decide +kernel
theorem p231 : ∃ A B C : Finset ℕ, (A).card = 12 ∧ (B).card = 13 ∧ (C).card = 9 ∧ (A ∩ B).card = 5 ∧ (A ∩ C).card = 5 ∧ (B ∩ C).card = 3 ∧ (A ∩ B ∩ C).card = 1 ∧ (A ∪ B ∪ C).card = 22 :=
  ⟨({0, 1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 21} : Finset ℕ), ({3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 19, 20, 21} : Finset ℕ), ({9, 10, 15, 16, 17, 18, 19, 20, 21} : Finset ℕ), by decide +kernel⟩
theorem p232 : ∃ A B C : Finset ℕ, (A).card = 11 ∧ (B).card = 11 ∧ (C).card = 11 ∧ (A ∩ B).card = 5 ∧ (A ∩ C).card = 5 ∧ (B ∩ C).card = 5 ∧ (A ∩ B ∩ C).card = 2 ∧ (A ∪ B ∪ C).card = 20 :=
  ⟨({0, 1, 2, 9, 10, 11, 12, 13, 14, 18, 19} : Finset ℕ), ({3, 4, 5, 9, 10, 11, 15, 16, 17, 18, 19} : Finset ℕ), ({6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19} : Finset ℕ), by decide +kernel⟩
theorem p233 : ∃ A B C : Finset ℕ, (A).card = 6 ∧ (B).card = 6 ∧ (C).card = 6 ∧ (A ∩ B).card = 3 ∧ (A ∩ C).card = 3 ∧ (B ∩ C).card = 3 ∧ (A ∩ B ∩ C).card = 2 ∧ (A ∪ B ∪ C).card = 11 :=
  ⟨({0, 1, 6, 7, 9, 10} : Finset ℕ), ({2, 3, 6, 8, 9, 10} : Finset ℕ), ({4, 5, 7, 8, 9, 10} : Finset ℕ), by decide +kernel⟩
theorem p234 : ∃ A B : Finset ℕ, A.card = 7 ∧ B.card = 8 ∧ (A ∩ B).card = 5 :=
  ⟨Finset.range 7, Finset.Ico 2 10, by decide +kernel⟩
theorem p235 : ∀ A B C : Finset ℕ, (A).card = 13 → (B).card = 13 → (C).card = 9 → (A ∩ B).card = 7 → (A ∩ C).card = 4 → (B ∩ C).card = 6 → (A ∪ B ∪ C).card = 21 → (A ∩ B ∩ C).card = 3 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p236 : ¬ (((-1) : ℝ) ∈ Set.Ico ((0) : ℝ) ((5) : ℝ)) :=
  by norm_num [Set.mem_Ico]
theorem p237 : ((-2) : ℝ) ∈ Set.Icc ((-2) : ℝ) ((1) : ℝ) :=
  by norm_num [Set.mem_Icc]
theorem p238 : ({1, 6, 7} : Finset ℕ) ∩ ({2, 3, 8} : Finset ℕ) = ∅ :=
  by decide +kernel
theorem p239 : Fintype.card (Fin 3 → Fin 2) = 8 :=
  by simp
theorem p240 : ({(3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)).card = 4 :=
  by decide +kernel
theorem p241 : ({(1, 3), (1, 4), (2, 4), (3, 1)} : Finset (ℕ × ℕ)) ⊆ ({(1, 1), (1, 3), (1, 4), (2, 4), (3, 1), (3, 3), (3, 4)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(1, 1), (1, 3), (1, 4), (2, 4), (3, 1), (3, 3), (3, 4)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(1, 1), (1, 3), (1, 4), (2, 4), (3, 1), (3, 3), (3, 4)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(1, 1), (1, 3), (1, 4), (2, 4), (3, 1), (3, 3), (3, 4)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(1, 1), (1, 3), (1, 4), (2, 4), (3, 1), (3, 3), (3, 4)} : Finset (ℕ × ℕ)).powerset, ({(1, 3), (1, 4), (2, 4), (3, 1)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(1, 1), (1, 3), (1, 4), (2, 4), (3, 1), (3, 3), (3, 4)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p242 : ({(1, 3), (1, 4), (4, 2)} : Finset (ℕ × ℕ)) ⊆ ({(1, 2), (1, 3), (1, 4), (4, 2)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(1, 2), (1, 3), (1, 4), (4, 2)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(1, 2), (1, 3), (1, 4), (4, 2)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(1, 2), (1, 3), (1, 4), (4, 2)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(1, 2), (1, 3), (1, 4), (4, 2)} : Finset (ℕ × ℕ)).powerset, ({(1, 3), (1, 4), (4, 2)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(1, 2), (1, 3), (1, 4), (4, 2)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p243 : ∀ t : ℝ, (fun x : ℝ => (x - (-3)) / 2) (2 * t + (-3)) = t :=
  by intro t; ring
theorem p244 : ¬ (∀ t : ℝ, (fun x : ℝ => x / 5 - (1)) (5 * t + (1)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p245 : ∀ t : ℝ, (fun x : ℝ => (x - (2)) / 5) (5 * t + (2)) = t :=
  by intro t; ring
theorem p246 : ∃ f : Fin 6 → Fin 2, ∀ c, (Finset.univ.filter (fun x => f x = c)).card < 4 :=
  ⟨fun i => ⟨i.1 % 2, Nat.mod_lt _ (by decide +kernel)⟩, by decide +kernel⟩
theorem p247 : ∃ f : Fin 8 → Fin 4, ∀ c, (Finset.univ.filter (fun x => f x = c)).card < 3 :=
  ⟨fun i => ⟨i.1 % 4, Nat.mod_lt _ (by decide +kernel)⟩, by decide +kernel⟩
theorem p248 : ∀ n ∈ Finset.Icc 4 40, n ^ 2 ≥ n + 10 :=
  by decide +kernel
theorem p249 : (([[0, 1, 0], [1, 0, 1], [0, 1, 0]] : List (List ℕ)).getD 0 []).sum = 1 :=
  by decide +kernel
theorem p250 : (([[0, 0, 1, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 1, 0], [1, 0, 1, 0, 0], [0, 1, 0, 0, 0]] : List (List ℕ)).getD 0 []).sum = 2 :=
  by decide +kernel
theorem p251 : (((Finset.Icc 1 5) ×ˢ (Finset.Icc 1 5)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 2), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)} : Finset (ℕ × ℕ)))).card = 4 :=
  by decide +kernel
theorem p252 : ∃ f : Fin 6 → Fin 2, ∀ e ∈ ([(0, 1), (0, 2), (0, 5), (1, 4), (2, 3), (3, 5)] : List (Fin 6 × Fin 6)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p253 : ∃ f : Fin 5 → Fin 3, ∀ e ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p254 : ∃ f : Fin 5 → Fin 3, ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (1, 3), (1, 4), (2, 4), (3, 4)] : List (Fin 5 × Fin 5)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p255 : ¬ (∃ f : Fin 5 → Fin 5, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 2), (0, 3), (0, 4), (1, 4), (2, 0), (2, 4), (3, 0), (4, 0), (4, 1), (4, 2)] : List (Fin 5 × Fin 5))) = decide ((f u, f v) ∈ ([(0, 2), (0, 4), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (3, 1), (4, 0), (4, 1)] : List (Fin 5 × Fin 5)))) :=
  by decide +kernel
theorem p256 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.neg (.var 1)) (.und (.neg (.var 1)) (.var 0))) : Formel (Fin 2))) = [false, false, true, false] :=
  by decide +kernel
theorem p257 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.oder (.oder (.impl (.var 1) (.var 1)) (.oder (.var 1) (.var 0))) (.var 0)) : Formel (Fin 2))) = [true, true, true, true] :=
  by decide +kernel
theorem p258 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.impl (.var 1) (.neg (.und (.var 0) (.var 1)))) : Formel (Fin 2))) = [true, true, true, false] :=
  by decide +kernel
theorem p259 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.aequiv (.neg (.var 0)) (.und (.oder (.var 1) (.var 1)) (.neg (.var 0)))) : Formel (Fin 2))) = [false, true, true, true] :=
  by decide +kernel
theorem p260 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c ≠ 2) ∧ (c ≠ 0 → c = 2)) ↔ c = 1) :=
  by decide +kernel
theorem p261 : ∀ c : Fin 3, ((c ≠ 1 → c = 2) ∧ (c ≠ 0 → c ≠ 1)) ↔ c = 2 :=
  by decide +kernel
theorem p262 : ∀ c : Fin 3, ((c ≠ 2 → c ≠ 0) ∧ (c ≠ 1 → c ≠ 2)) ↔ c = 1 :=
  by decide +kernel
theorem p263 : ∀ c : Fin 3, ((c ≠ 0 → c = 1) ∧ (c ≠ 1 → c ≠ 0)) ↔ c = 1 :=
  by decide +kernel
theorem p264 : ∀ c : Fin 3, ((c ≠ 2 → c ≠ 0) ∧ (c ≠ 0 → c ≠ 2)) ↔ c = 1 :=
  by decide +kernel
theorem p265 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c = 2) ∧ (c ≠ 2 → c ≠ 1)) ↔ c = 0) :=
  by decide +kernel
theorem p266 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c ≠ 2) ∧ (c ≠ 2 → c ≠ 1)) ↔ c = 1) :=
  by decide +kernel
theorem p267 : ∀ B : Fin 3 → Bool, wert B ((.und (.und (.var 0) (.neg (.var 1))) (.oder (.var 0) (.var 2))) : Formel (Fin 3)) = wert B ((.und (.und (.var 0) (.neg (.var 1))) (.oder (.var 0) (.var 2))) : Formel (Fin 3)) :=
  by decide +kernel
theorem p268 : ¬ ∀ P Q : Fin 2 → Bool, (((∃ x, (P x = true)) ∧ (∃ x, (Q x = true))) ↔ (∃ x, (P x = true) ∧ (Q x = true))) :=
  by decide +kernel
theorem p269 : ((Finset.Icc 1 30).filter (fun x => ((2 ∣ x) ∧ (2 ∣ x)))).card = 15 :=
  by decide +kernel
theorem p270 : ((Finset.Icc 1 36).filter (fun x => (4 ∣ x))).card = 9 :=
  by decide +kernel
theorem p271 : (Finset.powersetCard 2 (Finset.range 7)).card = 21 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p272 : ((Finset.Icc 1 30).filter (fun x => 3 ∣ x ∨ 5 ∣ x)).card = 14 :=
  by decide +kernel
theorem p273 : ((Finset.Icc 1 8).image (fun x => (Finset.Icc 1 8).filter (fun y => y % 5 = x % 5))).card = 5 :=
  by decide +kernel
theorem p274 : ((Finset.Icc 1 14).image (fun x => (Finset.Icc 1 14).filter (fun y => y % 2 = x % 2))).card = 2 :=
  by decide +kernel
theorem p275 : ((Finset.Icc 1 4 ×ˢ Finset.Icc 1 4).filter (fun p => (2 ∣ (p.1 + p.2)))).card = 8 :=
  by decide +kernel
theorem p276 : Function.Surjective (fun x : ℝ => 2 * x) :=
  fun y => ⟨y / 2, by simp only; ring⟩
theorem p277 : ¬ (∀ a b : ℤ, 1 ≤ a → 1 ≤ b → (a * b ≠ a * b)) :=
  fun h => absurd (h 1 1 (by decide) (by decide)) (by decide)
theorem p278 : ¬ (∀ a b c d : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → (a + b ≤ c + d) → (c + d ≤ a + b)) :=
  fun h => absurd (h 1 1 1 2 (by decide) (by decide) (by decide) (by decide)) (by decide)
theorem p279 : ¬ (klasse (kongruent 5) 8 = {y | ∃ i : ℤ, 1 ≤ i ∧ y = 3 * i}) :=
  klasse_vielfache_nicht (by decide) (by decide)
theorem p280 : ¬ (klasse (kongruent 6) 8 = {y | ∃ i : ℤ, y = 3 + 6 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p281 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 5, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p282 : {x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ x = 5 * y} = {x : ℕ | 1 ≤ x ∧ 5 ∣ x} :=
  by
  ext x; constructor
  · rintro ⟨h, y, _, rfl⟩; exact ⟨h, Dvd.intro _ rfl⟩
  · rintro ⟨h, y, rfl⟩; exact ⟨h, y, by omega, rfl⟩
theorem p283 : ¬ (Aequivalent ((.neg (.neg (.oder (.var 0) (.var 1)))) : Formel (Fin 2)) ((.oder (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p284 : 2 ^ 5 > 5 ^ 2 :=
  by decide
theorem p285 : 2 ^ 19 > 19 ^ 2 :=
  by decide
theorem p286 : 2 ^ 33 > 33 ^ 2 :=
  by decide
theorem p287 : 2 ^ 47 > 47 ^ 2 :=
  by decide
theorem p288 : 2 ^ 61 > 61 ^ 2 :=
  by decide
theorem p289 : 2 ^ 75 > 75 ^ 2 :=
  by decide
theorem p290 : 2 ^ 89 > 89 ^ 2 :=
  by decide
theorem p291 : ¬ ∀ n : ℤ, 1 ≤ n → (5 : ℤ) ∣ n ^ 2 + n :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p292 : ¬ ∀ n : ℤ, 1 ≤ n → (8 : ℤ) ∣ n * (n + 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p293 : ¬ Sicher 12 2 12 :=
  sicher_nicht (fun x => ⟨x.1 % 12, Nat.mod_lt _ (by decide)⟩) (by decide +kernel)
theorem p294 : ¬ Sicher 3 2 3 :=
  sicher_nicht (fun x => ⟨x.1 % 3, Nat.mod_lt _ (by decide)⟩) (by decide +kernel)
theorem p295 : rekursion 1 1 (3) 2 = 7 :=
  by decide +kernel
theorem p296 : rekursion 2 2 (1) 3 = 23 :=
  by decide +kernel
theorem p297 : rekursion 1 1 (3) 3 = 10 :=
  by decide +kernel
theorem p298 : rekursion 0 2 (2) 3 = 14 :=
  by decide +kernel
theorem p299 : rekursion 3 2 (0) 2 = 12 :=
  by decide +kernel
theorem p300 : ∀ x ∈ Finset.Ico (0 : ℤ) 5, ∀ y ∈ Finset.Ico (0 : ℤ) 5, ∀ z ∈ Finset.Ico (0 : ℤ) 5, (fun a b : ℤ => (a + b + 1) % 5) ((fun a b : ℤ => (a + b + 1) % 5) x y) z = (fun a b : ℤ => (a + b + 1) % 5) x ((fun a b : ℤ => (a + b + 1) % 5) y z) :=
  by decide +kernel
theorem p301 : ∀ x ∈ Finset.Ico (0 : ℤ) 4, ∀ y ∈ Finset.Ico (0 : ℤ) 4, ∀ z ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => (a * b) % 4) ((fun a b : ℤ => (a * b) % 4) x y) z = (fun a b : ℤ => (a * b) % 4) x ((fun a b : ℤ => (a * b) % 4) y z) :=
  by decide +kernel
theorem p302 : 3 ∈ Finset.Ico (0 : ℤ) 4 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 4, (∀ x ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => min a b) x y = x ∧ (fun a b : ℤ => min a b) y x = x) ↔ y = 3 :=
  by decide +kernel
theorem p303 : 2 ∈ Finset.Ico (0 : ℤ) 6 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 6, (∀ x ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (a + b + 4) % 6) x y = x ∧ (fun a b : ℤ => (a + b + 4) % 6) y x = x) ↔ y = 2 :=
  by decide +kernel
theorem p304 : 2 ∈ Finset.Ico (0 : ℤ) 9 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 9, (∀ x ∈ Finset.Ico (0 : ℤ) 9, (fun a b : ℤ => (a + b + 7) % 9) x y = x ∧ (fun a b : ℤ => (a + b + 7) % 9) y x = x) ↔ y = 2 :=
  by decide +kernel
theorem p305 : ¬ (IstGruppe (Zn 15 \ {0}) (mulMod 15)) :=
  zn_ohne_null_nicht (a := 3) (b := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem p306 : ¬ (IstGruppe (Zn 10) (mulMod 10)) :=
  zn_mal_nicht (by decide)
theorem p307 : 3 ^ 2 % 5 = 4 :=
  by decide +kernel
theorem p308 : 4 ^ 4 % 10 = 6 :=
  by decide +kernel
theorem p309 : (K 8).E.card = 28 :=
  (K_kanten 8 (by decide)).trans (by decide +kernel)
theorem p310 : ¬ (ZnSternFin 14 = ({3, 4, 5, 6, 8, 9, 10, 11, 12, 13} : Finset ℕ)) :=
  by decide +kernel
theorem p311 : 5 ∈ ZnSternFin 9 ∧ ∀ y ∈ ZnSternFin 9, (mulMod 9 2 y = 1) ↔ y = 5 :=
  by decide +kernel
theorem p312 : ((({3, 4, 5, 6} : Finset ℕ) ×ˢ ({3, 4, 5, 6} : Finset ℕ)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 ≠ 1)).card = 2 :=
  by decide +kernel
theorem p313 : ¬ (Aequivalent ((.aequiv (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.impl (.var 1) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p314 : ¬ (Aequivalent ((.und (.var 1) (.var 0)) : Formel (Fin 2)) ((.und (.neg (.var 1)) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p315 : ¬ (Aequivalent ((.impl (.und (.var 1) (.var 2)) (.var 0)) : Formel (Fin 3)) ((.impl (.impl (.var 1) (.var 2)) (.var 0)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p316 : Aequivalent ((.und (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) ((.und (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p317 : ¬ (Aequivalent ((.aequiv (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2)) ((.aequiv (.var 1) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p318 : ¬ (Aequivalent ((.aequiv (.und (.var 0) (.var 2)) (.neg (.var 1))) : Formel (Fin 3)) ((.impl (.und (.neg (.var 0)) (.neg (.var 2))) (.var 1)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p319 : ¬ (Aequivalent ((.oder (.var 1) (.var 0)) : Formel (Fin 2)) ((.aequiv (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p320 : ¬ (Aequivalent ((.impl (.var 0) (.neg (.var 1))) : Formel (Fin 2)) ((.impl (.neg (.var 1)) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p321 : Aequivalent ((.aequiv (.und (.var 0) (.var 2)) (.var 1)) : Formel (Fin 3)) ((.aequiv (.und (.var 0) (.var 2)) (.var 1)) : Formel (Fin 3)) :=
  by decide +kernel
theorem p322 : ¬ (Aequivalent ((.oder (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2)) ((.und (.neg (.var 1)) (.var 0)) : Formel (Fin 2))) :=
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
