import PruefVorspann
set_option maxRecDepth 100000
set_option linter.all false
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel DiskreteStrukturen.Relationen DiskreteStrukturen.Beweise
open DiskreteStrukturen.Algebra DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph Pruef
theorem p0 : wert ![true, true] ((.aequiv (.var 0) (.aequiv (.var 1) (.neg (.var 0)))) : Formel (Fin 2)) = false :=
  by decide +kernel
theorem p1 : wert ![false, true, false] ((.aequiv (.und (.var 1) (.neg (.var 2))) (.impl (.var 2) (.var 0))) : Formel (Fin 3)) = true :=
  by decide +kernel
theorem p2 : ∀ B : Fin 2 → Bool, wert B ((.aequiv (.oder (.neg (.var 1)) (.neg (.var 1))) (.impl (.var 0) (.var 1))) : Formel (Fin 2)) = false ↔ B ∈ ({![false, true], ![true, false], ![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p3 : ∀ B : Fin 3 → Bool, wert B ((.aequiv (.var 2) (.oder (.var 1) (.var 0))) : Formel (Fin 3)) = true ↔ B ∈ ({![false, false, false], ![false, true, true], ![true, false, true], ![true, true, true]} : Finset (Fin 3 → Bool)) :=
  by decide +kernel
theorem p4 : wert ![false, false] ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p5 : (∃ x ∈ ({2, 3, 8} : Finset ℕ), (x > 7)) :=
  by decide +kernel
theorem p6 : Fintype.card (Belegung (Fin 5)) = 32 :=
  (Fintype.card_fun).trans (by decide +kernel)
theorem p7 : modelle ((.aequiv (.und (.var 2) (.neg (.var 1))) (.impl (.var 0) (.var 0))) : Formel (Fin 3)) = 2 :=
  by decide +kernel
theorem p8 : Aequivalent ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.impl (.neg (.var 1)) (.neg (.neg (.var 0)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p9 : Aequivalent ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.und (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p10 : ¬ (Aequivalent ((.neg (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.oder (.oder (.var 1) (.neg (.var 1))) (.oder (.var 0) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p11 : Aequivalent ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.oder (.neg (.neg (.var 0))) (.var 1)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p12 : ¬ (Vollstaendig ∅ ∅ {jUnd, jAequiv}) :=
  nicht_voll_wahr (by simp) (by simp) (by simp [jNicht, jUnd, jOder, jImpl, jAequiv, jNand, jNor, semNeg, semUnd, semOder, semImpl, semAequiv])
theorem p13 : ¬ (¬ (Vollstaendig ∅ {jNicht} {jOder})) :=
  not_not_intro voll_nicht_oder
theorem p14 : ¬ (Aequivalent ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) ((.neg (.und (.var 0) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p15 : Erfuellbar ((.oder (.var 1) (.oder (.und (.neg (.var 1)) (.var 0)) (.und (.var 1) (.var 0)))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.oder (.var 1) (.oder (.und (.neg (.var 1)) (.var 0)) (.und (.var 1) (.var 0)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p16 : ¬ (Tautologie ((.und (.oder (.neg (.var 0)) (.und (.neg (.var 1)) (.neg (.var 0)))) (.und (.und (.neg (.var 1)) (.neg (.var 0))) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p17 : ¬ (¬ Erfuellbar ((.oder (.oder (.var 1) (.impl (.var 0) (.var 1))) (.und (.var 0) (.impl (.neg (.var 0)) (.neg (.var 1))))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p18 : ¬ (Erfuellbar ((.und (.und (.neg (.var 0)) (.var 0)) (.oder (.aequiv (.var 1) (.var 1)) (.neg (.var 0)))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.und (.und (.neg (.var 0)) (.var 0)) (.oder (.aequiv (.var 1) (.var 1)) (.neg (.var 0)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p19 : ¬ (Tautologie ((.impl (.und (.impl (.var 0) (.var 1)) (.var 1)) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p20 : (∃ x ∈ ({0, 1, 2, 3, 4} : Finset ℕ), (∀ y ∈ ({0, 1, 2, 3, 4} : Finset ℕ), ((x + y) ≥ 3))) :=
  by decide +kernel
theorem p21 : ¬ ((∀ x ≥ 1, (2 ∣ x) ∧ (¬ 2 ∣ x))) :=
  fun h => absurd (h 1 (by decide)).1 (by decide)
theorem p22 : ¬ ∀ P : Fin 2 → Fin 2 → Bool, ((¬ (∀ x, ∃ y, (P x y = true))) ↔ (∀ x, ∃ y, ¬ (P x y = true))) :=
  by decide +kernel
theorem p23 : ((Finset.Icc 1 24).filter (fun x => (2 ∣ x))).card = 12 :=
  by decide +kernel
theorem p24 : ((Finset.Icc 1 24).filter (fun x => (¬ (4 ∣ x)))).card = 18 :=
  by decide +kernel
theorem p25 : ({1} : Finset ℕ) ⊆ ({1, 2, 3, 4, 9} : Finset ℕ) :=
  by decide +kernel
theorem p26 : ({.inl 1, .inr ({.inl 1} : Finset (ℕ ⊕ Finset ℕ)), .inr ({.inl 1, .inr ({1} : Finset ℕ)} : Finset (ℕ ⊕ Finset ℕ))} : Finset (ℕ ⊕ Finset (ℕ ⊕ Finset ℕ))).card = 3 :=
  by first | decide +kernel | simp [Finset.pair_comm]
theorem p27 : ({1, 3, 6, 8, 9} : Finset ℕ) ∪ ({3, 4, 5, 6, 9} : Finset ℕ) = ({1, 3, 4, 5, 6, 8, 9} : Finset ℕ) :=
  by decide +kernel
theorem p28 : ¬ (({1, 2, 4, 7, 8} : Finset ℕ) ∩ ({3, 4, 6, 9} : Finset ℕ) = ({1, 2, 3, 4, 6, 7, 8, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p29 : ({3, 6} : Finset ℕ) ∩ ({1, 3, 4, 7, 8} : Finset ℕ) = ({3} : Finset ℕ) :=
  by decide +kernel
theorem p30 : ¬ (({2, 5, 6, 7, 8} : Finset ℕ) ∪ ({2, 5, 6, 8, 9} : Finset ℕ) = ({2, 5, 6, 8} : Finset ℕ)) :=
  by decide +kernel
theorem p31 : ({4, 7, 9} : Finset ℕ) ∪ ({5, 7, 8} : Finset ℕ) = ({4, 5, 7, 8, 9} : Finset ℕ) :=
  by decide +kernel
theorem p32 : 1 ∈ ({1} : Finset ℕ) :=
  by decide +kernel
theorem p33 : 4 ∈ ({4, 9} : Finset ℕ) :=
  by decide +kernel
theorem p34 : ({1, 2, 5, 8} : Finset ℕ) ∩ ({2, 3, 4, 5, 7, 9} : Finset ℕ) = ({2, 5} : Finset ℕ) :=
  by decide +kernel
theorem p35 : ((({3, 7, 8} : Finset ℕ) ∩ ({2, 4, 7} : Finset ℕ)) ∪ ({1, 3, 4, 5, 7, 9} : Finset ℕ)).card = 6 :=
  by decide +kernel
theorem p36 : ((({2, 5, 8} : Finset ℕ) ∩ ({3, 4, 5, 7, 8, 9} : Finset ℕ)) ∪ ({1, 2, 7, 9} : Finset ℕ)).card = 6 :=
  by decide +kernel
theorem p37 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (A ⊆ B ↔ (x ∈ A ∧ x ∈ B)) :=
  by decide +kernel
theorem p38 : ∀ (α : Type) (A B : Set α) (x : α), (x ∈ A ∩ B ↔ (x ∈ A ∧ x ∈ B)) :=
  fun α A B x => by first | exact Iff.rfl | exact Set.ext_iff
theorem p39 : (({2, 5, 7, 8} : Finset ℕ) ×ˢ ({2, 5, 7, 8} : Finset ℕ)).card = 16 :=
  by decide +kernel
theorem p40 : (({4, 5} : Finset ℕ) ×ˢ ({5, 8} : Finset ℕ)).card = 4 :=
  by decide +kernel
theorem p41 : ¬ ((198, 1) ∈ ({1, 3} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ)) :=
  by decide +kernel
theorem p42 : ¬ ((200, 1) ∈ ({1, 2} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p43 : (3, 200) ∈ ({3, 4} : Finset ℕ) ×ˢ ({197, 200} : Finset ℕ) :=
  by decide +kernel
theorem p44 : ¬ ((200, 4) ∈ ({1, 4} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p45 : (3, 199) ∈ ({3, 4} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ) :=
  by decide +kernel
theorem p46 : ∀ A : Finset ℕ, A.card = 1 → A.powerset.powerset.card = 4 :=
  by intro A ha; rw [Finset.card_powerset, Finset.card_powerset, ha]; norm_num
theorem p47 : ∀ A : Finset ℕ, A.card = 0 → A.powerset.powerset.card = 2 :=
  by intro A ha; rw [Finset.card_powerset, Finset.card_powerset, ha]; norm_num
theorem p48 : (((Finset.range 8).filter (fun m => m.testBit 0)) ∩ ((Finset.range 8).filter (fun m => m.testBit 2))) = ({5, 7} : Finset ℕ) :=
  by decide +kernel
theorem p49 : ¬ (((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 1)) \ ((Finset.range 8).filter (fun m => m.testBit 2)))) = ({0, 2, 3, 4, 6, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p50 : ¬ (((Finset.range 4) \ (((Finset.range 4).filter (fun m => m.testBit 1)) ∩ ((Finset.range 4).filter (fun m => m.testBit 0)))) = ({1} : Finset ℕ)) :=
  by decide +kernel
theorem p51 : (((Finset.range 4).filter (fun m => m.testBit 1)) ∩ ((Finset.range 4).filter (fun m => m.testBit 0))) = ({3} : Finset ℕ) :=
  by decide +kernel
theorem p52 : (((Finset.range 8).filter (fun m => m.testBit 0)) ∩ ((Finset.range 8).filter (fun m => m.testBit 1))) = ({3, 7} : Finset ℕ) :=
  by decide +kernel
theorem p53 : ¬ ((((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 0))) \ (((Finset.range 8).filter (fun m => m.testBit 2)) ∪ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({0, 2, 4, 5, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p54 : ((((Finset.range 8).filter (fun m => m.testBit 1)) ∩ ((Finset.range 8).filter (fun m => m.testBit 2))) ∪ ((Finset.range 8).filter (fun m => m.testBit 0))) = ({1, 3, 5, 6, 7} : Finset ℕ) :=
  by decide +kernel
theorem p55 : (Finset.powersetCard 4 (Finset.range 8)).card = 70 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p56 : ∀ A B : Finset ℕ, A.card = 8 → B.card = 7 → (A ∩ B).card = 2 → (A ∪ B).card = 13 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p57 : ∀ A B : Finset ℕ, A.card = 10 → B.card = 8 → (A ∩ B).card = 2 → (A ∪ B).card = 16 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p58 : ∀ A B : Finset ℕ, A.card = 9 → B.card = 6 → (A ∩ B).card = 1 → (A ∪ B).card = 14 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p59 : ¬ (∀ A B C : Finset ℕ, ((A ∪ B ∪ C).card : ℤ) = A.card + B.card + C.card + (0) * ((A ∩ B).card + (A ∩ C).card + (B ∩ C).card) + (-1) * (A ∩ B ∩ C).card) :=
  fun h => absurd (h {0} {0} {0}) (by decide)
theorem p60 : ¬ (∀ s ∈ ([1] : List ℤ), (-1 : ℤ) ^ (({0, 1} : Finset (Fin 3)).card + 1) = s) :=
  by decide +kernel
theorem p61 : ∃ A B : Finset ℕ, A.card = 12 ∧ B.card = 11 ∧ (A ∩ B).card = 5 :=
  ⟨Finset.range 12, Finset.Ico 7 18, by decide +kernel⟩
theorem p62 : ∃ A B : Finset ℕ, A.card = 9 ∧ B.card = 9 ∧ (A ∩ B).card = 2 :=
  ⟨Finset.range 9, Finset.Ico 7 16, by decide +kernel⟩
theorem p63 : ∃ A B : Finset ℕ, A.card = 5 ∧ B.card = 7 ∧ (A ∩ B).card = 1 :=
  ⟨Finset.range 5, Finset.Ico 4 11, by decide +kernel⟩
theorem p64 : reflexiv (({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) :=
  (reflexiv_coe _).2 (by decide +kernel)
theorem p65 : ¬ (symmetrisch (({(0, 0), (0, 2), (1, 1), (1, 2), (2, 0)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3))) :=
  fun h => absurd ((symmetrisch_coe _).1 h) (by decide +kernel)
theorem p66 : ((Finset.Icc 1 8).image (fun x => (Finset.Icc 1 8).filter (fun y => y % 4 = x % 4))).card = 4 :=
  by decide +kernel
theorem p67 : ((Finset.Icc 1 7 ×ˢ Finset.Icc 1 7).filter (fun p => (p.1 ∣ p.2))).card = 16 :=
  by decide +kernel
theorem p68 : ¬ (surjektiv (![1, 0, 1] : Fin 3 → Fin 4)) :=
  by decide +kernel
theorem p69 : Function.Injective (fun x : ℤ => 2 * x) :=
  fun a b h => by simp only at h; omega
theorem p70 : abzaehlbar ℚ :=
  Or.inr rat_gleichmaechtig_nat
theorem p71 : ¬ (komp (({(1000, 2), (1000, 3), (1001, 1), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1006), (3, 1004), (3, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1001, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p72 : ¬ (komp (({(1000, 3), (1000, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (2, 1003), (4, 1003), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1004), (1002, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p73 : ¬ (komp (({(1000, 2), (1001, 1), (1001, 3), (1001, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1003), (4, 1006), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1001, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p74 : ¬ (komp (({(1000, 3), (1000, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (2, 1006), (3, 1003), (4, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1006), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p75 : ¬ (komp (({(1000, 2), (1001, 1), (1001, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (2, 1004), (2, 1005), (2, 1006), (5, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1000, 1005), (1000, 1006), (1001, 1003), (1002, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p76 : (1002, 1003) ∈ komp (({(1000, 4), (1002, 1), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1003), (2, 1005), (4, 1005), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p77 : (1001, 1005) ∈ komp (({(1000, 2), (1001, 3), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1004), (3, 1005), (4, 1004), (4, 1005), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p78 : (komp (({(1000, 2), (1001, 1), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1003), (1, 1004), (1, 1006), (2, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 4 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p79 : ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → (a + 2 * b = a + 2 * b) :=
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
theorem p80 : ¬ (((4 : ℤ) * (5 : ℤ) = (5 : ℤ) * (5 : ℤ))) :=
  by decide +kernel
theorem p81 : ¬ (((3 : ℤ) + (6 : ℤ) = (3 : ℤ) + (7 : ℤ))) :=
  by decide +kernel
theorem p82 : ¬ (((5 : ℤ) * (2 : ℤ) = (5 : ℤ) * (6 : ℤ))) :=
  by decide +kernel
theorem p83 : ((4 : ℤ) - (5 : ℤ) = (6 : ℤ) - (7 : ℤ)) :=
  by decide +kernel
theorem p84 : ¬ (((2 : ℤ) + (4 : ℤ) = (4 : ℤ) + (3 : ℤ))) :=
  by decide +kernel
theorem p85 : ¬ ((max (6 : ℤ) (4 : ℤ) = max (7 : ℤ) (6 : ℤ))) :=
  by decide +kernel
theorem p86 : ¬ (umkehr (({(1, 2), (3, 1), (3, 2), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (1, 4), (3, 1), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p87 : ¬ (umkehr (({(1007, 1008), (1009, 1010), (1011, 1012)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1007, 1008), (1009, 1010), (1011, 1012)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p88 : ¬ (umkehr (({(3, 4), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(3, 4), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p89 : ¬ (umkehr (({(1007, 1008), (1009, 1016), (1011, 1012)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1007, 1008), (1009, 1016), (1011, 1012)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p90 : ¬ (umkehr (({(1, 3), (2, 3), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (2, 3), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p91 : (5, 2) ∈ umkehr (({(2, 1), (2, 5), (3, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p92 : (5, 1) ∈ umkehr (({(1, 5), (2, 3), (2, 4), (2, 5)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p93 : komp (({(2, 2), (2, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (2, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (2, 3), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p94 : ¬ (komp (({(1, 4), (2, 4), (3, 3), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 4), (2, 4), (3, 3), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (2, 4), (3, 3), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p95 : ¬ (komp (({(1, 2), (2, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 2), (2, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (2, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p96 : ¬ (komp (({(3, 3), (3, 4), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(3, 3), (3, 4), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (3, 2), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p97 : ¬ (komp (({(1, 1), (1, 3), (2, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (1, 3), (2, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (3, 1), (4, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p98 : ¬ ((1002, 2) ∈ ({(1000, 4), (1001, 2), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (2, 1004) ∈ ({(1, 1003), (1, 1004), (5, 1003), (5, 1004)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p99 : ¬ ((1000, 3) ∈ ({(1000, 1), (1000, 4), (1002, 1), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (3, 1006) ∈ ({(0, 1004), (1, 1003), (1, 1006), (4, 1005), (5, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p100 : (1000, 2) ∈ ({(1000, 2), (1000, 3), (1002, 2)} : Finset (ℕ × ℕ)) ∧ (2, 1006) ∈ ({(1, 1006), (2, 1003), (2, 1006), (4, 1003), (5, 1005)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p101 : ¬ ((1001, 5) ∈ ({(1001, 2), (1001, 4), (1002, 1), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (5, 1005) ∈ ({(0, 1006), (1, 1004), (3, 1006), (4, 1005), (5, 1005)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p102 : ¬ ((1001, 2) ∈ ({(1000, 4), (1001, 1), (1001, 4), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (2, 1003) ∈ ({(0, 1004), (2, 1003), (3, 1004), (3, 1006), (4, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p103 : ¬ ((1002, 5) ∈ ({(1001, 2), (1001, 4), (1002, 4)} : Finset (ℕ × ℕ)) ∧ (5, 1006) ∈ ({(1, 1005), (2, 1005), (2, 1006), (4, 1006), (5, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p104 : (39 : ℤ) % 5 = 4 :=
  by decide +kernel
theorem p105 : (60 : ℤ) % 8 = 4 :=
  by decide +kernel
theorem p106 : ¬ ((-7 : ℤ) % 8 = 5) :=
  by decide +kernel
theorem p107 : ¬ ((51 : ℤ) % 2 = 2) :=
  by decide +kernel
theorem p108 : (-14 : ℤ) % 6 = 4 :=
  by decide +kernel
theorem p109 : ¬ (klasse (kongruent 5) (30) = klasse (kongruent 5) (43)) :=
  fun h => absurd ((klassen_gleich _ _ _).1 h) (by decide +kernel)
theorem p110 : ¬ (klasse (kongruent 3) (32) = klasse (kongruent 3) (40)) :=
  fun h => absurd ((klassen_gleich _ _ _).1 h) (by decide +kernel)
theorem p111 : ¬ (klasse (kongruent 6) 7 = {y | ∃ i : ℤ, y = 3 + 6 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p112 : ¬ (klasse (kongruent 3) 5 = {y | ∃ i : ℤ, y = 0 + 3 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p113 : ¬ (klasse (kongruent 4) 6 = {y | ∃ i : ℤ, 1 ≤ i ∧ y = 2 * i}) :=
  klasse_vielfache_nicht (by decide) (by decide)
theorem p114 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(1, 3), (1, 5), (2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(1, 3), (1, 5), (2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ)))))).card = 2) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(1, 3), (1, 5), (2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(1, 3), (1, 5), (2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(1, 3), (1, 5), (2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(1, 3), (1, 5), (2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(1, 3), (1, 5), (2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(1, 3), (1, 5), (2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p115 : ¬ (surjektiv (![2, 3, 1, 4] : Fin 4 → Fin 5)) :=
  by decide +kernel
theorem p116 : injektiv (![0, 3, 1, 2] : Fin 4 → Fin 4) :=
  by decide +kernel
theorem p117 : ¬ ({x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ y = 2 * x} = {x : ℕ | 1 ≤ x ∧ 2 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 2, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p118 : ¬ ({x : ℕ | 1 ≤ x ∧ 1 ≤ x ^ 2} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 2
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 18, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p119 : {x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ x = 8 * y} = {x : ℕ | 1 ≤ x ∧ 8 ∣ x} :=
  by
  ext x; constructor
  · rintro ⟨h, y, _, rfl⟩; exact ⟨h, Dvd.intro _ rfl⟩
  · rintro ⟨h, y, rfl⟩; exact ⟨h, y, by omega, rfl⟩
theorem p120 : ¬ (Aequivalent ((.und (.oder (.var 0) (.var 1)) (.oder (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.oder (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p121 : (fun k : ℕ => k + 5) 10 = 15 :=
  by decide +kernel
theorem p122 : (fun k : ℕ => k + 6) 8 = 14 :=
  by decide +kernel
theorem p123 : Nat.Prime (1 ^ 2 + 1 + 41) :=
  by norm_num
theorem p124 : Nat.Prime (15 ^ 2 + 15 + 41) :=
  by norm_num
theorem p125 : Nat.Prime (29 ^ 2 + 29 + 41) :=
  by norm_num
theorem p126 : Nat.Prime (43 ^ 2 + 43 + 41) :=
  by norm_num
theorem p127 : Nat.Prime (57 ^ 2 + 57 + 41) :=
  by norm_num
theorem p128 : Nat.Prime (71 ^ 2 + 71 + 41) :=
  by norm_num
theorem p129 : Nat.Prime (85 ^ 2 + 85 + 41) :=
  by norm_num
theorem p130 : Nat.Prime (99 ^ 2 + 99 + 41) :=
  by norm_num
theorem p131 : ¬ (Nat.factorial 13 < 3 ^ 13) :=
  by decide
theorem p132 : ¬ (Nat.factorial 27 < 3 ^ 27) :=
  by decide
theorem p133 : ¬ (Nat.factorial 41 < 3 ^ 41) :=
  by decide
theorem p134 : ¬ (Nat.factorial 55 < 3 ^ 55) :=
  by decide
theorem p135 : ¬ (Nat.factorial 69 < 3 ^ 69) :=
  by decide
theorem p136 : ¬ (Nat.factorial 83 < 3 ^ 83) :=
  by decide
theorem p137 : ¬ (Nat.factorial 97 < 3 ^ 97) :=
  by decide
theorem p138 : (10 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p139 : (24 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p140 : (38 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p141 : (52 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p142 : (66 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p143 : (80 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p144 : (94 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p145 : ¬ Nat.Prime (2 ^ 7 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p146 : ¬ Nat.Prime (2 ^ 21 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p147 : ¬ Nat.Prime (2 ^ 35 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p148 : ¬ Nat.Prime (2 ^ 49 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p149 : ¬ Nat.Prime (2 ^ 63 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p150 : ¬ Nat.Prime (2 ^ 77 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p151 : ¬ Nat.Prime (2 ^ 91 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p152 : Nat.Prime (4 ^ 2 - 4 + 11) :=
  by norm_num
theorem p153 : Nat.Prime (18 ^ 2 - 18 + 11) :=
  by norm_num
theorem p154 : ¬ Nat.Prime (32 ^ 2 - 32 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p155 : Nat.Prime (46 ^ 2 - 46 + 11) :=
  by norm_num
theorem p156 : ¬ Nat.Prime (60 ^ 2 - 60 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 53 (by norm_num); norm_num at this
theorem p157 : Nat.Prime (74 ^ 2 - 74 + 11) :=
  by norm_num
theorem p158 : ¬ Nat.Prime (88 ^ 2 - 88 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p159 : (euklidZeile 84 66 0).1 % (euklidZeile 84 66 0).2 = 18 :=
  by decide +kernel
theorem p160 : (euklidZeile 70 25 1).1 % (euklidZeile 70 25 1).2 = 5 :=
  by decide +kernel
theorem p161 : (euklidZeile 138 78 2).1 / (euklidZeile 138 78 2).2 = 3 :=
  by decide +kernel
theorem p162 : Nat.gcd 154 84 = 14 :=
  by decide +kernel
theorem p163 : Nat.gcd 175 77 = 7 :=
  by decide +kernel
theorem p164 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (3 : ℕ) = y} = (({1, 2} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p165 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({0, 1, 2, 3, 4, 5, 7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p166 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({1} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p167 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (5 : ℕ) = y} = (({2, 3, 4} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p168 : ¬ ∀ n : ℤ, 1 ≤ n → (4 : ℤ) ∣ n * (n + 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p169 : ¬ Sicher 2 4 6 :=
  sicher_nicht (fun x => ⟨x.1 % 2, Nat.mod_lt _ (by decide)⟩) (by decide +kernel)
theorem p170 : ¬ (∀ n ≥ 1, summe (fun i => 2 * i - 1) n = n * (n + 1) / 2) :=
  fun h => absurd (h 2 (by decide)) (by decide)
theorem p171 : ¬ (∀ n ≥ 1, summe (fun i => 2 * i) n = n ^ 2 + 1) :=
  fun h => absurd (h 2 (by decide)) (by decide)
theorem p172 : summe (fun i => i) 4 = 10 :=
  by decide +kernel
theorem p173 : rekursion 2 1 (0) 3 = 2 :=
  by decide +kernel
theorem p174 : fibAb 0 1 3 = 2 :=
  by decide +kernel
theorem p175 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 3, ∀ y ∈ Finset.Ico (0 : ℤ) 3, ∀ z ∈ Finset.Ico (0 : ℤ) 3, (fun a b : ℤ => (a - b) % 3) ((fun a b : ℤ => (a - b) % 3) x y) z = (fun a b : ℤ => (a - b) % 3) x ((fun a b : ℤ => (a - b) % 3) y z)) :=
  by decide +kernel
theorem p176 : 0 ∈ Finset.Ico (0 : ℤ) 6 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 6, (∀ x ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => max a b) x y = x ∧ (fun a b : ℤ => max a b) y x = x) ↔ y = 0 :=
  by decide +kernel
theorem p177 : 4 ∈ Finset.Ico 1 11 ∧ ∀ y ∈ Finset.Ico 1 11, (mulMod 11 3 y = 1 ∧ mulMod 11 y 3 = 1) ↔ y = 4 :=
  by decide +kernel
theorem p178 : 2 ∈ Finset.Ico 1 5 ∧ ∀ y ∈ Finset.Ico 1 5, (mulMod 5 3 y = 1 ∧ mulMod 5 y 3 = 1) ↔ y = 2 :=
  by decide +kernel
theorem p179 : OrdnungAdd 18 7 18 :=
  by decide +kernel
theorem p180 : IstGruppe (Zn 7) (addMod 7) :=
  (zn_add_gruppe 7 (by decide)).toIstGruppe
theorem p181 : IstKoerper (Zn 11) (addMod 11) (mulMod 11) 0 :=
  (zp_koerper_iff 11 (by decide)).2 (by norm_num)
theorem p182 : 8 ∈ Finset.range 13 ∧ ∀ y ∈ Finset.range 13, ((8 * y + 9) % 13 = 8) ↔ y = 8 :=
  by decide +kernel
theorem p183 : Nat.gcd 24 168 = 24 :=
  by decide +kernel
theorem p184 : Nat.gcd 45 6 = 3 :=
  by decide +kernel
theorem p185 : 4 ^ 2 % 7 = 2 :=
  by decide +kernel
theorem p186 : ¬ (IstGruppe (Set.univ : Set (Set ℕ)) (· ∩ ·)) :=
  fun h => absurd ((gruppe_iff _ _).1 h).2.2 (fun ⟨e, _, hn, hi⟩ => by
  have he := (hn Set.univ trivial).1
  obtain ⟨y, hy, h1, h2⟩ := hi ∅ trivial
  try simp only at he h1
  simp only [Set.inter_univ, Set.empty_inter] at he h1
  rw [he] at h1
  have h3 : (1 : ℕ) ∈ (Set.univ : Set ℕ) := trivial
  rw [← h1] at h3; exact h3)
theorem p187 : HatNeutrales (Set.univ : Set (Set ℕ)) (· ∪ ·) :=
  ⟨∅, trivial, fun x _ => ⟨Set.empty_union x, Set.union_empty x⟩⟩
theorem p188 : ¬ HatInverse (Set.univ : Set ℕ) (· + ·) :=
  fun ⟨e, _, hn, hi⟩ => by
  have he := (hn 0 trivial).1
  obtain ⟨y, hy, h1, h2⟩ := hi 1 trivial
  try simp only at he h1
  omega
theorem p189 : IstGruppe (Set.univ : Set ℤ) (fun a b => a + b + (3)) :=
  stern_gruppe (3)
theorem p190 : ¬ (∀ a b : ℝ, b ≠ 0 → (a + ((1 : ℝ) / 1) = a ∧ b * ((1 : ℝ) / 1) = b ∧ ((1 : ℝ) / 1) + a = a ∧ ((1 : ℝ) / 1) * b = b)) :=
  fun h => by have := h 1 1 one_ne_zero; norm_num at this
theorem p191 : (-1 : ℝ) + ((1 : ℝ) / 1) = 0 ∧ (4 : ℝ) * ((1 : ℝ) / 4) = 1 :=
  by norm_num
theorem p192 : (5 : ℝ) + ((-5 : ℝ) / 1) = 0 ∧ (4 : ℝ) * ((1 : ℝ) / 4) = 1 :=
  by norm_num
theorem p193 : ¬ ((2 : ℝ) + ((1 : ℝ) / 2) = 0 ∧ (3 : ℝ) * ((1 : ℝ) / 3) = 1) :=
  by norm_num
theorem p194 : ¬ ((∀ x, (fun x y => (![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → Fin 3) x y) 0 x = x ∧ (fun x y => (![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → Fin 3) x y) x 0 = x)) :=
  by decide +kernel
theorem p195 : ¬ ((∀ x, (fun x y => (![![0, 1, 2, 3], ![1, 3, 0, 2], ![2, 0, 3, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) 1 x = x ∧ (fun x y => (![![0, 1, 2, 3], ![1, 3, 0, 2], ![2, 0, 3, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) x 1 = x)) :=
  by decide +kernel
theorem p196 : ¬ ((∀ x, (fun x y => (![![1, 2, 3, 0], ![2, 3, 0, 1], ![3, 0, 1, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) 2 x = x ∧ (fun x y => (![![1, 2, 3, 0], ![2, 3, 0, 1], ![3, 0, 1, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) x 2 = x)) :=
  by decide +kernel
theorem p197 : (∀ x, (fun x y => (![![3, 2, 0, 1], ![2, 3, 1, 0], ![0, 1, 2, 3], ![1, 0, 3, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 2 x = x ∧ (fun x y => (![![3, 2, 0, 1], ![2, 3, 1, 0], ![0, 1, 2, 3], ![1, 0, 3, 2]] : Fin 4 → Fin 4 → Fin 4) x y) x 2 = x) :=
  by decide +kernel
theorem p198 : 1 ∈ ({1, 2, 4, 6} : Finset ℕ) :=
  by decide +kernel
theorem p199 : 4 ∈ ({4, 6} : Finset ℕ) :=
  by decide +kernel
theorem p200 : 2 ∈ ({2, 3, 4, 5} : Finset ℕ) :=
  by decide +kernel
theorem p201 : (gr 6 [(1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (3, 6), (4, 5)] (by decide)).grad 5 = 2 :=
  by decide +kernel
theorem p202 : (gr 4 [(1, 2), (1, 4), (2, 3)] (by decide)).grad 4 = 1 :=
  by decide +kernel
theorem p203 : ¬ ((.inr ({{1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 5}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 5}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p204 : ¬ ((.inl ({(1, 4), (2, 4), (3, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(2, 1), (2, 4), (3, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p205 : (.inl ({(2, 4), (2, 5), (3, 4), (3, 5), (4, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(2, 4), (2, 5), (3, 4), (3, 5), (4, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p206 : ¬ ((.inl ({(2, 1), (2, 3), (4, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(2, 1), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p207 : ¬ ((.inr ({{1, 2}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {2, 4}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p208 : (gr 5 [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {3, 4}, {3, 5}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p209 : ¬ ((gr 5 [(1, 2), (1, 4), (2, 5), (3, 4), (3, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 4}, {2, 4}, {3, 4}, {3, 5}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p210 : ¬ ((gr 5 [(1, 2), (1, 4), (2, 3), (2, 5), (3, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 4}, {1, 5}, {2, 3}, {2, 5}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p211 : ¬ ((gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4)] (by decide)).E = ({{1, 3}, {1, 5}, {2, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p212 : ¬ ((gr 4 [(1, 2), (1, 3), (1, 4), (2, 3)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 4}, {2, 3}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p213 : (gr 5 [(1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 5}, {2, 4}, {2, 5}, {3, 5}, {4, 5}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p214 : ({2, 3} : Finset ℕ) ∈ (gr 5 [(1, 2), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)] (by decide)).E :=
  by decide +kernel
theorem p215 : ∀ v ∈ (K 6).V, (K 6).grad v = 5 :=
  fun v hv => (grad_K 6 v (Finset.mem_range.mp hv)).trans (by decide +kernel)
theorem p216 : (gr 6 [(1, 2), (1, 6), (2, 3), (3, 4), (4, 5), (5, 6)] (by decide)).Bipartit :=
  bipartit_ja (fun v => decide (v ∈ ({2, 6, 4} : Finset ℕ))) (by decide +kernel)
theorem p217 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([4, 3, 3, 2, 2, 2] : List ℕ) : Multiset ℕ) → G.E.card = 8 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([4, 3, 3, 2, 2, 2] : List ℕ).sum = 16 := by decide
  omega
theorem p218 : (gr 7 [(1, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 4), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)] (by decide)).V.val.map (gr 7 [(1, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 4), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)] (by decide)).grad = (([5, 4, 4, 4, 4, 2, 1] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p219 : ¬ (ZnSternFin 15 = ({1, 2, 4, 7, 8, 11, 13} : Finset ℕ)) :=
  by decide +kernel
theorem p220 : ¬ (ZnSternFin 9 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ)) :=
  by decide +kernel
theorem p221 : 2 ∈ ZnSternFin 9 ∧ ∀ y ∈ ZnSternFin 9, (mulMod 9 5 y = 1) ↔ y = 2 :=
  by decide +kernel
theorem p222 : ((({2, 3, 4, 5} : Finset ℕ) ×ˢ ({2, 3, 4, 5} : Finset ℕ)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 = 1)).card = 5 :=
  by decide +kernel
theorem p223 : (HatOffenenEulerweg (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)) ∧ ¬ (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)).Eulersch := eulertour_nein _ 2 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)) := ⟨[4, 3, 1, 4, 2], 4, 2, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p224 : ¬ ((gr 5 [(1, 2), (1, 3), (2, 4), (3, 4), (4, 5)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 5 [(1, 2), (1, 3), (2, 4), (3, 4), (4, 5)] (by decide)).Eulersch := eulertour_nein _ 4 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 5 [(1, 2), (1, 3), (2, 4), (3, 4), (4, 5)] (by decide)) := ⟨[5, 4, 3, 1, 2, 4], 5, 4, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p225 : ¬ ((¬ (gr 4 [(1, 3), (1, 4), (2, 3), (3, 4)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 4 [(1, 3), (1, 4), (2, 3), (3, 4)] (by decide)))) :=
  by
  have t : ¬ (gr 4 [(1, 3), (1, 4), (2, 3), (3, 4)] (by decide)).Eulersch := eulertour_nein _ 2 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 4 [(1, 3), (1, 4), (2, 3), (3, 4)] (by decide)) := ⟨[3, 4, 1, 3, 2], 3, 2, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p226 : (HatOffenenEulerweg (gr 6 [(1, 2), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6)] (by decide)) ∧ ¬ (gr 6 [(1, 2), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 6 [(1, 2), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 6 [(1, 2), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6)] (by decide)) := ⟨[2, 5, 6, 1, 4, 3, 2, 1], 2, 1, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p227 : ¬ ((HatOffenenEulerweg (gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)] (by decide)) ∧ ¬ (gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)] (by decide)).Eulersch)) :=
  by
  have t : ¬ (gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)] (by decide)).Eulersch := eulertour_nein _ 2 (by decide +kernel)
  have o : ¬ HatOffenenEulerweg (gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)] (by decide)) := offen_nein_drei _ 2 4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  tauto
theorem p228 : (gr 4 [(1, 2), (1, 3), (1, 4)] (by decide)).Bipartit :=
  bipartit_ja (fun v => decide (v ∈ ({2, 3, 4} : Finset ℕ))) (by decide +kernel)
theorem p229 : (gr 5 [(1, 2), (1, 3), (1, 4), (1, 5)] (by decide)).Baum :=
  baum_ja _ (zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 1, 1, 1] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 1, 1, 1] : List ℕ).getD v 0) (by decide +kernel)) (by decide +kernel)
theorem p230 : ¬ (gr 5 [(1, 3), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] (by decide)).Baum :=
  baum_nein_anzahl _ (by decide +kernel)
theorem p231 : ∀ A B C : Finset ℕ, (A).card = 10 → (B).card = 10 → (C).card = 10 → (A ∩ B).card = 5 → (A ∩ C).card = 5 → (B ∩ C).card = 5 → (A ∩ B ∩ C).card = 2 → (A ∪ B ∪ C).card = 17 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p232 : ∀ A B C : Finset ℕ, (A).card = 11 → (B).card = 13 → (C).card = 14 → (A ∩ B).card = 6 → (A ∩ C).card = 6 → (B ∩ C).card = 6 → (A ∩ B ∩ C).card = 3 → (A ∪ B ∪ C).card = 23 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p233 : ∀ A B C : Finset ℕ, (A).card = 10 → (B).card = 10 → (C).card = 10 → (A ∩ B).card = 4 → (A ∩ C).card = 4 → (B ∩ C).card = 4 → (A ∩ B ∩ C).card = 1 → (A ∪ B ∪ C).card = 19 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p234 : ∀ A B C : Finset ℕ, (A).card = 11 → (B).card = 8 → (C).card = 8 → (A ∩ B).card = 5 → (A ∩ C).card = 5 → (B ∩ C).card = 2 → (A ∪ B ∪ C).card = 16 → (A ∩ B ∩ C).card = 1 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p235 : ∃ A B : Finset ℕ, A.card = 8 ∧ B.card = 8 ∧ (A ∩ B).card = 3 :=
  ⟨Finset.range 8, Finset.Ico 5 13, by decide +kernel⟩
theorem p236 : ∃ A B C : Finset ℕ, (A).card = 10 ∧ (B).card = 7 ∧ (C).card = 6 ∧ (A ∩ B).card = 5 ∧ (A ∩ C).card = 2 ∧ (B ∩ C).card = 2 ∧ (A ∩ B ∩ C).card = 2 ∧ (A ∪ B ∪ C).card = 16 :=
  ⟨({0, 1, 2, 3, 4, 11, 12, 13, 14, 15} : Finset ℕ), ({5, 6, 11, 12, 13, 14, 15} : Finset ℕ), ({7, 8, 9, 10, 14, 15} : Finset ℕ), by decide +kernel⟩
theorem p237 : ¬ (((-1) : ℝ) ∈ Set.Ioo ((0) : ℝ) ((4) : ℝ)) :=
  by norm_num [Set.mem_Ioo]
theorem p238 : ¬ (({1, 2, 6} : Finset ℕ) ∩ ({4, 6, 8, 9} : Finset ℕ) = ∅) :=
  by decide +kernel
theorem p239 : ¬ (({5, 6, 7, 9} : Finset ℕ) ∩ ({1, 4, 6, 8} : Finset ℕ) = ∅) :=
  by decide +kernel
theorem p240 : ({(2, 3), (3, 1), (4, 2)} : Finset (ℕ × ℕ)) ⊆ ({(2, 1), (2, 3), (3, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(2, 1), (2, 3), (3, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(2, 1), (2, 3), (3, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(2, 1), (2, 3), (3, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(2, 1), (2, 3), (3, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)).powerset, ({(2, 3), (3, 1), (4, 2)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(2, 1), (2, 3), (3, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p241 : ({(2, 3), (3, 1)} : Finset (ℕ × ℕ)) ⊆ ({(2, 1), (2, 3), (3, 1)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(2, 1), (2, 3), (3, 1)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(2, 1), (2, 3), (3, 1)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(2, 1), (2, 3), (3, 1)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(2, 1), (2, 3), (3, 1)} : Finset (ℕ × ℕ)).powerset, ({(2, 3), (3, 1)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(2, 1), (2, 3), (3, 1)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p242 : ¬ ((2, 3) ∈ ({(1, 1), (1, 2), (2, 1), (2, 2), (4, 1), (4, 2)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p243 : ¬ (∀ t : ℝ, (fun x : ℝ => 4 * x - (3)) (4 * t + (3)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p244 : ¬ (∀ t : ℝ, (fun x : ℝ => 2 * x - (5)) (2 * t + (5)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p245 : ¬ (∀ t : ℝ, (fun x : ℝ => x / 5 - (4)) (5 * t + (4)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p246 : ∀ f : Fin 23 → Fin 6, ∃ c, 4 ≤ (Finset.univ.filter (fun x => f x = c)).card :=
  fun f => by
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := 3) f (by simp)
  exact ⟨c, hc⟩
theorem p247 : ∃ f : Fin 8 → Fin 5, ∀ c, (Finset.univ.filter (fun x => f x = c)).card < 3 :=
  ⟨fun i => ⟨i.1 % 5, Nat.mod_lt _ (by decide +kernel)⟩, by decide +kernel⟩
theorem p248 : ¬ ((fun n : ℕ => n ^ 2 ≥ n + 5) 2) :=
  by decide +kernel
theorem p249 : ¬ ((fun n : ℕ => n ^ 2 > 2 * n + 1) 2) :=
  by decide +kernel
theorem p250 : (([[0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, 0]] : List (List ℕ)).getD 3 []).sum = 1 :=
  by decide +kernel
theorem p251 : (((Finset.Icc 1 4) ×ˢ (Finset.Icc 1 4)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} : Finset (ℕ × ℕ)))).card = 0 :=
  by decide +kernel
theorem p252 : (((Finset.Icc 1 6) ×ˢ (Finset.Icc 1 6)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (4, 6)} : Finset (ℕ × ℕ)))).card = 8 :=
  by decide +kernel
theorem p253 : ¬ (∃ f : Fin 5 → Fin 3, ∀ e ∈ ([(0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] : List (Fin 5 × Fin 5)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p254 : ¬ (∃ f : Fin 6 → Fin 3, ∀ e ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5)] : List (Fin 6 × Fin 6)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p255 : ¬ (∃ f : Fin 4 → Fin 4, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 1), (1, 0), (1, 2), (1, 3), (2, 1), (3, 1)] : List (Fin 4 × Fin 4))) = decide ((f u, f v) ∈ ([(0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (3, 1)] : List (Fin 4 × Fin 4)))) :=
  by decide +kernel
theorem p256 : ¬ (∃ f : Fin 4 → Fin 4, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 3), (1, 3), (2, 3), (3, 0), (3, 1), (3, 2)] : List (Fin 4 × Fin 4))) = decide ((f u, f v) ∈ ([(0, 1), (0, 3), (1, 0), (2, 3), (3, 0), (3, 2)] : List (Fin 4 × Fin 4)))) :=
  by decide +kernel
theorem p257 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.var 1) (.oder (.var 0) (.und (.var 0) (.var 0)))) : Formel (Fin 2))) = [false, false, false, true] :=
  by decide +kernel
theorem p258 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.var 1) (.und (.var 0) (.var 0))) : Formel (Fin 2))) = [false, false, false, true] :=
  by decide +kernel
theorem p259 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.impl (.neg (.var 0)) (.neg (.var 0))) : Formel (Fin 2))) = [true, true, true, true] :=
  by decide +kernel
theorem p260 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.aequiv (.neg (.var 1)) (.var 1)) (.var 0)) : Formel (Fin 2))) = [false, false, false, false] :=
  by decide +kernel
theorem p261 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c ≠ 2) ∧ (c ≠ 1 → c ≠ 0)) ↔ c = 2) :=
  by decide +kernel
theorem p262 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c ≠ 1) ∧ (c ≠ 1 → c = 0)) ↔ c = 2) :=
  by decide +kernel
theorem p263 : ∀ c : Fin 3, ((c ≠ 1 → c = 0) ∧ (c ≠ 0 → c ≠ 1)) ↔ c = 0 :=
  by decide +kernel
theorem p264 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c ≠ 1) ∧ (c ≠ 1 → c = 0)) ↔ c = 1) :=
  by decide +kernel
theorem p265 : ∀ c : Fin 3, ((c ≠ 1 → c ≠ 2) ∧ (c ≠ 2 → c ≠ 0)) ↔ c = 1 :=
  by decide +kernel
theorem p266 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c = 2) ∧ (c ≠ 1 → c ≠ 2)) ↔ c = 2) :=
  by decide +kernel
theorem p267 : ∀ B : Fin 3 → Bool, wert B ((.und (.oder (.neg (.var 0)) (.neg (.var 1))) (.neg (.var 2))) : Formel (Fin 3)) = wert B ((.und (.oder (.neg (.var 0)) (.neg (.var 1))) (.neg (.var 2))) : Formel (Fin 3)) :=
  by decide +kernel
theorem p268 : wert ![true, true] ((.aequiv (.var 0) (.var 1)) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p269 : ((Finset.Icc 1 30).filter (fun x => (5 ∣ x))).card = 6 :=
  by decide +kernel
theorem p270 : ((Finset.Icc 1 30).filter (fun x => (2 ∣ x))).card = 15 :=
  by decide +kernel
theorem p271 : ((Finset.Icc 1 24).filter (fun x => (¬ (3 ∣ x)))).card = 16 :=
  by decide +kernel
theorem p272 : (Finset.powersetCard 5 (Finset.range 8)).card = 56 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p273 : ((Finset.Icc 1 15).filter (fun x => 2 ∣ x ∨ 5 ∣ x)).card = 9 :=
  by decide +kernel
theorem p274 : ((Finset.Icc 1 9).image (fun x => (Finset.Icc 1 9).filter (fun y => y % 3 = x % 3))).card = 3 :=
  by decide +kernel
theorem p275 : ((Finset.Icc 1 13).image (fun x => (Finset.Icc 1 13).filter (fun y => y % 2 = x % 2))).card = 2 :=
  by decide +kernel
theorem p276 : ¬ (Function.Injective (fun x : ℤ => 2 * x) ∧ Function.Surjective (fun x : ℤ => 2 * x)) :=
  by
  first
  | exact fun h => absurd h.1 (fun a b h => by simp only at h; omega)
  | exact fun h => absurd h.2 (fun h => by obtain ⟨x, hx⟩ := h 1; simp only at hx; omega)
theorem p277 : ¬ (Function.Surjective (fun x : ℕ+ => 2 * x)) :=
  fun h => by
  obtain ⟨x, hx⟩ := h 1
  have h1 := congrArg PNat.val hx
  simp only [PNat.mul_coe, PNat.one_coe, PNat.val_ofNat] at h1
  omega
theorem p278 : ∀ a b c d : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → (max a b = max c d) → (max c d = max a b) :=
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
theorem p279 : ¬ (∀ a b c d : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → (a = d) → (c = b)) :=
  fun h => absurd (h 1 1 2 1 (by decide) (by decide) (by decide) (by decide)) (by decide)
theorem p280 : ¬ (klasse (kongruent 6) 9 = {y | ∃ i : ℤ, y = 2 + 6 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p281 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ x < 3 ∧ z = 3 * x} = {x : ℕ | 1 ≤ x ∧ 3 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 9
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 27, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p282 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 7, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p283 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 7, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p284 : ¬ (Aequivalent ((.und (.var 0) (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.var 1) : Formel (Fin 2))) :=
  by decide +kernel
theorem p285 : 2 ^ 12 > 12 ^ 2 :=
  by decide
theorem p286 : 2 ^ 26 > 26 ^ 2 :=
  by decide
theorem p287 : 2 ^ 40 > 40 ^ 2 :=
  by decide
theorem p288 : 2 ^ 54 > 54 ^ 2 :=
  by decide
theorem p289 : 2 ^ 68 > 68 ^ 2 :=
  by decide
theorem p290 : 2 ^ 82 > 82 ^ 2 :=
  by decide
theorem p291 : 2 ^ 96 > 96 ^ 2 :=
  by decide
theorem p292 : ¬ ∀ n : ℤ, 1 ≤ n → (4 : ℤ) ∣ n * (n + 1) * (n + 2) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p293 : ¬ ∀ n : ℤ, 1 ≤ n → (5 : ℤ) ∣ n * (n + 1) * (n + 2) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p294 : SicherNachbarn 8 9 :=
  nachbarn_genug 8 9 (by decide)
theorem p295 : (1 + summe (fun i => 2 ^ i) 3) = 15 :=
  by decide +kernel
theorem p296 : rekursion 1 1 (1) 3 = 4 :=
  by decide +kernel
theorem p297 : rekursion 0 2 (3) 3 = 21 :=
  by decide +kernel
theorem p298 : rekursion 3 1 (1) 3 = 6 :=
  by decide +kernel
theorem p299 : rekursion 3 1 (0) 2 = 3 :=
  by decide +kernel
theorem p300 : fibAb 1 2 3 = 5 :=
  by decide +kernel
theorem p301 : ∀ x ∈ Finset.Ico (0 : ℤ) 3, ∀ y ∈ Finset.Ico (0 : ℤ) 3, (fun a b : ℤ => (a + b + 1) % 3) x y = (fun a b : ℤ => (a + b + 1) % 3) y x :=
  by decide +kernel
theorem p302 : ∀ x ∈ Finset.Ico (0 : ℤ) 5, ∀ y ∈ Finset.Ico (0 : ℤ) 5, (fun a b : ℤ => (a + b) % 5) x y = (fun a b : ℤ => (a + b) % 5) y x :=
  by decide +kernel
theorem p303 : 6 ∈ Finset.Ico (0 : ℤ) 8 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 8, (∀ x ∈ Finset.Ico (0 : ℤ) 8, (fun a b : ℤ => (a + b + 2) % 8) x y = x ∧ (fun a b : ℤ => (a + b + 2) % 8) y x = x) ↔ y = 6 :=
  by decide +kernel
theorem p304 : 2 ∈ Finset.Ico (0 : ℤ) 4 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 4, (∀ x ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => (a + b + 2) % 4) x y = x ∧ (fun a b : ℤ => (a + b + 2) % 4) y x = x) ↔ y = 2 :=
  by decide +kernel
theorem p305 : ¬ (IstGruppe (Zn 8) (mulMod 8)) :=
  zn_mal_nicht (by decide)
theorem p306 : IstGruppe (Zn 15) (addMod 15) :=
  (zn_add_gruppe 15 (by decide)).toIstGruppe
theorem p307 : ¬ (IstKoerper (Zn 20) (addMod 20) (mulMod 20) 0) :=
  fun h => absurd ((zp_koerper_iff 20 (by decide)).1 h) (by norm_num)
theorem p308 : 3 ^ 3 % 7 = 6 :=
  by decide +kernel
theorem p309 : Abgeschlossen (Set.univ : Set ℕ) (· * ·) :=
  fun _ _ _ _ => trivial
theorem p310 : ¬ (gr 9 [(1, 2), (1, 9), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)] (by decide)).Bipartit :=
  bipartit_nein _ [1, 2, 3, 4, 5, 6, 7, 8, 9, 1] 1 ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
theorem p311 : 2 ∈ ZnSternFin 7 ∧ ∀ y ∈ ZnSternFin 7, (mulMod 7 4 y = 1) ↔ y = 2 :=
  by decide +kernel
theorem p312 : 2 ∈ ZnSternFin 13 ∧ ∀ y ∈ ZnSternFin 13, (mulMod 13 7 y = 1) ↔ y = 2 :=
  by decide +kernel
theorem p313 : ¬ ∀ n ≥ 1, ¬ 2 ∣ n ^ 2 + n :=
  fun h => h 1 le_rfl (by decide)
theorem p314 : Aequivalent ((.impl (.var 1) (.var 0)) : Formel (Fin 2)) ((.impl (.var 1) (.var 0)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p315 : ¬ (Aequivalent ((.impl (.und (.neg (.var 0)) (.neg (.var 2))) (.var 1)) : Formel (Fin 3)) ((.und (.und (.neg (.var 0)) (.neg (.var 2))) (.var 1)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p316 : Aequivalent ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p317 : Aequivalent ((.impl (.und (.neg (.var 0)) (.neg (.var 1))) (.var 2)) : Formel (Fin 3)) ((.impl (.und (.neg (.var 0)) (.neg (.var 1))) (.var 2)) : Formel (Fin 3)) :=
  by decide +kernel
theorem p318 : ¬ (Aequivalent ((.oder (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.und (.var 1) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p319 : ¬ (Aequivalent ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) ((.und (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p320 : ¬ (Aequivalent ((.und (.var 0) (.var 1)) : Formel (Fin 2)) ((.oder (.var 1) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p321 : ¬ (Aequivalent ((.und (.neg (.var 1)) (.var 0)) : Formel (Fin 2)) ((.und (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p322 : ¬ (Aequivalent ((.impl (.oder (.var 2) (.var 0)) (.neg (.var 1))) : Formel (Fin 3)) ((.impl (.oder (.var 2) (.neg (.var 1))) (.var 0)) : Formel (Fin 3))) :=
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
