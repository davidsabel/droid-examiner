import PruefVorspann
set_option maxRecDepth 100000
set_option linter.all false
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel DiskreteStrukturen.Relationen DiskreteStrukturen.Beweise
open DiskreteStrukturen.Algebra DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph Pruef
theorem p0 : wert ![false, false] ((.oder (.oder (.var 1) (.var 0)) (.aequiv (.var 1) (.var 0))) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p1 : ∀ B : Fin 2 → Bool, wert B ((.und (.impl (.neg (.var 1)) (.var 1)) (.impl (.neg (.var 1)) (.neg (.var 0)))) : Formel (Fin 2)) = false ↔ B ∈ ({![false, false], ![true, false]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p2 : (![false, true] : Fin 2 → Bool) ∈ ({![false, true], ![true, false], ![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p3 : (![false, false, false] : Fin 3 → Bool) ∈ ({![false, false, false], ![false, true, true], ![true, false, true], ![true, true, true]} : Finset (Fin 3 → Bool)) :=
  by decide +kernel
theorem p4 : wert ![false, true] ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p5 : ¬ ((∀ x ∈ ({1, 3, 6, 7} : Finset ℕ), (x > 7))) :=
  by decide +kernel
theorem p6 : Fintype.card (Belegung (Fin 6)) = 64 :=
  (Fintype.card_fun).trans (by decide +kernel)
theorem p7 : modelle ((.oder (.neg (.var 2)) (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 3)) = 5 :=
  by decide +kernel
theorem p8 : Aequivalent ((.neg (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.oder (.neg (.var 0)) (.neg (.neg (.var 1)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p9 : ¬ (Aequivalent ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.aequiv (.neg (.var 1)) (.aequiv (.var 0) (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p10 : ¬ (Aequivalent ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.var 1) : Formel (Fin 2))) :=
  by decide +kernel
theorem p11 : ¬ (Aequivalent ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.oder (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p12 : Vollstaendig ∅ ∅ {jNor} :=
  voll_nor
theorem p13 : ¬ (¬ (Vollstaendig ∅ {jNicht} {jImpl})) :=
  not_not_intro voll_nicht_impl
theorem p14 : nurNegUnd ((.neg (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) :=
  by simp [nurNegUnd]
theorem p15 : ¬ (¬ Erfuellbar ((.oder (.var 1) (.oder (.und (.neg (.var 1)) (.var 0)) (.und (.var 1) (.var 0)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p16 : ¬ (Erfuellbar ((.und (.oder (.neg (.var 0)) (.und (.neg (.var 1)) (.neg (.var 0)))) (.und (.und (.neg (.var 1)) (.neg (.var 0))) (.var 1))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.und (.oder (.neg (.var 0)) (.und (.neg (.var 1)) (.neg (.var 0)))) (.und (.und (.neg (.var 1)) (.neg (.var 0))) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p17 : ¬ (Tautologie ((.aequiv (.aequiv (.neg (.var 0)) (.impl (.neg (.var 1)) (.var 0))) (.oder (.neg (.var 0)) (.oder (.var 1) (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p18 : ¬ Erfuellbar ((.und (.und (.neg (.var 0)) (.var 0)) (.oder (.aequiv (.var 1) (.var 1)) (.neg (.var 0)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p19 : Tautologie ((.impl (.und (.impl (.var 0) (.var 1)) (.var 0)) (.var 1)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p20 : (∃ x ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ((x * x) = 4)) :=
  by decide +kernel
theorem p21 : ¬ ((∃ x ≥ 1, (2 ∣ x) ∧ (¬ 2 ∣ x))) :=
  fun ⟨_, _, h, k⟩ => k h
theorem p22 : ¬ ∀ P : Fin 2 → Fin 2 → Bool, ((¬ (∀ x, ∃ y, (P x y = true))) ↔ (∃ x, ∃ y, ¬ (P x y = true))) :=
  by decide +kernel
theorem p23 : ((Finset.Icc 1 30).filter (fun x => (IsSquare x))).card = 5 :=
  by decide +kernel
theorem p24 : ((Finset.Icc 1 24).filter (fun x => (¬ (2 ∣ x)))).card = 12 :=
  by decide +kernel
theorem p25 : ¬ ((.inr ({4, 7} : Finset ℕ) : ℕ ⊕ Finset ℕ) ∈ ({.inl 4, .inl 7} : Finset (ℕ ⊕ Finset ℕ))) :=
  by decide +kernel
theorem p26 : ({.inr (∅ : Finset (ℕ ⊕ Finset ℕ))} : Finset (ℕ ⊕ Finset (ℕ ⊕ Finset ℕ))).card = 1 :=
  by first | decide +kernel | simp [Finset.pair_comm]
theorem p27 : ¬ (({2, 3, 4, 5, 6} : Finset ℕ) ∩ ({6, 7, 9} : Finset ℕ) = ({2, 3, 4, 5, 6, 7, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p28 : ¬ (({1, 2, 4, 7, 8} : Finset ℕ) ∩ ({3, 4, 6, 9} : Finset ℕ) = ({3, 6, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p29 : ¬ (({5, 6, 9} : Finset ℕ) ∩ ({8, 9} : Finset ℕ) = ({5, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p30 : ¬ (({2, 5, 6, 7, 8} : Finset ℕ) ∪ ({2, 5, 6, 8, 9} : Finset ℕ) = ({7} : Finset ℕ)) :=
  by decide +kernel
theorem p31 : ({1, 2, 5, 6, 7} : Finset ℕ) ∩ ({3, 5} : Finset ℕ) = ({5} : Finset ℕ) :=
  by decide +kernel
theorem p32 : ({2, 3, 4, 5, 7, 9} : Finset ℕ) ∪ ({3, 5, 7, 8, 9} : Finset ℕ) = ({2, 3, 4, 5, 7, 8, 9} : Finset ℕ) :=
  by decide +kernel
theorem p33 : ({1, 3, 4, 6, 7} : Finset ℕ) ∪ ({1, 2, 4, 5, 7, 8} : Finset ℕ) = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) :=
  by decide +kernel
theorem p34 : 2 ∈ ({2, 5} : Finset ℕ) :=
  by decide +kernel
theorem p35 : ((({1, 3, 6, 7, 8, 9} : Finset ℕ) ∩ ({2, 3, 4, 5, 6, 7} : Finset ℕ)) ∪ ({1, 2, 4, 5, 7, 8} : Finset ℕ)).card = 8 :=
  by decide +kernel
theorem p36 : (((Finset.Icc 1 10) \ ({2, 4, 5, 6} : Finset ℕ)) ∩ ({1, 5, 6, 7, 8, 9} : Finset ℕ)).card = 4 :=
  by decide +kernel
theorem p37 : ∀ (α : Type) (A B : Set α) (x : α), (A ⊆ B ↔ (∀ y, y ∈ A → y ∈ B)) :=
  fun α A B x => by first | exact Iff.rfl | exact Set.ext_iff
theorem p38 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (A = B ↔ (x ∈ A ∧ x ∉ B)) :=
  by decide +kernel
theorem p39 : (({1, 2, 6} : Finset ℕ) ×ˢ ({2, 6, 7} : Finset ℕ) ×ˢ ({2, 6, 7} : Finset ℕ)).card = 27 :=
  by decide +kernel
theorem p40 : (3, 199) ∈ ({3, 5} : Finset ℕ) ×ˢ ({197, 199} : Finset ℕ) :=
  by decide +kernel
theorem p41 : (1, 198) ∈ ({1, 3} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ) :=
  by decide +kernel
theorem p42 : ¬ ((198, 3) ∈ ({2, 3} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p43 : ¬ ((200, 3) ∈ ({3, 4} : Finset ℕ) ×ˢ ({197, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p44 : ¬ ((3, 200) ∈ ({1, 4} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p45 : ¬ ((199, 3) ∈ ({3, 4} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p46 : ∀ A B : Finset ℕ, A.card = 1 → B.card = 1 → Disjoint A B → (A ∪ B).powerset.card = 4 :=
  by
  intro A B ha hb hd
  have h := Finset.card_union_of_disjoint hd
  rw [Finset.card_powerset, h, ha, hb]; norm_num
theorem p47 : ∀ A B : Finset ℕ, A.card = 4 → B.card = 3 → (A ∩ B).card = 2 → (A ∪ B).powerset.card = 32 :=
  by intro A B ha hb hc; have h := sieb A B ha hb hc; rw [Finset.card_powerset, h]; norm_num
theorem p48 : ¬ (((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 1)) ∩ ((Finset.range 8).filter (fun m => m.testBit 0)))) = ({5, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p49 : ¬ ((((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 0))) ∩ ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({0, 2, 3, 4, 6, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p50 : (((Finset.range 4).filter (fun m => m.testBit 0)) \ ((Finset.range 4).filter (fun m => m.testBit 1))) = ({1} : Finset ℕ) :=
  by decide +kernel
theorem p51 : ¬ (((Finset.range 4) \ (((Finset.range 4).filter (fun m => m.testBit 0)) ∪ ((Finset.range 4).filter (fun m => m.testBit 1)))) = ({3} : Finset ℕ)) :=
  by decide +kernel
theorem p52 : ¬ (((((Finset.range 8).filter (fun m => m.testBit 2)) ∪ ((Finset.range 8).filter (fun m => m.testBit 0))) \ ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({3, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p53 : ¬ ((((Finset.range 8).filter (fun m => m.testBit 0)) ∪ (((Finset.range 8).filter (fun m => m.testBit 2)) \ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({0, 2, 4, 5, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p54 : (((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1))) \ (((Finset.range 8).filter (fun m => m.testBit 2)) ∩ ((Finset.range 8).filter (fun m => m.testBit 0)))) = ({0, 1, 4} : Finset ℕ) :=
  by decide +kernel
theorem p55 : (Finset.powersetCard 6 (Finset.range 8)).card = 28 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p56 : ∃ A B : Finset ℕ, A.card = 8 ∧ B.card = 7 ∧ (A ∩ B).card = 2 :=
  ⟨Finset.range 8, Finset.Ico 6 13, by decide +kernel⟩
theorem p57 : ∃ A B : Finset ℕ, A.card = 10 ∧ B.card = 8 ∧ (A ∩ B).card = 2 :=
  ⟨Finset.range 10, Finset.Ico 8 16, by decide +kernel⟩
theorem p58 : ∃ A B : Finset ℕ, A.card = 9 ∧ B.card = 6 ∧ (A ∩ B).card = 1 :=
  ⟨Finset.range 9, Finset.Ico 8 14, by decide +kernel⟩
theorem p59 : (Finset.powersetCard 3 (Finset.range 4)).card = 4 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p60 : ∀ s ∈ ([-1] : List ℤ), (-1 : ℤ) ^ (({0, 1} : Finset (Fin 3)).card + 1) = s :=
  by decide +kernel
theorem p61 : ∀ A B : Finset ℕ, A.card = 11 → B.card = 12 → (A ∩ B).card = 5 → (A ∪ B).card = 18 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p62 : ∀ A B : Finset ℕ, A.card = 5 → B.card = 9 → (A ∩ B).card = 2 → (A ∪ B).card = 12 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p63 : ∀ A B : Finset ℕ, A.card = 9 → B.card = 12 → (A ∩ B).card = 5 → (A ∪ B).card = 16 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p64 : reflexiv (({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) :=
  (reflexiv_coe _).2 (by decide +kernel)
theorem p65 : transitiv (({(0, 1), (0, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) :=
  (transitiv_coe _).2 (by decide +kernel)
theorem p66 : ((Finset.Icc 1 8).image (fun x => (Finset.Icc 1 8).filter (fun y => y % 3 = x % 3))).card = 3 :=
  by decide +kernel
theorem p67 : ((Finset.Icc 1 5 ×ˢ Finset.Icc 1 5).filter (fun p => (p.1 < p.2))).card = 10 :=
  by decide +kernel
theorem p68 : surjektiv (![1, 0, 3, 2] : Fin 4 → Fin 4) :=
  by decide +kernel
theorem p69 : ¬ (Function.Surjective (fun x : ℕ+ => x + 1)) :=
  fun h => by obtain ⟨x, hx⟩ := h 1; have h1 := congrArg PNat.val hx; have h2 := x.pos; simp at h1
theorem p70 : abzaehlbar ℤ :=
  int_abzaehlbar
theorem p71 : ¬ (komp (({(1000, 2), (1000, 3), (1001, 1), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1006), (3, 1004), (3, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1000, 1006), (1001, 1006), (1002, 1004), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p72 : komp (({(1000, 3), (1000, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (2, 1003), (4, 1003), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1004), (1002, 1003), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p73 : komp (({(1000, 2), (1001, 1), (1001, 3), (1001, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1003), (4, 1006), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1001, 1003), (1001, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p74 : ¬ (komp (({(1000, 3), (1000, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (2, 1006), (3, 1003), (4, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1006), (1002, 1005), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p75 : ¬ (komp (({(1000, 2), (1001, 1), (1001, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (2, 1004), (2, 1005), (2, 1006), (5, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1000, 1006), (1001, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p76 : (1000, 1004) ∈ komp (({(1000, 2), (1000, 4), (1001, 3), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (3, 1004), (4, 1004), (4, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p77 : (1000, 1004) ∈ komp (({(1000, 2), (1000, 3), (1000, 4), (1001, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1003), (3, 1005), (4, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p78 : (komp (({(1001, 4), (1002, 2), (1002, 3), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1005), (1, 1006), (3, 1005), (4, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 3 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p79 : ¬ (∀ a b c d : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → (a ≤ c ∧ b ≤ d) → (c ≤ a ∧ d ≤ b)) :=
  fun h => absurd (h 1 1 1 2 (by decide) (by decide) (by decide) (by decide)) (by decide)
theorem p80 : ((4 : ℤ) * (5 : ℤ) = (5 : ℤ) * (4 : ℤ)) :=
  by decide +kernel
theorem p81 : ¬ (((3 : ℤ) + (6 : ℤ) = (1 : ℤ) + (6 : ℤ))) :=
  by decide +kernel
theorem p82 : ((5 : ℤ) + 2 * (4 : ℤ) = (7 : ℤ) + 2 * (3 : ℤ)) :=
  by decide +kernel
theorem p83 : ¬ (((4 : ℤ) - (5 : ℤ) = (2 : ℤ) - (5 : ℤ))) :=
  by decide +kernel
theorem p84 : ¬ (((4 : ℤ) + 2 * (6 : ℤ) = (4 : ℤ) + 2 * (5 : ℤ))) :=
  by decide +kernel
theorem p85 : ¬ ((max (6 : ℤ) (4 : ℤ) = max (7 : ℤ) (1 : ℤ))) :=
  by decide +kernel
theorem p86 : umkehr (({(2, 1), (2, 4), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (2, 4), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p87 : umkehr (({(1007, 1008), (1009, 1010), (1011, 1012)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1008, 1007), (1010, 1009), (1012, 1011)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p88 : ¬ (umkehr (({(1, 3), (2, 1), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (2, 1), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p89 : ¬ (umkehr (({(1007, 1008), (1009, 1016), (1011, 1012)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1007, 1008), (1009, 1016), (1012, 1011)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p90 : ¬ (umkehr (({(1007, 1008), (1013, 1014), (1013, 1019)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1008, 1007), (1014, 1013)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p91 : (1, 2) ∈ umkehr (({(1, 2), (1, 5), (2, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p92 : ¬ (komp (({(2, 2), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (2, 2), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p93 : ¬ (komp (({(2, 2), (2, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (2, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (2, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p94 : ¬ (komp (({(1, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (2, 2), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p95 : ¬ (komp (({(1, 2), (2, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 2), (2, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (1, 2), (2, 2), (3, 3), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p96 : komp (({(1, 1), (1, 4), (3, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (1, 4), (3, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (1, 4), (3, 1), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p97 : ¬ (komp (({(1, 1), (1, 3), (2, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (1, 3), (2, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (1, 3), (2, 1), (2, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p98 : ¬ ((1001, 2) ∈ ({(1001, 1), (1002, 1), (1002, 3), (1002, 4)} : Finset (ℕ × ℕ)) ∧ (2, 1005) ∈ ({(0, 1003), (1, 1003), (1, 1005), (2, 1006), (5, 1005)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p99 : ¬ ((1000, 5) ∈ ({(1000, 1), (1000, 4), (1002, 1), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (5, 1006) ∈ ({(0, 1004), (1, 1003), (1, 1006), (4, 1005), (5, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p100 : ¬ ((1000, 5) ∈ ({(1000, 1), (1000, 2), (1001, 2), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (5, 1004) ∈ ({(0, 1003), (2, 1004), (2, 1005), (5, 1005)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p101 : (1001, 4) ∈ ({(1001, 2), (1001, 4), (1002, 1), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (4, 1005) ∈ ({(0, 1006), (1, 1004), (3, 1006), (4, 1005), (5, 1005)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p102 : (1001, 3) ∈ ({(1001, 2), (1001, 3), (1002, 2)} : Finset (ℕ × ℕ)) ∧ (3, 1006) ∈ ({(1, 1004), (3, 1005), (3, 1006), (4, 1005), (5, 1006)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p103 : ¬ ((1002, 3) ∈ ({(1001, 2), (1001, 4), (1002, 4)} : Finset (ℕ × ℕ)) ∧ (3, 1006) ∈ ({(1, 1005), (2, 1005), (2, 1006), (4, 1006), (5, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p104 : (36 : ℤ) % 4 = 0 :=
  by decide +kernel
theorem p105 : ¬ ((60 : ℤ) % 8 = 0) :=
  by decide +kernel
theorem p106 : (-7 : ℤ) % 8 = 1 :=
  by decide +kernel
theorem p107 : ¬ ((29 : ℤ) % 4 = 4) :=
  by decide +kernel
theorem p108 : ¬ ((-14 : ℤ) % 6 = -2) :=
  by decide +kernel
theorem p109 : klasse (kongruent 7) (29) = klasse (kongruent 7) (29) :=
  (klassen_gleich _ _ _).2 (by decide +kernel)
theorem p110 : ¬ (klasse (kongruent 3) (1) = klasse (kongruent 3) (9)) :=
  fun h => absurd ((klassen_gleich _ _ _).1 h) (by decide +kernel)
theorem p111 : klasse (kongruent 4) 7 = {y | ∃ i : ℤ, y = 3 + 4 * i} :=
  klasse_liste (by decide +kernel)
theorem p112 : klasse (kongruent 3) 5 = {y | ∃ i : ℤ, y = 2 + 3 * i} :=
  klasse_liste (by decide +kernel)
theorem p113 : ¬ (klasse (kongruent 3) 4 = {y | ∃ i : ℤ, y = 0 + 3 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p114 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(2, 3), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(2, 3), (2, 4), (3, 4)} : Finset (ℕ × ℕ)))))).card = 4) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(2, 3), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(2, 3), (2, 4), (3, 4)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(2, 3), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(2, 3), (2, 4), (3, 4)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(2, 3), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(2, 3), (2, 4), (3, 4)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p115 : ¬ (injektiv (![3, 0, 0, 1] : Fin 4 → Fin 4)) :=
  by decide +kernel
theorem p116 : injektiv (![1, 2, 0, 4] : Fin 4 → Fin 5) :=
  by decide +kernel
theorem p117 : {x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ x = 2 * y} = {x : ℕ | 1 ≤ x ∧ 2 ∣ x} :=
  by
  ext x; constructor
  · rintro ⟨h, y, _, rfl⟩; exact ⟨h, Dvd.intro _ rfl⟩
  · rintro ⟨h, y, rfl⟩; exact ⟨h, y, by omega, rfl⟩
theorem p118 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = x + x} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 9, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p119 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ x < 8 ∧ z = 8 * x} = {x : ℕ | 1 ≤ x ∧ 8 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 64
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 512, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p120 : ¬ (Aequivalent ((.und (.oder (.var 0) (.var 1)) (.oder (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.und (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p121 : (fun k : ℕ => k + 4) 16 = 20 :=
  by decide +kernel
theorem p122 : (fun k : ℕ => k + 1) 11 = 12 :=
  by decide +kernel
theorem p123 : Nat.Prime (2 ^ 2 + 2 + 41) :=
  by norm_num
theorem p124 : Nat.Prime (16 ^ 2 + 16 + 41) :=
  by norm_num
theorem p125 : Nat.Prime (30 ^ 2 + 30 + 41) :=
  by norm_num
theorem p126 : ¬ Nat.Prime (44 ^ 2 + 44 + 41) :=
  by intro h; have := h.eq_one_or_self_of_dvd 43 (by norm_num); norm_num at this
theorem p127 : Nat.Prime (58 ^ 2 + 58 + 41) :=
  by norm_num
theorem p128 : Nat.Prime (72 ^ 2 + 72 + 41) :=
  by norm_num
theorem p129 : Nat.Prime (86 ^ 2 + 86 + 41) :=
  by norm_num
theorem p130 : 7 ∈ ({7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99} : Finset ℕ) :=
  by decide +kernel
theorem p131 : ¬ (Nat.factorial 14 < 3 ^ 14) :=
  by decide
theorem p132 : ¬ (Nat.factorial 28 < 3 ^ 28) :=
  by decide
theorem p133 : ¬ (Nat.factorial 42 < 3 ^ 42) :=
  by decide
theorem p134 : ¬ (Nat.factorial 56 < 3 ^ 56) :=
  by decide
theorem p135 : ¬ (Nat.factorial 70 < 3 ^ 70) :=
  by decide
theorem p136 : ¬ (Nat.factorial 84 < 3 ^ 84) :=
  by decide
theorem p137 : ¬ (Nat.factorial 98 < 3 ^ 98) :=
  by decide
theorem p138 : ¬ ((11 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p139 : ¬ ((25 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p140 : ¬ ((39 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p141 : ¬ ((53 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p142 : ¬ ((67 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p143 : ¬ ((81 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p144 : ¬ ((95 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p145 : Nat.Prime (2 ^ 8 + 1) :=
  by norm_num
theorem p146 : ¬ Nat.Prime (2 ^ 22 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p147 : ¬ Nat.Prime (2 ^ 36 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p148 : ¬ Nat.Prime (2 ^ 50 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p149 : ¬ Nat.Prime (2 ^ 64 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 274177 (by norm_num); norm_num at this
theorem p150 : ¬ Nat.Prime (2 ^ 78 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p151 : ¬ Nat.Prime (2 ^ 92 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p152 : Nat.Prime (5 ^ 2 - 5 + 11) :=
  by norm_num
theorem p153 : Nat.Prime (19 ^ 2 - 19 + 11) :=
  by norm_num
theorem p154 : ¬ Nat.Prime (33 ^ 2 - 33 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p155 : ¬ Nat.Prime (47 ^ 2 - 47 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 41 (by norm_num); norm_num at this
theorem p156 : Nat.Prime (61 ^ 2 - 61 + 11) :=
  by norm_num
theorem p157 : ¬ Nat.Prime (75 ^ 2 - 75 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 67 (by norm_num); norm_num at this
theorem p158 : ¬ Nat.Prime (89 ^ 2 - 89 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p159 : (euklidZeile 84 66 0) = (84, 66) ∧ 84 / 66 = 1 ∧ 84 % 66 = 18 :=
  by decide +kernel
theorem p160 : (euklidZeile 70 25 1) = (25, 20) ∧ 25 / 20 = 1 ∧ 25 % 20 = 5 :=
  by decide +kernel
theorem p161 : (euklidZeile 138 78 2) = (60, 18) ∧ 60 / 18 = 3 ∧ 60 % 18 = 6 :=
  by decide +kernel
theorem p162 : Nat.gcd 132 48 = 12 :=
  by decide +kernel
theorem p163 : Nat.gcd 102 18 = 6 :=
  by decide +kernel
theorem p164 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({6} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p165 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({0, 1, 3, 4, 5, 6, 7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p166 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({0, 1, 2, 4, 5, 6, 7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p167 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (5 : ℕ) = y} = (({0, 1, 2} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p168 : ∀ n : ℤ, (2 : ℤ) ∣ n ^ 3 - n :=
  fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by
  push_cast
  generalize (n : ZMod 2) = x
  revert x; decide)
theorem p169 : SicherNachbarn 6 7 :=
  nachbarn_genug 6 7 (by decide)
theorem p170 : ¬ (∀ n ≥ 1, summe (fun i => 2 * i - 1) n = n * (n + 1) * (2 * n + 1) / 6) :=
  fun h => absurd (h 2 (by decide)) (by decide)
theorem p171 : ¬ (∀ n ≥ 1, summe (fun i => 2 * i) n = 2 ^ (n + 1) - 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p172 : summe (fun i => 2 * i - 1) 3 = 9 :=
  by decide +kernel
theorem p173 : rekursion 2 1 (0) 2 = 2 :=
  by decide +kernel
theorem p174 : fibAb 1 1 4 = 5 :=
  by decide +kernel
theorem p175 : ∀ x ∈ Finset.Ico (0 : ℤ) 4, ∀ y ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => (a + b) % 4) x y = (fun a b : ℤ => (a + b) % 4) y x :=
  by decide +kernel
theorem p176 : 0 ∈ Finset.Ico (0 : ℤ) 4 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 4, (∀ x ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => max a b) x y = x ∧ (fun a b : ℤ => max a b) y x = x) ↔ y = 0 :=
  by decide +kernel
theorem p177 : 4 ∈ Finset.Ico 1 5 ∧ ∀ y ∈ Finset.Ico 1 5, (mulMod 5 4 y = 1 ∧ mulMod 5 y 4 = 1) ↔ y = 4 :=
  by decide +kernel
theorem p178 : OrdnungAdd 11 8 11 :=
  by decide +kernel
theorem p179 : OrdnungMul 13 4 6 :=
  by decide +kernel
theorem p180 : ¬ (IstGruppe (Zn 11) (mulMod 11)) :=
  zn_mal_nicht (by decide)
theorem p181 : ¬ (IstKoerper (Zn 18) (addMod 18) (mulMod 18) 0) :=
  fun h => absurd ((zp_koerper_iff 18 (by decide)).1 h) (by norm_num)
theorem p182 : 7 ∈ Finset.range 11 ∧ ∀ y ∈ Finset.range 11, ((5 * y + 9) % 11 = 0) ↔ y = 7 :=
  by decide +kernel
theorem p183 : Nat.gcd 72 132 = 12 :=
  by decide +kernel
theorem p184 : 2 ^ 2 % 5 = 4 :=
  by decide +kernel
theorem p185 : 4 ^ 3 % 7 = 1 :=
  by decide +kernel
theorem p186 : IstGruppe (Zn 5 : Set ℕ) (addMod 5) :=
  (zn_add_gruppe 5 (by decide)).toIstGruppe
theorem p187 : Abgeschlossen (Set.univ : Set (Set ℕ)) (· ∪ ·) :=
  fun _ _ _ _ => trivial
theorem p188 : Assoziativ (Set.univ : Set ℕ) (· + ·) :=
  fun x _ y _ z _ => add_assoc x y z
theorem p189 : ∀ x : ℤ, (-4 + x + (3) = -3 ∧ x + (-4) + (3) = -3) ↔ x = -2 :=
  fun x => by omega
theorem p190 : ¬ (∀ a b : ℝ, b ≠ 0 → (a + ((1 : ℝ) / 1) = a ∧ b * ((0 : ℝ) / 1) = b ∧ ((1 : ℝ) / 1) + a = a ∧ ((0 : ℝ) / 1) * b = b)) :=
  fun h => by have := h 1 1 one_ne_zero; norm_num at this
theorem p191 : ¬ ((-1 : ℝ) + ((-1 : ℝ) / 1) = 0 ∧ (4 : ℝ) * ((1 : ℝ) / 4) = 1) :=
  by norm_num
theorem p192 : ¬ ((5 : ℝ) + ((-5 : ℝ) / 1) = 0 ∧ (4 : ℝ) * ((-4 : ℝ) / 1) = 1) :=
  by norm_num
theorem p193 : (2 : ℝ) + ((-2 : ℝ) / 1) = 0 ∧ (3 : ℝ) * ((1 : ℝ) / 3) = 1 :=
  by norm_num
theorem p194 : ¬ ((∀ x, (fun x y => (![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → Fin 3) x y) 1 x = x ∧ (fun x y => (![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → Fin 3) x y) x 1 = x)) :=
  by decide +kernel
theorem p195 : (∀ x, (fun x y => (![![0, 1, 2, 3], ![1, 3, 0, 2], ![2, 0, 3, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) 0 x = x ∧ (fun x y => (![![0, 1, 2, 3], ![1, 3, 0, 2], ![2, 0, 3, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) x 0 = x) :=
  by decide +kernel
theorem p196 : (∀ x, (fun x y => (![![1, 2, 3, 0], ![2, 3, 0, 1], ![3, 0, 1, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) 3 x = x ∧ (fun x y => (![![1, 2, 3, 0], ![2, 3, 0, 1], ![3, 0, 1, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) x 3 = x) :=
  by decide +kernel
theorem p197 : IstGruppe ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) (fun x y => (![![3, 2, 0, 1], ![2, 3, 1, 0], ![0, 1, 2, 3], ![1, 0, 3, 2]] : Fin 4 → Fin 4 → Fin 4) x y) :=
  gruppe_ja (by decide +kernel)
theorem p198 : (gr 7 [(1, 3), (1, 5), (1, 6), (1, 7), (2, 5), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5)] (by decide)).V.filter (fun v => (gr 7 [(1, 3), (1, 5), (1, 6), (1, 7), (2, 5), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5)] (by decide)).grad v % 2 = 1) = ({3, 7} : Finset ℕ) :=
  by decide +kernel
theorem p199 : (gr 6 [(1, 2), (1, 4), (1, 6), (2, 4), (3, 4), (3, 5), (3, 6), (5, 6)] (by decide)).V.filter (fun v => (gr 6 [(1, 2), (1, 4), (1, 6), (2, 4), (3, 4), (3, 5), (3, 6), (5, 6)] (by decide)).grad v % 2 = 1) = ({1, 3, 4, 6} : Finset ℕ) :=
  by decide +kernel
theorem p200 : (gr 6 [(1, 2), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 5), (4, 6), (5, 6)] (by decide)).V.filter (fun v => (gr 6 [(1, 2), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 5), (4, 6), (5, 6)] (by decide)).grad v % 2 = 1) = ({1, 3, 4, 5} : Finset ℕ) :=
  by decide +kernel
theorem p201 : (gr 4 [(1, 4), (2, 3), (3, 4)] (by decide)).grad 2 = 1 :=
  by decide +kernel
theorem p202 : ¬ ((.inl ({(2, 3), (3, 1), (4, 3), (5, 1), (5, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 3}, {1, 5}, {2, 3}, {3, 4}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p203 : (.inr ({{1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 5}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 5}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p204 : ¬ ((.inr ({{1, 3}, {1, 4}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 3}, {1, 4}, {2, 3}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p205 : ¬ ((.inl ({(2, 4), (2, 5), (3, 4), (3, 5), (4, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 4}, {2, 4}, {2, 5}, {3, 4}, {3, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p206 : (.inr ({{1, 2}, {2, 4}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {2, 4}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p207 : (.inr ({{1, 2}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p208 : (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)).E = ({{1, 3}, {1, 4}, {2, 4}, {3, 4}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p209 : ¬ ((gr 5 [(1, 2), (1, 4), (2, 5), (3, 4), (3, 5), (4, 5)] (by decide)).E = ({{1, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p210 : ¬ ((gr 5 [(1, 2), (1, 4), (2, 3), (2, 5), (3, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 4}, {1, 5}, {2, 3}, {2, 5}, {3, 5}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p211 : ¬ ((gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 5}, {2, 3}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p212 : ¬ ((gr 4 [(1, 2), (1, 3), (1, 4), (2, 3)] (by decide)).E = ({{1, 3}, {1, 4}, {2, 3}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p213 : ¬ ((gr 5 [(1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 5}, {2, 4}, {2, 5}, {3, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p214 : ({3, 5} : Finset ℕ) ∈ (gr 5 [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5)] (by decide)).E :=
  by decide +kernel
theorem p215 : ∀ v ∈ (K 7).V, (K 7).grad v = 6 :=
  fun v hv => (grad_K 7 v (Finset.mem_range.mp hv)).trans (by decide +kernel)
theorem p216 : ∀ v ∈ (gr 6 [(1, 2), (1, 6), (2, 3), (3, 4), (4, 5), (5, 6)] (by decide)).V, (gr 6 [(1, 2), (1, 6), (2, 3), (3, 4), (4, 5), (5, 6)] (by decide)).grad v = 2 :=
  by decide +kernel
theorem p217 : (gr 6 [(1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6)] (by decide)).V.val.map (gr 6 [(1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6)] (by decide)).grad = (([4, 3, 3, 2, 2, 2] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p218 : (gr 4 [(1, 2), (1, 3), (3, 4)] (by decide)).V.val.map (gr 4 [(1, 2), (1, 3), (3, 4)] (by decide)).grad = (([2, 2, 1, 1] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p219 : ¬ (ZnSternFin 15 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ)) :=
  by decide +kernel
theorem p220 : ¬ (ZnSternFin 9 = ({1, 2, 4, 5, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p221 : 4 ∈ ZnSternFin 9 ∧ ∀ y ∈ ZnSternFin 9, (mulMod 9 7 y = 1) ↔ y = 4 :=
  by decide +kernel
theorem p222 : (gr 4 [(1, 2), (2, 3), (2, 4), (3, 4)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 2, 2] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 2, 2] : List ℕ).getD v 0) (by decide +kernel)
theorem p223 : ¬ ((gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)).Eulersch := eulertour_nein _ 2 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)) := ⟨[4, 3, 1, 4, 2], 4, 2, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p224 : (gr 6 [(1, 4), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 4, 4, 1, 4, 4] : List ℕ).getD v 0) (fun v => ([0, 0, 2, 2, 1, 2, 2] : List ℕ).getD v 0) (by decide +kernel)
theorem p225 : (HatOffenenEulerweg (gr 4 [(1, 3), (1, 4), (2, 3), (3, 4)] (by decide)) ∧ ¬ (gr 4 [(1, 3), (1, 4), (2, 3), (3, 4)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 4 [(1, 3), (1, 4), (2, 3), (3, 4)] (by decide)).Eulersch := eulertour_nein _ 2 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 4 [(1, 3), (1, 4), (2, 3), (3, 4)] (by decide)) := ⟨[3, 4, 1, 3, 2], 3, 2, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p226 : (gr 6 [(1, 2), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 4, 2, 2, 2] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 3, 2, 2, 2] : List ℕ).getD v 0) (by decide +kernel)
theorem p227 : ¬ ((gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)] (by decide)).Eulersch := eulertour_nein _ 2 (by decide +kernel)
  have o : ¬ HatOffenenEulerweg (gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)] (by decide)) := offen_nein_drei _ 2 4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  tauto
theorem p228 : (gr 5 [(1, 4), (2, 3), (2, 5), (3, 4), (4, 5)] (by decide)).Bipartit :=
  bipartit_ja (fun v => decide (v ∈ ({4, 2} : Finset ℕ))) (by decide +kernel)
theorem p229 : (gr 7 [(1, 2), (1, 3), (1, 5), (1, 7), (2, 4), (3, 6)] (by decide)).Baum :=
  baum_ja _ (zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 1, 2, 1, 3, 1] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 1, 2, 1, 2, 1] : List ℕ).getD v 0) (by decide +kernel)) (by decide +kernel)
theorem p230 : (gr 6 [(1, 2), (2, 3), (2, 5), (2, 6), (3, 4)] (by decide)).Baum :=
  baum_ja _ (zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 2, 3, 2, 2] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 2, 3, 2, 2] : List ℕ).getD v 0) (by decide +kernel)) (by decide +kernel)
theorem p231 : ∃ A B C : Finset ℕ, (A).card = 10 ∧ (B).card = 10 ∧ (C).card = 10 ∧ (A ∩ B).card = 5 ∧ (A ∩ C).card = 5 ∧ (B ∩ C).card = 5 ∧ (A ∩ B ∩ C).card = 2 ∧ (A ∪ B ∪ C).card = 17 :=
  ⟨({0, 1, 6, 7, 8, 9, 10, 11, 15, 16} : Finset ℕ), ({2, 3, 6, 7, 8, 12, 13, 14, 15, 16} : Finset ℕ), ({4, 5, 9, 10, 11, 12, 13, 14, 15, 16} : Finset ℕ), by decide +kernel⟩
theorem p232 : ∃ A B C : Finset ℕ, (A).card = 11 ∧ (B).card = 13 ∧ (C).card = 14 ∧ (A ∩ B).card = 6 ∧ (A ∩ C).card = 6 ∧ (B ∩ C).card = 6 ∧ (A ∩ B ∩ C).card = 3 ∧ (A ∪ B ∪ C).card = 23 :=
  ⟨({0, 1, 11, 12, 13, 14, 15, 16, 20, 21, 22} : Finset ℕ), ({2, 3, 4, 5, 11, 12, 13, 17, 18, 19, 20, 21, 22} : Finset ℕ), ({6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22} : Finset ℕ), by decide +kernel⟩
theorem p233 : ∃ A B C : Finset ℕ, (A).card = 10 ∧ (B).card = 10 ∧ (C).card = 10 ∧ (A ∩ B).card = 4 ∧ (A ∩ C).card = 4 ∧ (B ∩ C).card = 4 ∧ (A ∩ B ∩ C).card = 1 ∧ (A ∪ B ∪ C).card = 19 :=
  ⟨({0, 1, 2, 9, 10, 11, 12, 13, 14, 18} : Finset ℕ), ({3, 4, 5, 9, 10, 11, 15, 16, 17, 18} : Finset ℕ), ({6, 7, 8, 12, 13, 14, 15, 16, 17, 18} : Finset ℕ), by decide +kernel⟩
theorem p234 : ∃ A B C : Finset ℕ, (A).card = 11 ∧ (B).card = 8 ∧ (C).card = 8 ∧ (A ∩ B).card = 5 ∧ (A ∩ C).card = 5 ∧ (B ∩ C).card = 2 ∧ (A ∩ B ∩ C).card = 1 ∧ (A ∪ B ∪ C).card = 16 :=
  ⟨({0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 15} : Finset ℕ), ({2, 3, 6, 7, 8, 9, 14, 15} : Finset ℕ), ({4, 5, 10, 11, 12, 13, 14, 15} : Finset ℕ), by decide +kernel⟩
theorem p235 : ∀ A B C : Finset ℕ, (A).card = 7 → (B).card = 4 → (A ∩ B).card = 2 → (A ∩ C).card = 4 → (B ∩ C).card = 2 → (A ∩ B ∩ C).card = 1 → (A ∪ B ∪ C).card = 15 → (C).card = 11 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p236 : ∀ A B C : Finset ℕ, (A).card = 4 → (B).card = 9 → (C).card = 6 → (A ∩ B ∩ C).card = 1 → (A ∪ B ∪ C).card = 14 → (A ∩ B).card = (A ∩ C).card → (A ∩ B).card = (B ∩ C).card → (A ∩ B).card = 2 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p237 : ((4) : ℝ) ∈ Set.Icc ((3) : ℝ) ((6) : ℝ) :=
  by norm_num [Set.mem_Icc]
theorem p238 : ¬ (∀ A B : Finset ℕ, (A ∪ B) ∩ (A ∩ B) = ∅) :=
  fun h => by
  have h1 := h {1} {1}
  have h2 := h {1} ∅
  have h3 := h ∅ {1}
  revert h1 h2 h3
  decide
theorem p239 : Fintype.card (Fin 6 × Fin 5 × Fin 4) = 120 :=
  by simp
theorem p240 : ({(2, 1), (2, 3), (3, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)).card = 6 :=
  by decide +kernel
theorem p241 : (2, 1) ∈ ({(2, 1), (2, 3), (3, 1)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p242 : ({(3, 1), (3, 2), (3, 4), (4, 3)} : Finset (ℕ × ℕ)) ⊆ ({(3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ)).powerset, ({(3, 1), (3, 2), (3, 4), (4, 3)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p243 : ∀ t : ℝ, (fun x : ℝ => (x - (3)) / 4) (4 * t + (3)) = t :=
  by intro t; ring
theorem p244 : ∀ x : ℝ, 5 * x + (2) = 12 ↔ x = 2 :=
  by intro x; constructor <;> intro h <;> linarith
theorem p245 : ∀ t : ℝ, (fun x : ℝ => (x - (2)) / 4) (4 * t + (2)) = t :=
  by intro t; ring
theorem p246 : ∃ f : Fin 23 → Fin 6, ∀ c, (Finset.univ.filter (fun x => f x = c)).card < 5 :=
  ⟨fun i => ⟨i.1 % 6, Nat.mod_lt _ (by decide +kernel)⟩, by decide +kernel⟩
theorem p247 : ∀ f : Fin 4 → Fin 2, ∃ c, 2 ≤ (Finset.univ.filter (fun x => f x = c)).card :=
  fun f => by
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := 1) f (by simp)
  exact ⟨c, hc⟩
theorem p248 : ∀ n ∈ Finset.Icc 4 40, n ^ 2 ≥ n + 12 :=
  by decide +kernel
theorem p249 : ∀ n ∈ Finset.Icc 5 40, 2 ^ n > 4 * n :=
  by decide +kernel
theorem p250 : (([[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]] : List (List ℕ)).getD 0 []).sum = 3 :=
  by decide +kernel
theorem p251 : (((Finset.Icc 1 5) ×ˢ (Finset.Icc 1 5)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 2), (1, 4), (2, 4), (2, 5), (3, 5)} : Finset (ℕ × ℕ)))).card = 5 :=
  by decide +kernel
theorem p252 : (((Finset.Icc 1 6) ×ˢ (Finset.Icc 1 6)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 3), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (4, 5), (4, 6), (5, 6)} : Finset (ℕ × ℕ)))).card = 6 :=
  by decide +kernel
theorem p253 : ∃ f : Fin 6 → Fin 3, ∀ e ∈ ([(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (2, 3)] : List (Fin 6 × Fin 6)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p254 : ∃ f : Fin 4 → Fin 2, ∀ e ∈ ([(0, 2), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p255 : ∃ f : Fin 5 → Fin 5, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 1), (0, 4), (1, 0), (1, 3), (2, 4), (3, 1), (3, 4), (4, 0), (4, 2), (4, 3)] : List (Fin 5 × Fin 5))) = decide ((f u, f v) ∈ ([(0, 1), (0, 2), (1, 0), (1, 3), (1, 4), (2, 0), (2, 4), (3, 1), (4, 1), (4, 2)] : List (Fin 5 × Fin 5))) :=
  ⟨![0, 2, 3, 4, 1], by decide +kernel⟩
theorem p256 : ∃ f : Fin 4 → Fin 4, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 2), (1, 2), (1, 3), (2, 0), (2, 1), (3, 1)] : List (Fin 4 × Fin 4))) = decide ((f u, f v) ∈ ([(0, 1), (1, 0), (1, 3), (2, 3), (3, 1), (3, 2)] : List (Fin 4 × Fin 4))) :=
  ⟨![0, 3, 1, 2], by decide +kernel⟩
theorem p257 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.var 0) (.var 1)) : Formel (Fin 2))) = [false, false, false, true] :=
  by decide +kernel
theorem p258 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.var 0) (.und (.var 1) (.und (.var 0) (.var 0)))) : Formel (Fin 2))) = [false, false, false, true] :=
  by decide +kernel
theorem p259 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.und (.var 1) (.var 0)) (.impl (.neg (.var 0)) (.neg (.var 0)))) : Formel (Fin 2))) = [false, false, false, true] :=
  by decide +kernel
theorem p260 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.aequiv (.und (.aequiv (.neg (.var 1)) (.var 1)) (.var 0)) (.var 0)) : Formel (Fin 2))) = [true, true, false, false] :=
  by decide +kernel
theorem p261 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c ≠ 2) ∧ (c ≠ 1 → c ≠ 0)) ↔ c = 0) :=
  by decide +kernel
theorem p262 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c = 1) ∧ (c ≠ 2 → c = 1)) ↔ c = 0) :=
  by decide +kernel
theorem p263 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c = 0) ∧ (c ≠ 0 → c ≠ 1)) ↔ c = 2) :=
  by decide +kernel
theorem p264 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c ≠ 1) ∧ (c ≠ 1 → c = 0)) ↔ c = 2) :=
  by decide +kernel
theorem p265 : ∀ c : Fin 3, ((c ≠ 2 → c ≠ 1) ∧ (c ≠ 0 → c = 1)) ↔ c = 0 :=
  by decide +kernel
theorem p266 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c = 2) ∧ (c ≠ 1 → c ≠ 2)) ↔ c = 1) :=
  by decide +kernel
theorem p267 : ∀ B : Fin 3 → Bool, wert B ((.und (.und (.var 0) (.var 1)) (.oder (.var 1) (.var 2))) : Formel (Fin 3)) = wert B ((.und (.und (.var 0) (.var 1)) (.oder (.var 1) (.var 2))) : Formel (Fin 3)) :=
  by decide +kernel
theorem p268 : wert ![false, false] ((.und (.var 0) (.var 1)) : Formel (Fin 2)) = false :=
  by decide +kernel
theorem p269 : ((Finset.Icc 1 20).filter (fun x => (IsSquare x))).card = 4 :=
  by decide +kernel
theorem p270 : ((Finset.Icc 1 20).filter (fun x => ((2 ∣ x) ∧ (2 ∣ x)))).card = 10 :=
  by decide +kernel
theorem p271 : ((Finset.Icc 1 36).filter (fun x => ((5 ∣ x) ∧ (2 ∣ x)))).card = 3 :=
  by decide +kernel
theorem p272 : (Finset.powersetCard 4 (Finset.range 9)).card = 126 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p273 : ((Finset.Icc 1 24).filter (fun x => 5 ∣ x ∨ 2 ∣ x)).card = 14 :=
  by decide +kernel
theorem p274 : ((Finset.Icc 1 14).image (fun x => (Finset.Icc 1 14).filter (fun y => y % 4 = x % 4))).card = 4 :=
  by decide +kernel
theorem p275 : ((Finset.Icc 1 14).image (fun x => (Finset.Icc 1 14).filter (fun y => y % 3 = x % 3))).card = 3 :=
  by decide +kernel
theorem p276 : ¬ (Function.Injective (fun x : ℕ+ => 2 * x) ∧ Function.Surjective (fun x : ℕ+ => 2 * x)) :=
  by
  first
  | exact fun h => absurd h.1 (fun a b h => mul_left_cancel h)
  | exact fun h => absurd h.2 (fun h => by
  obtain ⟨x, hx⟩ := h 1
  have h1 := congrArg PNat.val hx
  simp only [PNat.mul_coe, PNat.one_coe, PNat.val_ofNat] at h1
  omega)
theorem p277 : ¬ (Function.Surjective (fun x : ℝ => x ^ 2)) :=
  fun h => by obtain ⟨x, hx⟩ := h (-1); simp only at hx; nlinarith [sq_nonneg x]
theorem p278 : ¬ (∀ a b : ℤ, 1 ≤ a → 1 ≤ b → (a < a)) :=
  fun h => absurd (h 1 1 (by decide) (by decide)) (by decide)
theorem p279 : klasse (kongruent 5) 5 = {y | ∃ i : ℤ, y = 0 + 5 * i} :=
  klasse_liste (by decide +kernel)
theorem p280 : klasse (kongruent 6) 9 = {y | ∃ i : ℤ, y = 3 + 6 * i} :=
  klasse_liste (by decide +kernel)
theorem p281 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ x < 9 ∧ z = 9 * x} = {x : ℕ | 1 ≤ x ∧ 9 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 81
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 729, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p282 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = x + x} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 7, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p283 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ 1 < x ∧ z = 2 * x + 1} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 7, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p284 : ¬ (Aequivalent ((.und (.var 0) (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.oder (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p285 : 2 ^ 13 > 13 ^ 2 :=
  by decide
theorem p286 : 2 ^ 27 > 27 ^ 2 :=
  by decide
theorem p287 : 2 ^ 41 > 41 ^ 2 :=
  by decide
theorem p288 : 2 ^ 55 > 55 ^ 2 :=
  by decide
theorem p289 : 2 ^ 69 > 69 ^ 2 :=
  by decide
theorem p290 : 2 ^ 83 > 83 ^ 2 :=
  by decide
theorem p291 : 2 ^ 97 > 97 ^ 2 :=
  by decide
theorem p292 : ¬ ∀ n : ℤ, 1 ≤ n → (8 : ℤ) ∣ n ^ 2 + n :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p293 : ¬ ∀ n : ℤ, 1 ≤ n → (5 : ℤ) ∣ n * (n + 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p294 : ¬ SicherNachbarn 8 8 :=
  fun h => absurd (h ((Finset.range 8).image (fun i => 2 * i + 1)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem p295 : rekursion 3 2 (0) 3 = 24 :=
  by decide +kernel
theorem p296 : rekursion 1 1 (0) 3 = 1 :=
  by decide +kernel
theorem p297 : rekursion 0 1 (2) 3 = 6 :=
  by decide +kernel
theorem p298 : rekursion 1 2 (0) 2 = 4 :=
  by decide +kernel
theorem p299 : rekursion 2 1 (1) 3 = 5 :=
  by decide +kernel
theorem p300 : fibAb 1 3 4 = 11 :=
  by decide +kernel
theorem p301 : ∀ x ∈ Finset.Ico (0 : ℤ) 6, ∀ y ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (a + b) % 6) x y = (fun a b : ℤ => (a + b) % 6) y x :=
  by decide +kernel
theorem p302 : ∀ x ∈ Finset.Ico (0 : ℤ) 6, ∀ y ∈ Finset.Ico (0 : ℤ) 6, ∀ z ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (a + b) % 6) ((fun a b : ℤ => (a + b) % 6) x y) z = (fun a b : ℤ => (a + b) % 6) x ((fun a b : ℤ => (a + b) % 6) y z) :=
  by decide +kernel
theorem p303 : 1 ∈ Finset.Ico (0 : ℤ) 5 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 5, (∀ x ∈ Finset.Ico (0 : ℤ) 5, (fun a b : ℤ => (a * b) % 5) x y = x ∧ (fun a b : ℤ => (a * b) % 5) y x = x) ↔ y = 1 :=
  by decide +kernel
theorem p304 : 1 ∈ Finset.Ico (0 : ℤ) 7 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 7, (∀ x ∈ Finset.Ico (0 : ℤ) 7, (fun a b : ℤ => (a + b + 6) % 7) x y = x ∧ (fun a b : ℤ => (a + b + 6) % 7) y x = x) ↔ y = 1 :=
  by decide +kernel
theorem p305 : ¬ (IstGruppe (Zn 10 \ {0}) (mulMod 10)) :=
  zn_ohne_null_nicht (a := 2) (b := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem p306 : IstGruppe (Zn 2 \ {0}) (mulMod 2) :=
  zn_ohne_null_prim (by norm_num)
theorem p307 : IstKoerper (Zn 13) (addMod 13) (mulMod 13) 0 :=
  (zp_koerper_iff 13 (by decide)).2 (by norm_num)
theorem p308 : 4 ^ 2 % 11 = 5 :=
  by decide +kernel
theorem p309 : ¬ HatInverse (Set.univ : Set ℕ) (· * ·) :=
  fun ⟨e, _, hn, hi⟩ => by
  have he := (hn 1 trivial).1
  obtain ⟨y, hy, h1, h2⟩ := hi 0 trivial
  try simp only at he h1
  simp only [mul_one, zero_mul] at he h1; omega
theorem p310 : ¬ (gr 3 [(1, 2), (1, 3), (2, 3)] (by decide)).Bipartit :=
  bipartit_nein _ [1, 2, 3, 1] 1 ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
theorem p311 : 10 ∈ ZnSternFin 11 ∧ ∀ y ∈ ZnSternFin 11, (mulMod 11 10 y = 1) ↔ y = 10 :=
  by decide +kernel
theorem p312 : 5 ∈ ZnSternFin 13 ∧ ∀ y ∈ ZnSternFin 13, (mulMod 13 8 y = 1) ↔ y = 5 :=
  by decide +kernel
theorem p313 : ¬ ∀ n ≥ 1, 2 ^ n > n ^ 2 :=
  fun h => absurd (h 2 (by norm_num)) (by norm_num)
theorem p314 : ¬ (Aequivalent ((.impl (.var 1) (.var 0)) : Formel (Fin 2)) ((.und (.var 1) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p315 : ¬ (Aequivalent ((.impl (.und (.neg (.var 0)) (.neg (.var 2))) (.var 1)) : Formel (Fin 3)) ((.impl (.impl (.neg (.var 0)) (.neg (.var 2))) (.var 1)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p316 : ¬ (Aequivalent ((.impl (.und (.neg (.var 0)) (.neg (.var 2))) (.var 1)) : Formel (Fin 3)) ((.oder (.und (.neg (.var 0)) (.neg (.var 2))) (.var 1)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p317 : ¬ (Aequivalent ((.impl (.und (.neg (.var 0)) (.neg (.var 1))) (.var 2)) : Formel (Fin 3)) ((.impl (.oder (.neg (.var 0)) (.neg (.var 1))) (.var 2)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p318 : ¬ (Aequivalent ((.impl (.var 1) (.var 0)) : Formel (Fin 2)) ((.impl (.var 1) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p319 : ¬ (Aequivalent ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) ((.und (.var 1) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p320 : ¬ (Aequivalent ((.aequiv (.neg (.var 1)) (.var 0)) : Formel (Fin 2)) ((.und (.var 1) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p321 : ¬ (Aequivalent ((.impl (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.impl (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p322 : ¬ (Aequivalent ((.impl (.und (.neg (.var 1)) (.neg (.var 0))) (.var 2)) : Formel (Fin 3)) ((.aequiv (.und (.var 0) (.var 2)) (.neg (.var 1))) : Formel (Fin 3))) :=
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
