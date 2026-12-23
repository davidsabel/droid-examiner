import PruefVorspann
set_option maxRecDepth 100000
set_option linter.all false
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel DiskreteStrukturen.Relationen DiskreteStrukturen.Beweise
open DiskreteStrukturen.Algebra DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph Pruef
theorem p0 : wert ![true, true] ((.impl (.var 1) (.neg (.var 0))) : Formel (Fin 2)) = false :=
  by decide +kernel
theorem p1 : wert ![false, false] ((.oder (.neg (.var 1)) (.und (.var 0) (.var 1))) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p2 : ∀ B : Fin 2 → Bool, wert B ((.impl (.und (.var 0) (.var 1)) (.aequiv (.neg (.var 0)) (.var 1))) : Formel (Fin 2)) = true ↔ B ∈ ({![false, false], ![false, true], ![true, false]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p3 : ∀ B : Fin 2 → Bool, wert B ((.aequiv (.oder (.neg (.var 1)) (.var 0)) (.und (.var 1) (.var 0))) : Formel (Fin 2)) = true ↔ B ∈ ({![false, true], ![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p4 : wert ![true, true] ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p5 : ¬ ((∀ x ∈ ({1, 2, 8, 9} : Finset ℕ), (¬ (2 ∣ x)))) :=
  by decide +kernel
theorem p6 : (∃ x ∈ ({2, 4, 6, 7} : Finset ℕ), (x ≠ 4)) :=
  by decide +kernel
theorem p7 : modelle ((.impl (.und (.var 2) (.var 0)) (.aequiv (.var 0) (.var 1))) : Formel (Fin 3)) = 7 :=
  by decide +kernel
theorem p8 : ¬ (Aequivalent ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.impl (.und (.var 0) (.neg (.var 0))) (.oder (.var 1) (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p9 : ¬ (Aequivalent ((.neg (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.und (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p10 : ¬ (Aequivalent ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.oder (.und (.neg (.var 1)) (.neg (.var 0))) (.neg (.neg (.var 0)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p11 : ¬ (Aequivalent ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.und (.oder (.neg (.var 0)) (.var 1)) (.oder (.var 1) (.neg (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p12 : ¬ (Vollstaendig ∅ ∅ {jUnd, jOder}) :=
  nicht_voll_wahr (by simp) (by simp) (by simp [jNicht, jUnd, jOder, jImpl, jAequiv, jNand, jNor, semNeg, semUnd, semOder, semImpl, semAequiv])
theorem p13 : ¬ (¬ (Vollstaendig ∅ ∅ {jNand})) :=
  not_not_intro voll_nand
theorem p14 : Aequivalent ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) ((.neg (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p15 : ¬ Erfuellbar ((.und (.und (.und (.neg (.var 1)) (.var 0)) (.und (.var 1) (.neg (.var 1)))) (.neg (.neg (.var 1)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p16 : Erfuellbar ((.aequiv (.und (.impl (.neg (.var 0)) (.var 0)) (.aequiv (.var 1) (.var 1))) (.var 1)) : Formel (Fin 2)) ∧ ¬ Tautologie ((.aequiv (.und (.impl (.neg (.var 0)) (.var 0)) (.aequiv (.var 1) (.var 1))) (.var 1)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p17 : Tautologie ((.oder (.oder (.var 1) (.impl (.var 0) (.var 1))) (.und (.var 0) (.impl (.neg (.var 0)) (.neg (.var 1))))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p18 : ¬ (¬ Erfuellbar ((.oder (.und (.var 0) (.oder (.neg (.var 0)) (.neg (.var 1)))) (.oder (.var 1) (.aequiv (.var 0) (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p19 : Tautologie ((.impl (.und (.impl (.var 0) (.var 1)) (.neg (.var 1))) (.neg (.var 0))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p20 : (∀ x ∈ ({0, 1, 2, 3, 4} : Finset ℕ), (∃ y ∈ ({0, 1, 2, 3, 4} : Finset ℕ), (3 ∣ (x + y)))) :=
  by decide +kernel
theorem p21 : ¬ (((∀ x ≥ 1, (2 ∣ x)) ∧ (∀ x ≥ 1, (¬ 2 ∣ x)))) :=
  fun h => absurd (h.1 1 (by decide)) (by decide)
theorem p22 : ∀ (α : Type) (P : α → α → Prop), ((¬ (∀ x, ∃ y, P x y)) ↔ (∃ x, ∀ y, ¬ P x y)) :=
  fun α P => by simp only [not_forall, not_exists]
theorem p23 : ¬ ∀ P : Fin 2 → Fin 2 → Bool, ((¬ (∀ x, ∀ y, (P x y = true))) ↔ (∃ x, ∀ y, ¬ (P x y = true))) :=
  by decide +kernel
theorem p24 : ((Finset.Icc 1 36).filter (fun x => (¬ (2 ∣ x)))).card = 18 :=
  by decide +kernel
theorem p25 : ¬ ((.inl 8 : ℕ ⊕ Finset ℕ) ∈ ({.inl 1, .inl 2, .inl 3, .inl 7} : Finset (ℕ ⊕ Finset ℕ))) :=
  by decide +kernel
theorem p26 : ({.inr (∅ : Finset (ℕ ⊕ Finset ℕ)), .inr ({.inr (∅ : Finset ℕ)} : Finset (ℕ ⊕ Finset ℕ))} : Finset (ℕ ⊕ Finset (ℕ ⊕ Finset ℕ))).card = 2 :=
  by first | decide +kernel | simp [Finset.pair_comm]
theorem p27 : ¬ (({1, 3, 6, 8, 9} : Finset ℕ) ∪ ({3, 4, 5, 6, 9} : Finset ℕ) = ({1, 8} : Finset ℕ)) :=
  by decide +kernel
theorem p28 : ¬ (({1, 5, 6, 8, 9} : Finset ℕ) ∩ ({3, 5, 6, 8} : Finset ℕ) = ({1, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p29 : ¬ (({3, 6} : Finset ℕ) ∩ ({1, 3, 4, 7, 8} : Finset ℕ) = ({1, 4, 7, 8} : Finset ℕ)) :=
  by decide +kernel
theorem p30 : ¬ (({3, 5, 7, 9} : Finset ℕ) \ ({5, 6, 7, 8, 9} : Finset ℕ) = ({6, 8} : Finset ℕ)) :=
  by decide +kernel
theorem p31 : ¬ (({4, 7, 9} : Finset ℕ) ∪ ({5, 7, 8} : Finset ℕ) = ({5, 8} : Finset ℕ)) :=
  by decide +kernel
theorem p32 : ¬ (({1, 3, 7, 9} : Finset ℕ) ∪ ({1, 2, 4, 7, 9} : Finset ℕ) = ({1, 7, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p33 : 4 ∈ ({4, 6, 7, 9} : Finset ℕ) :=
  by decide +kernel
theorem p34 : ({3, 4, 6, 7, 9} : Finset ℕ) \ ({2, 3, 4} : Finset ℕ) = ({6, 7, 9} : Finset ℕ) :=
  by decide +kernel
theorem p35 : ((({3, 7, 8} : Finset ℕ) ∪ ({1, 3, 4, 5, 7, 9} : Finset ℕ)) ∩ ({2, 5, 6, 8, 9} : Finset ℕ)).card = 3 :=
  by decide +kernel
theorem p36 : (((Finset.Icc 1 10) \ ({3, 4, 5, 6} : Finset ℕ)) ∩ ({4, 5, 6, 7, 8, 9} : Finset ℕ)).card = 3 :=
  by decide +kernel
theorem p37 : ¬ ∀ A B C U : Finset ℕ, A ∪ (B ∩ C) = (A ∪ B) ∩ C :=
  fun h => absurd (h ({0} : Finset ℕ) (∅ : Finset ℕ) (∅ : Finset ℕ) {0, 1, 2, 3, 4}) (by decide)
theorem p38 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (x ∈ A ∩ B ↔ (∀ y, y ∈ A ↔ y ∈ B)) :=
  by decide +kernel
theorem p39 : (({3, 6} : Finset ℕ) ×ˢ ({1, 8} : Finset ℕ)).card = 4 :=
  by decide +kernel
theorem p40 : (({2, 5, 6} : Finset ℕ) ×ˢ ({1, 6} : Finset ℕ)).card = 6 :=
  by decide +kernel
theorem p41 : ¬ ((2, 199) ∈ ({2, 4} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ)) :=
  by decide +kernel
theorem p42 : ¬ ((3, 200) ∈ ({1, 2} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p43 : ¬ ((3, 201) ∈ ({3, 4} : Finset ℕ) ×ˢ ({197, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p44 : ¬ ((198, 5) ∈ ({4, 5} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ)) :=
  by decide +kernel
theorem p45 : ¬ ((3, 200) ∈ ({3, 4} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p46 : ∀ A B : Finset ℕ, A.card = 2 → B.card = 4 → (A ∩ B).card = 2 → (A ∩ B).powerset.card = 4 :=
  by intro A B ha hb hc; have h := hc; rw [Finset.card_powerset, h]; norm_num
theorem p47 : ∀ A B : Finset ℕ, A.card = 2 → B.card = 3 → (A ×ˢ B).powerset.card = 64 :=
  by intro A B ha hb; rw [Finset.card_powerset, Finset.card_product, ha, hb]; norm_num
theorem p48 : ¬ ((((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 0))) ∪ (((Finset.range 8).filter (fun m => m.testBit 1)) \ ((Finset.range 8).filter (fun m => m.testBit 2)))) = ({5, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p49 : ¬ ((((Finset.range 8).filter (fun m => m.testBit 1)) ∩ ((Finset.range 8).filter (fun m => m.testBit 2))) = ({3, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p50 : ¬ ((((Finset.range 4) \ ((Finset.range 4).filter (fun m => m.testBit 0))) ∩ ((Finset.range 4).filter (fun m => m.testBit 1))) = ({1} : Finset ℕ)) :=
  by decide +kernel
theorem p51 : ¬ ((((Finset.range 8).filter (fun m => m.testBit 1)) \ (((Finset.range 8).filter (fun m => m.testBit 2)) \ ((Finset.range 8).filter (fun m => m.testBit 0)))) = ({0, 1, 2, 4, 5, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p52 : ¬ (((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1))) = ({3, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p53 : ¬ ((((Finset.range 8).filter (fun m => m.testBit 0)) ∩ ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({3} : Finset ℕ)) :=
  by decide +kernel
theorem p54 : ((Finset.range 4) \ (((Finset.range 4).filter (fun m => m.testBit 1)) \ ((Finset.range 4).filter (fun m => m.testBit 0)))) = ({0, 1, 3} : Finset ℕ) :=
  by decide +kernel
theorem p55 : ({1, 2, 3, 4, 5, 6} : Finset ℕ).powerset.card = 64 :=
  (Finset.card_powerset _).trans (by decide +kernel)
theorem p56 : ∀ A B : Finset ℕ, A.card = 10 → B.card = 7 → (A ∩ B).card = 5 → (A ∪ B).card = 12 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p57 : ∀ A B : Finset ℕ, A.card = 10 → B.card = 9 → (A ∩ B).card = 3 → (A ∪ B).card = 16 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p58 : ∀ A B : Finset ℕ, A.card = 9 → B.card = 9 → (A ∩ B).card = 3 → (A ∪ B).card = 15 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p59 : ∀ A B C : Finset ℕ, ((A ∪ B ∪ C).card : ℤ) = A.card + B.card + C.card + (-1) * ((A ∩ B).card + (A ∩ C).card + (B ∩ C).card) + (1) * (A ∩ B ∩ C).card :=
  fun A B C => by have := DiskreteStrukturen.Mengen.summenformel_drei A B C; linarith
theorem p60 : ∀ s ∈ ([1] : List ℤ), (-1 : ℤ) ^ (({0, 1, 2} : Finset (Fin 3)).card + 1) = s :=
  by decide +kernel
theorem p61 : ∃ A B : Finset ℕ, A.card = 5 ∧ B.card = 6 ∧ (A ∩ B).card = 2 :=
  ⟨Finset.range 5, Finset.Ico 3 9, by decide +kernel⟩
theorem p62 : ∃ A B : Finset ℕ, A.card = 13 ∧ B.card = 14 ∧ (A ∩ B).card = 5 :=
  ⟨Finset.range 13, Finset.Ico 8 22, by decide +kernel⟩
theorem p63 : ∃ A B : Finset ℕ, A.card = 6 ∧ B.card = 4 ∧ (A ∩ B).card = 1 :=
  ⟨Finset.range 6, Finset.Ico 5 9, by decide +kernel⟩
theorem p64 : ((Finset.Icc 1 20).filter (fun x => 3 ∣ x ∨ 2 ∣ x)).card = 13 :=
  by decide +kernel
theorem p65 : ¬ (symmetrisch (({(0, 0), (0, 2), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3))) :=
  fun h => absurd ((symmetrisch_coe _).1 h) (by decide +kernel)
theorem p66 : ((Finset.Icc 1 12).image (fun x => (Finset.Icc 1 12).filter (fun y => y % 2 = x % 2))).card = 2 :=
  by decide +kernel
theorem p67 : ((Finset.Icc 1 7 ×ˢ Finset.Icc 1 7).filter (fun p => (2 ∣ (p.1 + p.2)))).card = 25 :=
  by decide +kernel
theorem p68 : injektiv (![2, 0, 3, 1] : Fin 4 → Fin 4) :=
  by decide +kernel
theorem p69 : Function.Injective (fun x : ℤ => x + 1) ∧ Function.Surjective (fun x : ℤ => x + 1) :=
  ⟨fun a b h => by simp only at h; omega, fun y => ⟨y - 1, by simp only; ring⟩⟩
theorem p70 : ¬ (abzaehlbar (Set ℕ)) :=
  ueberabzaehlbare_mengen.2.2.1
theorem p71 : ¬ (komp (({(1000, 2), (1000, 3), (1001, 1), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1006), (3, 1004), (3, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1000, 1006), (1001, 1003), (1001, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p72 : komp (({(1001, 4), (1002, 1), (1002, 2), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1004), (1, 1006), (2, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1002, 1004), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p73 : ¬ (komp (({(1000, 2), (1001, 1), (1001, 3), (1001, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1003), (4, 1006), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1001, 1005), (1001, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p74 : ¬ (komp (({(1000, 1), (1000, 2), (1001, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (1, 1005), (2, 1005), (3, 1003), (4, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1004), (1000, 1005), (1001, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p75 : komp (({(1000, 2), (1001, 1), (1001, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (2, 1004), (2, 1005), (2, 1006), (5, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1000, 1005), (1000, 1006), (1001, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p76 : komp (({(1001, 1), (1001, 4), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (1, 1006), (3, 1004), (4, 1006), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1001, 1004), (1001, 1006), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p77 : (1001, 1004) ∈ komp (({(1000, 1), (1000, 2), (1001, 2), (1001, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1004), (2, 1004), (4, 1004), (5, 1003), (5, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p78 : (komp (({(1000, 1), (1001, 1), (1001, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (2, 1003), (2, 1004), (2, 1006), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 4 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p79 : ∀ a b c d e f : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ e → 1 ≤ f → (a + b ≤ c + d) → (c + d ≤ e + f) → (a + b ≤ e + f) :=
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
theorem p80 : ¬ (((4 : ℤ) * (5 : ℤ) = (4 : ℤ) * (2 : ℤ))) :=
  by decide +kernel
theorem p81 : ¬ ((({(4 : ℤ), (6 : ℤ)} : Finset ℤ) = {(1 : ℤ), (7 : ℤ)})) :=
  by decide +kernel
theorem p82 : ((5 : ℤ) * (2 : ℤ) = (2 : ℤ) * (5 : ℤ)) :=
  by decide +kernel
theorem p83 : ¬ (((3 : ℤ) + 2 * (6 : ℤ) = (3 : ℤ) + 2 * (7 : ℤ))) :=
  by decide +kernel
theorem p84 : ((2 : ℤ) + (4 : ℤ) = (4 : ℤ) + (2 : ℤ)) :=
  by decide +kernel
theorem p85 : ¬ (((5 : ℤ) + (5 : ℤ) = (7 : ℤ) + (4 : ℤ))) :=
  by decide +kernel
theorem p86 : ¬ (umkehr (({(1, 2), (3, 1), (3, 2), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (2, 1), (2, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p87 : ¬ (umkehr (({(1, 4), (2, 3), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (2, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p88 : ¬ (umkehr (({(3, 4), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (3, 4), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p89 : ¬ (umkehr (({(1007, 1008), (1009, 1016), (1011, 1015)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1007, 1008), (1011, 1015), (1016, 1009)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p90 : umkehr (({(1, 3), (2, 3), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (2, 4), (3, 1), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p91 : (3, 1) ∈ umkehr (({(1, 3), (3, 2), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p92 : ¬ ((2, 3) ∈ umkehr (({(2, 3), (2, 4), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p93 : ¬ (komp (({(2, 2), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (2, 4), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p94 : komp (({(1, 4), (2, 4), (3, 3), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 4), (2, 4), (3, 3), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (2, 1), (3, 3), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p95 : ¬ (komp (({(2, 2), (3, 1), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (3, 1), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (3, 2), (4, 1), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p96 : ¬ (komp (({(3, 3), (3, 4), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(3, 3), (3, 4), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(3, 3), (3, 4), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p97 : ¬ (komp (({(1, 1), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p98 : ¬ ((1002, 4) ∈ ({(1000, 4), (1001, 2), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (4, 1004) ∈ ({(1, 1003), (1, 1004), (5, 1003), (5, 1004)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p99 : ¬ ((1001, 2) ∈ ({(1000, 1), (1000, 3), (1001, 3), (1001, 4)} : Finset (ℕ × ℕ)) ∧ (2, 1003) ∈ ({(1, 1003), (1, 1006), (3, 1003), (4, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p100 : ¬ ((1000, 3) ∈ ({(1000, 2), (1000, 3), (1002, 2)} : Finset (ℕ × ℕ)) ∧ (3, 1006) ∈ ({(1, 1006), (2, 1003), (2, 1006), (4, 1003), (5, 1005)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p101 : ¬ ((1000, 1) ∈ ({(1000, 1), (1000, 4), (1001, 3), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (1, 1003) ∈ ({(1, 1004), (4, 1003), (4, 1004), (5, 1005), (5, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p102 : ¬ ((1001, 1) ∈ ({(1000, 4), (1001, 1), (1001, 4), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (1, 1003) ∈ ({(0, 1004), (2, 1003), (3, 1004), (3, 1006), (4, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p103 : ¬ ((1002, 2) ∈ ({(1002, 1), (1002, 2), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (2, 1004) ∈ ({(0, 1004), (0, 1005), (1, 1004), (3, 1003), (5, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p104 : ¬ ((39 : ℤ) % 5 = 6) :=
  by decide +kernel
theorem p105 : ¬ ((60 : ℤ) % 8 = 6) :=
  by decide +kernel
theorem p106 : ¬ ((-20 : ℤ) % 2 = 2) :=
  by decide +kernel
theorem p107 : ¬ ((51 : ℤ) % 2 = 0) :=
  by decide +kernel
theorem p108 : (-8 : ℤ) % 5 = 2 :=
  by decide +kernel
theorem p109 : klasse (kongruent 6) (9) = klasse (kongruent 6) (-15) :=
  (klassen_gleich _ _ _).2 (by decide +kernel)
theorem p110 : ¬ (klasse (kongruent 4) (28) = klasse (kongruent 4) (33)) :=
  fun h => absurd ((klassen_gleich _ _ _).1 h) (by decide +kernel)
theorem p111 : klasse (kongruent 6) 7 = {y | ∃ i : ℤ, y = 1 + 6 * i} :=
  klasse_liste (by decide +kernel)
theorem p112 : ¬ (klasse (kongruent 5) 7 = {y | ∃ i : ℤ, y = 1 + 5 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p113 : klasse (kongruent 4) 6 = {y | ∃ i : ℤ, y = 2 + 4 * i} :=
  klasse_liste (by decide +kernel)
theorem p114 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(1, 5), (1, 6), (2, 3), (2, 4), (3, 4), (5, 6)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(1, 5), (1, 6), (2, 3), (2, 4), (3, 4), (5, 6)} : Finset (ℕ × ℕ)))))).card = 2) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(1, 5), (1, 6), (2, 3), (2, 4), (3, 4), (5, 6)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(1, 5), (1, 6), (2, 3), (2, 4), (3, 4), (5, 6)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(1, 5), (1, 6), (2, 3), (2, 4), (3, 4), (5, 6)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(1, 5), (1, 6), (2, 3), (2, 4), (3, 4), (5, 6)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(1, 5), (1, 6), (2, 3), (2, 4), (3, 4), (5, 6)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(1, 5), (1, 6), (2, 3), (2, 4), (3, 4), (5, 6)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p115 : ¬ (bijektiv (![2, 0, 2, 0] : Fin 4 → Fin 4)) :=
  by decide +kernel
theorem p116 : ¬ (surjektiv (![3, 4, 2, 4] : Fin 4 → Fin 5)) :=
  by decide +kernel
theorem p117 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ x < 2 ∧ z = 2 * x} = {x : ℕ | 1 ≤ x ∧ 2 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 4
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 8, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p118 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 2, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p119 : ¬ ({x : ℕ | 1 ≤ x ∧ x < 8} = {x : ℕ | 1 ≤ x ∧ 8 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 8, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p120 : ¬ (Aequivalent ((.impl (.var 0) (.neg (.var 0))) : Formel (Fin 2)) ((.neg (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p121 : ¬ (Aequivalent ((.oder (.und (.var 0) (.var 1)) (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.var 1) : Formel (Fin 2))) :=
  by decide +kernel
theorem p122 : (fun k : ℕ => k + 3) 10 = 13 :=
  by decide +kernel
theorem p123 : 40 ∈ ({40, 41, 44, 49, 56, 65, 76, 81, 82, 84, 87, 89, 91, 96} : Finset ℕ) :=
  by decide +kernel
theorem p124 : Nat.Prime (13 ^ 2 + 13 + 41) :=
  by norm_num
theorem p125 : Nat.Prime (27 ^ 2 + 27 + 41) :=
  by norm_num
theorem p126 : ¬ Nat.Prime (41 ^ 2 + 41 + 41) :=
  by intro h; have := h.eq_one_or_self_of_dvd 41 (by norm_num); norm_num at this
theorem p127 : Nat.Prime (55 ^ 2 + 55 + 41) :=
  by norm_num
theorem p128 : Nat.Prime (69 ^ 2 + 69 + 41) :=
  by norm_num
theorem p129 : Nat.Prime (83 ^ 2 + 83 + 41) :=
  by norm_num
theorem p130 : Nat.Prime (97 ^ 2 + 97 + 41) :=
  by norm_num
theorem p131 : ¬ (Nat.factorial 11 < 3 ^ 11) :=
  by decide
theorem p132 : ¬ (Nat.factorial 25 < 3 ^ 25) :=
  by decide
theorem p133 : ¬ (Nat.factorial 39 < 3 ^ 39) :=
  by decide
theorem p134 : ¬ (Nat.factorial 53 < 3 ^ 53) :=
  by decide
theorem p135 : ¬ (Nat.factorial 67 < 3 ^ 67) :=
  by decide
theorem p136 : ¬ (Nat.factorial 81 < 3 ^ 81) :=
  by decide
theorem p137 : ¬ (Nat.factorial 95 < 3 ^ 95) :=
  by decide
theorem p138 : (8 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p139 : (22 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p140 : (36 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p141 : (50 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p142 : (64 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p143 : (78 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p144 : (92 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p145 : ¬ Nat.Prime (2 ^ 5 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p146 : ¬ Nat.Prime (2 ^ 19 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p147 : ¬ Nat.Prime (2 ^ 33 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p148 : ¬ Nat.Prime (2 ^ 47 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p149 : ¬ Nat.Prime (2 ^ 61 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p150 : ¬ Nat.Prime (2 ^ 75 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p151 : ¬ Nat.Prime (2 ^ 89 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p152 : Nat.Prime (2 ^ 2 - 2 + 11) :=
  by norm_num
theorem p153 : Nat.Prime (16 ^ 2 - 16 + 11) :=
  by norm_num
theorem p154 : Nat.Prime (30 ^ 2 - 30 + 11) :=
  by norm_num
theorem p155 : ¬ Nat.Prime (44 ^ 2 - 44 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p156 : ¬ Nat.Prime (58 ^ 2 - 58 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 31 (by norm_num); norm_num at this
theorem p157 : ¬ Nat.Prime (72 ^ 2 - 72 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 47 (by norm_num); norm_num at this
theorem p158 : Nat.Prime (86 ^ 2 - 86 + 11) :=
  by norm_num
theorem p159 : (euklidZeile 135 20 2).2 = 5 :=
  by decide +kernel
theorem p160 : (euklidZeile 87 75 1).1 / (euklidZeile 87 75 1).2 = 6 :=
  by decide +kernel
theorem p161 : (euklidZeile 50 38 1).1 / (euklidZeile 50 38 1).2 = 3 :=
  by decide +kernel
theorem p162 : Nat.gcd 104 72 = 8 :=
  by decide +kernel
theorem p163 : Nat.gcd 100 15 = 5 :=
  by decide +kernel
theorem p164 : {y : ℤ | ∃ n : ℤ, n ^ 3 % (3 : ℕ) = y} = (({0, 1, 2} : Finset ℤ) : Set ℤ) :=
  reste_gleich (by decide) (by decide +kernel)
theorem p165 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (4 : ℕ) = y} = (({0, 1, 2} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p166 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({0, 3, 4, 7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p167 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (5 : ℕ) = y} = (({1, 3, 4} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p168 : ∀ n : ℤ, (6 : ℤ) ∣ n ^ 3 - n :=
  fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp (by
  push_cast
  generalize (n : ZMod 6) = x
  revert x; decide)
theorem p169 : ¬ Sicher 4 4 12 :=
  sicher_nicht (fun x => ⟨x.1 % 4, Nat.mod_lt _ (by decide)⟩) (by decide +kernel)
theorem p170 : ¬ (∀ n ≥ 1, summe (fun i => 2 * i - 1) n = n * (n + 1)) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p171 : ¬ (∀ n ≥ 1, summe (fun i => i) n = 2 ^ n - 1) :=
  fun h => absurd (h 3 (by decide)) (by decide)
theorem p172 : summe (fun i => i) 3 = 6 :=
  by decide +kernel
theorem p173 : rekursion 1 1 (-1) 3 = -2 :=
  by decide +kernel
theorem p174 : fibAb 2 1 4 = 7 :=
  by decide +kernel
theorem p175 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 4, ∀ y ∈ Finset.Ico (0 : ℤ) 4, ∀ z ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => (2 * a + b) % 4) ((fun a b : ℤ => (2 * a + b) % 4) x y) z = (fun a b : ℤ => (2 * a + b) % 4) x ((fun a b : ℤ => (2 * a + b) % 4) y z)) :=
  by decide +kernel
theorem p176 : 5 ∈ Finset.Ico (0 : ℤ) 9 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 9, (∀ x ∈ Finset.Ico (0 : ℤ) 9, (fun a b : ℤ => (a + b + 4) % 9) x y = x ∧ (fun a b : ℤ => (a + b + 4) % 9) y x = x) ↔ y = 5 :=
  by decide +kernel
theorem p177 : 12 ∈ Finset.Ico 1 13 ∧ ∀ y ∈ Finset.Ico 1 13, (mulMod 13 12 y = 1 ∧ mulMod 13 y 12 = 1) ↔ y = 12 :=
  by decide +kernel
theorem p178 : 5 ∈ Finset.range 8 ∧ ∀ y ∈ Finset.range 8, (addMod 8 3 y = 0 ∧ addMod 8 y 3 = 0) ↔ y = 5 :=
  by decide +kernel
theorem p179 : OrdnungMul 13 5 4 :=
  by decide +kernel
theorem p180 : ¬ (IstGruppe (Zn 9) (mulMod 9)) :=
  zn_mal_nicht (by decide)
theorem p181 : ¬ (IstKoerper (Zn 9) (addMod 9) (mulMod 9) 0) :=
  fun h => absurd ((zp_koerper_iff 9 (by decide)).1 h) (by norm_num)
theorem p182 : 5 ∈ Finset.range 11 ∧ ∀ y ∈ Finset.range 11, ((9 * y + 1) % 11 = 2) ↔ y = 5 :=
  by decide +kernel
theorem p183 : Nat.gcd 54 78 = 6 :=
  by decide +kernel
theorem p184 : Nat.gcd 15 40 = 5 :=
  by decide +kernel
theorem p185 : 4 ^ 4 % 11 = 3 :=
  by decide +kernel
theorem p186 : ¬ (IstGruppe (Set.univ : Set (Set ℕ)) (· ∪ ·)) :=
  fun h => absurd ((gruppe_iff _ _).1 h).2.2 (fun ⟨e, _, hn, hi⟩ => by
  have he := (hn ∅ trivial).1
  obtain ⟨y, hy, h1, h2⟩ := hi {1} trivial
  try simp only at he h1
  try simp only [Set.union_empty] at he
  rw [he] at h1
  have h3 : (1 : ℕ) ∈ ({1} ∪ y : Set ℕ) := Or.inl rfl
  try simp only at h1
  rw [h1] at h3; exact h3)
theorem p187 : Assoziativ (Set.univ : Set ℚ) (· * ·) :=
  fun x _ y _ z _ => mul_assoc x y z
theorem p188 : Abgeschlossen (Set.univ : Set ℕ) (· + ·) :=
  fun _ _ _ _ => trivial
theorem p189 : IstGruppe (Set.univ : Set ℤ) (fun a b => a + b + (-6)) :=
  stern_gruppe (-6)
theorem p190 : IstGruppe (Set.univ : Set ℤ) (fun a b => a + b + (-5)) :=
  stern_gruppe (-5)
theorem p191 : ¬ ((-1 : ℝ) + ((1 : ℝ) / 1) = 0 ∧ (4 : ℝ) * ((-4 : ℝ) / 1) = 1) :=
  by norm_num
theorem p192 : ¬ ((4 : ℝ) + ((1 : ℝ) / 4) + 4 * ((1 : ℝ) / 4) = 0) :=
  by norm_num
theorem p193 : ¬ ((2 : ℝ) + ((-2 : ℝ) / 1) = 0 ∧ (3 : ℝ) * ((-3 : ℝ) / 1) = 1) :=
  by norm_num
theorem p194 : ¬ ((∀ x, (fun x y => (![![2, 0, 1], ![0, 1, 2], ![1, 2, 0]] : Fin 3 → Fin 3 → Fin 3) x y) 2 x = x ∧ (fun x y => (![![2, 0, 1], ![0, 1, 2], ![1, 2, 0]] : Fin 3 → Fin 3 → Fin 3) x y) x 2 = x)) :=
  by decide +kernel
theorem p195 : IstGruppe ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) (fun x y => (![![3, 0, 1, 2], ![0, 1, 2, 3], ![1, 2, 3, 0], ![2, 3, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) :=
  gruppe_ja (by decide +kernel)
theorem p196 : ¬ ((fun x y => (![![2, 0, 3, 1], ![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 3, 0, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 0 0 = 1 ∧ (fun x y => (![![2, 0, 3, 1], ![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 3, 0, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 0 0 = 1) :=
  by decide +kernel
theorem p197 : ¬ ((∀ x, (fun x y => (![![1, 0, 3, 2], ![0, 1, 2, 3], ![3, 2, 0, 1], ![2, 3, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) 0 x = x ∧ (fun x y => (![![1, 0, 3, 2], ![0, 1, 2, 3], ![3, 2, 0, 1], ![2, 3, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) x 0 = x)) :=
  by decide +kernel
theorem p198 : ¬ ((∀ x, (fun x y => (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) x y) 2 x = x ∧ (fun x y => (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) x y) x 2 = x)) :=
  by decide +kernel
theorem p199 : 1 ∈ ({1, 2} : Finset ℕ) :=
  by decide +kernel
theorem p200 : 4 ∈ ({4, 5} : Finset ℕ) :=
  by decide +kernel
theorem p201 : (gr 6 [(1, 2), (2, 6), (3, 6), (4, 5), (5, 6)] (by decide)).grad 4 = 1 :=
  by decide +kernel
theorem p202 : (gr 4 [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)] (by decide)).grad 3 = 3 :=
  by decide +kernel
theorem p203 : ¬ ((.inr ({{1, 2}, {1, 3}, {1, 5}, {2, 3}, {3, 4}, {3, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 4}, {1, 5}, {2, 3}, {3, 4}, {3, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p204 : (.inl ({(1, 4), (2, 4), (3, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 4), (2, 4), (3, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p205 : ¬ ((.inr ({{1, 2}, {1, 3}, {2, 4}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 3}, {2, 3}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p206 : ¬ ((.inl ({(2, 1), (2, 3), (4, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 4), (2, 1), (2, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p207 : ¬ ((.inr ({{1, 2}, {1, 3}, {2, 3}, {3, 4}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 2), (1, 3), (2, 3), (3, 4), (4, 5)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p208 : ¬ ((gr 5 [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5)] (by decide)).E = ({{1, 3}, {1, 4}, {1, 5}, {2, 3}, {3, 4}, {3, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p209 : ¬ ((gr 4 [(1, 2), (1, 4), (2, 4), (3, 4)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 4}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p210 : (gr 5 [(1, 2), (1, 4), (2, 3), (2, 5), (3, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {4, 5}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p211 : ¬ ((gr 4 [(1, 3), (2, 4), (3, 4)] (by decide)).E = ({{2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p212 : ¬ ((gr 4 [(1, 3), (2, 4), (3, 4)] (by decide)).E = ({{1, 3}, {2, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p213 : ¬ ((gr 5 [(1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 4}, {3, 5}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p214 : ({2, 3} : Finset ℕ) ∈ (gr 4 [(1, 3), (2, 3), (3, 4)] (by decide)).E :=
  by decide +kernel
theorem p215 : (K 4).E.card = 6 :=
  (K_kanten 4 (by decide)).trans (by decide +kernel)
theorem p216 : (gr 7 [(1, 2), (1, 7), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)] (by decide)).Eulersch :=
  ⟨[1, 7, 6, 5, 4, 3, 2, 1], 1, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem p217 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([4, 4, 3, 3, 3, 2, 1] : List ℕ) : Multiset ℕ) → G.E.card = 10 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([4, 4, 3, 3, 3, 2, 1] : List ℕ).sum = 20 := by decide
  omega
theorem p218 : (gr 5 [(1, 2), (1, 5), (2, 3), (2, 4), (3, 4), (4, 5)] (by decide)).V.val.map (gr 5 [(1, 2), (1, 5), (2, 3), (2, 4), (3, 4), (4, 5)] (by decide)).grad = (([3, 3, 2, 2, 2] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p219 : ¬ (ZnSternFin 15 = ({2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ)) :=
  by decide +kernel
theorem p220 : ¬ (ZnSternFin 10 = ({1, 3, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p221 : 6 ∈ ZnSternFin 7 ∧ ∀ y ∈ ZnSternFin 7, (mulMod 7 6 y = 1) ↔ y = 6 :=
  by decide +kernel
theorem p222 : ((({5, 6, 7, 8} : Finset ℕ) ×ˢ ({5, 6, 7, 8} : Finset ℕ)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 ≠ 1)).card = 1 :=
  by decide +kernel
theorem p223 : (HatOffenenEulerweg (gr 4 [(1, 2), (1, 3), (1, 4), (3, 4)] (by decide)) ∧ ¬ (gr 4 [(1, 2), (1, 3), (1, 4), (3, 4)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 4 [(1, 2), (1, 3), (1, 4), (3, 4)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 4 [(1, 2), (1, 3), (1, 4), (3, 4)] (by decide)) := ⟨[2, 1, 4, 3, 1], 2, 1, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p224 : (HatOffenenEulerweg (gr 5 [(1, 2), (1, 3), (2, 4), (3, 4), (4, 5)] (by decide)) ∧ ¬ (gr 5 [(1, 2), (1, 3), (2, 4), (3, 4), (4, 5)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 5 [(1, 2), (1, 3), (2, 4), (3, 4), (4, 5)] (by decide)).Eulersch := eulertour_nein _ 4 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 5 [(1, 2), (1, 3), (2, 4), (3, 4), (4, 5)] (by decide)) := ⟨[5, 4, 3, 1, 2, 4], 5, 4, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p225 : ¬ ((¬ (gr 7 [(1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (6, 7)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 7 [(1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (6, 7)] (by decide)))) :=
  by
  have t : ¬ (gr 7 [(1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (6, 7)] (by decide)).Eulersch := eulertour_nein _ 5 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 7 [(1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (6, 7)] (by decide)) := ⟨[6, 7, 4, 6, 5, 3, 4, 1, 7, 2, 3, 1, 2, 5], 6, 5, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p226 : ¬ ((¬ (gr 6 [(1, 2), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 6 [(1, 2), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6)] (by decide)))) :=
  by
  have t : ¬ (gr 6 [(1, 2), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 6 [(1, 2), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6)] (by decide)) := ⟨[2, 5, 6, 1, 4, 3, 2, 1], 2, 1, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p227 : (HatOffenenEulerweg (gr 6 [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)) ∧ ¬ (gr 6 [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 6 [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 2 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 6 [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)) := ⟨[6, 5, 4, 6, 3, 5, 2, 4, 1, 3, 2], 6, 2, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p228 : ¬ (gr 7 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 7), (3, 6), (4, 5), (4, 7), (5, 7)] (by decide)).Bipartit :=
  bipartit_nein _ [1, 2, 3, 1] 1 ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
theorem p229 : (gr 6 [(1, 2), (1, 4), (1, 6), (2, 3), (3, 5)] (by decide)).Baum :=
  baum_ja _ (zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 2, 1, 3, 1] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 2, 1, 3, 1] : List ℕ).getD v 0) (by decide +kernel)) (by decide +kernel)
theorem p230 : ¬ (gr 6 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5), (5, 6)] (by decide)).Baum :=
  baum_nein_anzahl _ (by decide +kernel)
theorem p231 : ∀ A B C : Finset ℕ, (A).card = 14 → (B).card = 7 → (C).card = 10 → (A ∩ B).card = 4 → (A ∩ C).card = 5 → (B ∩ C).card = 1 → (A ∩ B ∩ C).card = 1 → (A ∪ B ∪ C).card = 22 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p232 : ∀ A B C : Finset ℕ, (A).card = 7 → (B).card = 9 → (C).card = 6 → (A ∩ B).card = 2 → (A ∩ C).card = 2 → (B ∩ C).card = 2 → (A ∩ B ∩ C).card = 1 → (A ∪ B ∪ C).card = 17 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p233 : ∀ A B C : Finset ℕ, (A).card = 5 → (B).card = 7 → (C).card = 9 → (A ∩ B).card = 2 → (A ∩ C).card = 2 → (B ∩ C).card = 2 → (A ∩ B ∩ C).card = 0 → (A ∪ B ∪ C).card = 15 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p234 : ∀ A B C : Finset ℕ, (A).card = 10 → (B).card = 14 → (C).card = 11 → (A ∩ B).card = 4 → (A ∩ C).card = 3 → (B ∩ C).card = 7 → (A ∪ B ∪ C).card = 24 → (A ∩ B ∩ C).card = 3 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p235 : ∃ A B C : Finset ℕ, (A).card = 9 ∧ (B).card = 13 ∧ (C).card = 9 ∧ (A ∩ B).card = 4 ∧ (A ∩ C).card = 4 ∧ (B ∩ C).card = 4 ∧ (A ∩ B ∩ C).card = 1 ∧ (A ∪ B ∪ C).card = 20 :=
  ⟨({0, 1, 10, 11, 12, 13, 14, 15, 19} : Finset ℕ), ({2, 3, 4, 5, 6, 7, 10, 11, 12, 16, 17, 18, 19} : Finset ℕ), ({8, 9, 13, 14, 15, 16, 17, 18, 19} : Finset ℕ), by decide +kernel⟩
theorem p236 : ∃ A B C : Finset ℕ, (A).card = 12 ∧ (B).card = 9 ∧ (C).card = 9 ∧ (A ∩ B).card = 3 ∧ (A ∩ C).card = 4 ∧ (B ∩ C).card = 2 ∧ (A ∩ B ∩ C).card = 1 ∧ (A ∪ B ∪ C).card = 22 :=
  ⟨({0, 1, 2, 3, 4, 5, 15, 16, 17, 18, 19, 21} : Finset ℕ), ({6, 7, 8, 9, 10, 15, 16, 20, 21} : Finset ℕ), ({11, 12, 13, 14, 17, 18, 19, 20, 21} : Finset ℕ), by decide +kernel⟩
theorem p237 : ¬ (((-3) : ℝ) ∈ Set.Ioo ((-3) : ℝ) ((-1) : ℝ)) :=
  by norm_num [Set.mem_Ioo]
theorem p238 : ({2, 3, 4} : Finset ℕ) ∩ ({1, 6, 8, 9} : Finset ℕ) = ∅ :=
  by decide +kernel
theorem p239 : ¬ (({1, 3, 4, 7} : Finset ℕ) ∩ ({2, 6, 7, 8, 9} : Finset ℕ) = ∅) :=
  by decide +kernel
theorem p240 : Fintype.card (Fin 3 × Fin 3) = 9 :=
  by simp
theorem p241 : ({(1, 4), (2, 3), (2, 4), (3, 2)} : Finset (ℕ × ℕ)) ⊆ ({(1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)} : Finset (ℕ × ℕ)).powerset, ({(1, 4), (2, 3), (2, 4), (3, 2)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p242 : (2, 2) ∈ ({(2, 2), (2, 4), (4, 2), (4, 4)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p243 : ¬ (∀ t : ℝ, (fun x : ℝ => x / 4 - (3)) (4 * t + (3)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p244 : ¬ (∀ t : ℝ, (fun x : ℝ => x / 2 - (5)) (2 * t + (5)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p245 : ¬ (∀ t : ℝ, (fun x : ℝ => (x + (4)) / 5) (5 * t + (4)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p246 : ∀ x : ℝ, 4 * x + (-5) = 7 ↔ x = 3 :=
  by intro x; constructor <;> intro h <;> linarith
theorem p247 : ∃ f : Fin 2 → Fin 2, ∀ c, (Finset.univ.filter (fun x => f x = c)).card < 2 :=
  ⟨fun i => ⟨i.1 % 2, Nat.mod_lt _ (by decide +kernel)⟩, by decide +kernel⟩
theorem p248 : ¬ ((fun n : ℕ => 2 ^ n > 2 * n + 1) 2) :=
  by decide +kernel
theorem p249 : ¬ ((fun n : ℕ => 2 ^ n ≥ n ^ 2) 3) :=
  by decide +kernel
theorem p250 : (([[0, 0, 0, 1, 0], [0, 0, 0, 0, 0], [0, 0, 0, 1, 1], [1, 0, 1, 0, 0], [0, 0, 1, 0, 0]] : List (List ℕ)).map List.sum).sum = 2 * 3 :=
  by decide +kernel
theorem p251 : (([[0, 1, 0, 1], [1, 0, 0, 1], [0, 0, 0, 0], [1, 1, 0, 0]] : List (List ℕ)).getD 2 []).sum = 0 :=
  by decide +kernel
theorem p252 : (((Finset.Icc 1 5) ×ˢ (Finset.Icc 1 5)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 5), (4, 5)} : Finset (ℕ × ℕ)))).card = 3 :=
  by decide +kernel
theorem p253 : ¬ (∃ f : Fin 5 → Fin 2, ∀ e ∈ ([(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p254 : ¬ (∃ f : Fin 4 → Fin 2, ∀ e ∈ ([(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p255 : ¬ (∃ f : Fin 5 → Fin 2, ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p256 : ¬ (∃ f : Fin 4 → Fin 4, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 1), (1, 0), (1, 2), (1, 3), (2, 1), (3, 1)] : List (Fin 4 × Fin 4))) = decide ((f u, f v) ∈ ([(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2)] : List (Fin 4 × Fin 4)))) :=
  by decide +kernel
theorem p257 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.var 0) (.var 0)) : Formel (Fin 2))) = [false, false, true, true] :=
  by decide +kernel
theorem p258 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.impl (.var 1) (.impl (.var 1) (.var 0))) : Formel (Fin 2))) = [true, false, true, true] :=
  by decide +kernel
theorem p259 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.oder (.neg (.var 0)) (.und (.und (.var 0) (.var 1)) (.var 1))) : Formel (Fin 2))) = [true, true, false, true] :=
  by decide +kernel
theorem p260 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.und (.var 1) (.oder (.var 0) (.var 0))) (.var 0)) : Formel (Fin 2))) = [false, false, false, true] :=
  by decide +kernel
theorem p261 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c ≠ 0) ∧ (c ≠ 0 → c = 2)) ↔ c = 1) :=
  by decide +kernel
theorem p262 : ∀ c : Fin 3, ((c ≠ 2 → c ≠ 1) ∧ (c ≠ 1 → c = 0)) ↔ c = 0 :=
  by decide +kernel
theorem p263 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c ≠ 0) ∧ (c ≠ 2 → c ≠ 1)) ↔ c = 1) :=
  by decide +kernel
theorem p264 : ∀ c : Fin 3, ((c ≠ 2 → c = 0) ∧ (c ≠ 1 → c ≠ 0)) ↔ c = 2 :=
  by decide +kernel
theorem p265 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c ≠ 2) ∧ (c ≠ 2 → c ≠ 0)) ↔ c = 2) :=
  by decide +kernel
theorem p266 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c = 1) ∧ (c ≠ 2 → c ≠ 0)) ↔ c = 0) :=
  by decide +kernel
theorem p267 : ∀ B : Fin 2 → Bool, wert B ((.oder (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) = wert B ((.oder (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p268 : wert ![false, true] ((.aequiv (.var 0) (.var 1)) : Formel (Fin 2)) = false :=
  by decide +kernel
theorem p269 : ((Finset.Icc 1 30).filter (fun x => (¬ (3 ∣ x)))).card = 20 :=
  by decide +kernel
theorem p270 : ((Finset.Icc 1 36).filter (fun x => (5 ∣ x))).card = 7 :=
  by decide +kernel
theorem p271 : ((Finset.Icc 1 36).filter (fun x => (2 ∣ x))).card = 18 :=
  by decide +kernel
theorem p272 : (Finset.powersetCard 6 (Finset.range 9)).card = 84 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p273 : ((Finset.Icc 1 30).filter (fun x => 2 ∣ x ∨ 5 ∣ x)).card = 18 :=
  by decide +kernel
theorem p274 : ((Finset.Icc 1 12).image (fun x => (Finset.Icc 1 12).filter (fun y => y % 4 = x % 4))).card = 4 :=
  by decide +kernel
theorem p275 : ((Finset.Icc 1 9).image (fun x => (Finset.Icc 1 9).filter (fun y => y % 4 = x % 4))).card = 4 :=
  by decide +kernel
theorem p276 : ¬ (Function.Injective (fun x : ℝ => x ^ 2)) :=
  fun h => absurd (h (show (1 : ℝ) ^ 2 = (-1) ^ 2 by norm_num)) (by norm_num)
theorem p277 : ¬ (Function.Injective (fun x : ℕ+ => x + 1) ∧ Function.Surjective (fun x : ℕ+ => x + 1)) :=
  by
  first
  | exact fun h => absurd h.1 (fun a b h => add_right_cancel h)
  | exact fun h => absurd h.2 (fun h => by obtain ⟨x, hx⟩ := h 1; have h1 := congrArg PNat.val hx; have h2 := x.pos; simp at h1)
theorem p278 : ¬ (∀ a b : ℤ, 1 ≤ a → 1 ≤ b → (a = b)) :=
  fun h => absurd (h 1 2 (by decide) (by decide)) (by decide)
theorem p279 : ∀ a b c d : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → (a + 2 * b = c + 2 * d) → (c + 2 * d = a + 2 * b) :=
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
theorem p280 : ¬ (klasse (kongruent 5) 6 = {y | ∃ i : ℤ, y = 3 + 5 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p281 : ¬ ({x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ y = 3 * x} = {x : ℕ | 1 ≤ x ∧ 3 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 3, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p282 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 6, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p283 : ¬ ({x : ℕ | 1 ≤ x ∧ x % 2 = 0} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 3, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p284 : ¬ (Aequivalent ((.neg (.und (.var 0) (.impl (.var 0) (.var 0)))) : Formel (Fin 2)) ((.und (.var 0) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p285 : 2 ^ 10 > 10 ^ 2 :=
  by decide
theorem p286 : 2 ^ 24 > 24 ^ 2 :=
  by decide
theorem p287 : 2 ^ 38 > 38 ^ 2 :=
  by decide
theorem p288 : 2 ^ 52 > 52 ^ 2 :=
  by decide
theorem p289 : 2 ^ 66 > 66 ^ 2 :=
  by decide
theorem p290 : 2 ^ 80 > 80 ^ 2 :=
  by decide
theorem p291 : 2 ^ 94 > 94 ^ 2 :=
  by decide
theorem p292 : ¬ ∀ n : ℤ, 1 ≤ n → (10 : ℤ) ∣ n ^ 3 - n :=
  fun h => absurd (h 2 (by decide)) (by decide)
theorem p293 : ¬ ∀ n : ℤ, 1 ≤ n → (10 : ℤ) ∣ n ^ 2 + n :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p294 : Sicher 3 4 10 :=
  sicher_genug (by decide) (by decide)
theorem p295 : Sicher 5 2 6 :=
  sicher_genug (by decide) (by decide)
theorem p296 : rekursion 3 1 (1) 2 = 5 :=
  by decide +kernel
theorem p297 : rekursion 0 2 (3) 2 = 9 :=
  by decide +kernel
theorem p298 : rekursion 2 2 (3) 2 = 17 :=
  by decide +kernel
theorem p299 : rekursion 1 1 (2) 3 = 7 :=
  by decide +kernel
theorem p300 : fibAb 2 1 3 = 4 :=
  by decide +kernel
theorem p301 : ∀ x ∈ Finset.Ico (0 : ℤ) 6, ∀ y ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (a * b) % 6) x y = (fun a b : ℤ => (a * b) % 6) y x :=
  by decide +kernel
theorem p302 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 4, ∀ y ∈ Finset.Ico (0 : ℤ) 4, ∀ z ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => (a - b) % 4) ((fun a b : ℤ => (a - b) % 4) x y) z = (fun a b : ℤ => (a - b) % 4) x ((fun a b : ℤ => (a - b) % 4) y z)) :=
  by decide +kernel
theorem p303 : 5 ∈ Finset.Ico (0 : ℤ) 6 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 6, (∀ x ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => min a b) x y = x ∧ (fun a b : ℤ => min a b) y x = x) ↔ y = 5 :=
  by decide +kernel
theorem p304 : 2 ∈ Finset.Ico (0 : ℤ) 8 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 8, (∀ x ∈ Finset.Ico (0 : ℤ) 8, (fun a b : ℤ => (a + b + 6) % 8) x y = x ∧ (fun a b : ℤ => (a + b + 6) % 8) y x = x) ↔ y = 2 :=
  by decide +kernel
theorem p305 : IstGruppe (Zn 2) (addMod 2) :=
  (zn_add_gruppe 2 (by decide)).toIstGruppe
theorem p306 : IstGruppe (Zn 13 \ {0}) (mulMod 13) :=
  zn_ohne_null_prim (by norm_num)
theorem p307 : ¬ (IstKoerper (Zn 12) (addMod 12) (mulMod 12) 0) :=
  fun h => absurd ((zp_koerper_iff 12 (by decide)).1 h) (by norm_num)
theorem p308 : 2 ^ 4 % 5 = 1 :=
  by decide +kernel
theorem p309 : 3 ^ 2 % 7 = 2 :=
  by decide +kernel
theorem p310 : ∀ v ∈ (gr 5 [(1, 2), (1, 5), (2, 3), (3, 4), (4, 5)] (by decide)).V, (gr 5 [(1, 2), (1, 5), (2, 3), (3, 4), (4, 5)] (by decide)).grad v = 2 :=
  by decide +kernel
theorem p311 : 8 ∈ ZnSternFin 11 ∧ ∀ y ∈ ZnSternFin 11, (mulMod 11 7 y = 1) ↔ y = 8 :=
  by decide +kernel
theorem p312 : 3 ∈ ZnSternFin 13 ∧ ∀ y ∈ ZnSternFin 13, (mulMod 13 9 y = 1) ↔ y = 3 :=
  by decide +kernel
theorem p313 : ∀ n : ℕ, 2 ^ n ≥ n + 1 :=
  fun n => by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega
theorem p314 : ¬ (Aequivalent ((.impl (.und (.var 0) (.var 1)) (.neg (.var 2))) : Formel (Fin 3)) ((.impl (.neg (.var 2)) (.und (.var 0) (.var 1))) : Formel (Fin 3))) :=
  by decide +kernel
theorem p315 : ¬ (Aequivalent ((.impl (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.impl (.var 1) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p316 : ¬ (Aequivalent ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.impl (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p317 : Aequivalent ((.oder (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.oder (.var 1) (.neg (.var 0))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p318 : ¬ (Aequivalent ((.oder (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.aequiv (.neg (.var 1)) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p319 : ¬ (Aequivalent ((.und (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) ((.aequiv (.var 1) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p320 : ¬ (Aequivalent ((.und (.var 0) (.var 1)) : Formel (Fin 2)) ((.oder (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p321 : Aequivalent ((.und (.neg (.var 1)) (.var 0)) : Formel (Fin 2)) ((.und (.neg (.var 1)) (.var 0)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p322 : Aequivalent ((.impl (.oder (.var 2) (.var 0)) (.neg (.var 1))) : Formel (Fin 3)) ((.impl (.oder (.var 2) (.var 0)) (.neg (.var 1))) : Formel (Fin 3)) :=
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
