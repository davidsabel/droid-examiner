import PruefVorspann
set_option maxRecDepth 100000
set_option linter.all false
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel DiskreteStrukturen.Relationen DiskreteStrukturen.Beweise
open DiskreteStrukturen.Algebra DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph Pruef
theorem p0 : wert ![false, false] ((.aequiv (.impl (.neg (.var 0)) (.var 1)) (.neg (.var 0))) : Formel (Fin 2)) = false :=
  by decide +kernel
theorem p1 : ∀ B : Fin 3 → Bool, wert B ((.aequiv (.und (.var 2) (.var 1)) (.oder (.var 2) (.var 0))) : Formel (Fin 3)) = true ↔ B ∈ ({![false, false, false], ![false, true, false], ![false, true, true], ![true, true, true]} : Finset (Fin 3 → Bool)) :=
  by decide +kernel
theorem p2 : (![true, false] : Fin 2 → Bool) ∈ ({![true, false], ![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p3 : ∀ B : Fin 2 → Bool, wert B ((.und (.var 1) (.neg (.var 0))) : Formel (Fin 2)) = false ↔ B ∈ ({![false, false], ![true, false], ![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p4 : modelle ((.und (.var 0) (.var 1)) : Formel (Fin 2)) = 1 :=
  by decide +kernel
theorem p5 : ¬ ((∀ x ∈ ({3, 4, 6, 7} : Finset ℕ), (2 ∣ x))) :=
  by decide +kernel
theorem p6 : modelle ((.und (.impl (.var 2) (.var 0)) (.neg (.var 1))) : Formel (Fin 3)) = 3 :=
  by decide +kernel
theorem p7 : modelle ((.oder (.aequiv (.var 1) (.neg (.var 2))) (.oder (.var 2) (.neg (.var 0)))) : Formel (Fin 3)) = 7 :=
  by decide +kernel
theorem p8 : ¬ (Aequivalent ((.neg (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.oder (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p9 : Aequivalent ((.neg (.impl (.var 0) (.var 1))) : Formel (Fin 2)) ((.und (.var 0) (.neg (.var 1))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p10 : ¬ (Aequivalent ((.neg (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.var 0) : Formel (Fin 2))) :=
  by decide +kernel
theorem p11 : Aequivalent ((.oder (.var 0) (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.var 0) : Formel (Fin 2)) :=
  by decide +kernel
theorem p12 : ¬ (¬ (Vollstaendig ∅ {jNicht} {jUnd})) :=
  not_not_intro voll_nicht_und
theorem p13 : Fintype.card ((Fin 3 → Bool) → Bool) = 256 :=
  (Fintype.card_fun).trans ((congrArg (_ ^ ·) Fintype.card_fun).trans (by decide +kernel))
theorem p14 : Aequivalent ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) ((.neg (.und (.neg (.var 0)) (.neg (.var 1)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p15 : ¬ (Tautologie ((.und (.neg (.neg (.var 0))) (.und (.neg (.neg (.var 1))) (.neg (.var 0)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p16 : ¬ (¬ Erfuellbar ((.oder (.var 0) (.oder (.und (.var 1) (.neg (.var 0))) (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p17 : ¬ (Erfuellbar ((.impl (.und (.oder (.var 1) (.var 1)) (.neg (.var 0))) (.aequiv (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.impl (.und (.oder (.var 1) (.var 1)) (.neg (.var 0))) (.aequiv (.var 0) (.neg (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p18 : Tautologie ((.impl (.neg (.oder (.var 1) (.neg (.var 0)))) (.oder (.und (.var 0) (.var 1)) (.oder (.var 0) (.var 1)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p19 : (∀ x ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ((x * x) ≥ x)) :=
  by decide +kernel
theorem p20 : (∀ x ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), ((x * x) ≥ x)) :=
  by decide +kernel
theorem p21 : ∀ (α : Type) (P Q : α → Prop), ((∃ x, P x ∨ Q x) ↔ ((∃ x, P x) ∨ (∃ x, Q x))) :=
  fun α P Q => by first | exact forall_and | exact forall_and.symm | exact exists_or | exact exists_or.symm
theorem p22 : ¬ ∀ P : Fin 2 → Fin 2 → Bool, ((¬ (∃ x, ∀ y, (P x y = true))) ↔ (∃ x, ∀ y, ¬ (P x y = true))) :=
  by decide +kernel
theorem p23 : ((Finset.Icc 1 24).filter (fun x => (IsSquare x))).card = 4 :=
  by decide +kernel
theorem p24 : (∅ : Finset ℕ) ⊆ ({2, 3, 4, 6, 7} : Finset ℕ) :=
  by decide +kernel
theorem p25 : ¬ ((.inr ({3} : Finset ℕ) : ℕ ⊕ Finset ℕ) ∈ ({.inl 3, .inl 5, .inl 7, .inl 9} : Finset (ℕ ⊕ Finset ℕ))) :=
  by decide +kernel
theorem p26 : ¬ (({1, 2, 3, 4, 7} : Finset ℕ) ∪ ({7, 8} : Finset ℕ) = ({7} : Finset ℕ)) :=
  by decide +kernel
theorem p27 : ({1, 2, 5, 6, 7} : Finset ℕ) ∩ ({2, 7} : Finset ℕ) = ({2, 7} : Finset ℕ) :=
  by decide +kernel
theorem p28 : ¬ (({3, 9} : Finset ℕ) ∩ ({2, 3, 4, 8, 9} : Finset ℕ) = ({2, 4, 8} : Finset ℕ)) :=
  by decide +kernel
theorem p29 : ¬ (({1, 3, 5, 8} : Finset ℕ) ∩ ({4, 5, 7} : Finset ℕ) = ({1, 3, 4, 5, 7, 8} : Finset ℕ)) :=
  by decide +kernel
theorem p30 : ¬ (({4, 7, 8} : Finset ℕ) ∪ ({2, 3, 4, 9} : Finset ℕ) = ({4} : Finset ℕ)) :=
  by decide +kernel
theorem p31 : ({1, 3, 6} : Finset ℕ) ∪ ({1, 2, 5, 8} : Finset ℕ) = ({1, 2, 3, 5, 6, 8} : Finset ℕ) :=
  by decide +kernel
theorem p32 : ({2, 3, 5, 8, 9} : Finset ℕ) ∪ ({1, 6, 9} : Finset ℕ) = ({1, 2, 3, 5, 6, 8, 9} : Finset ℕ) :=
  by decide +kernel
theorem p33 : 2 ∈ ({2, 3, 5} : Finset ℕ) :=
  by decide +kernel
theorem p34 : 7 ∈ ({7, 8} : Finset ℕ) :=
  by decide +kernel
theorem p35 : ((({2, 4, 5, 8, 9} : Finset ℕ) ∩ ({3, 4, 7} : Finset ℕ)) ∪ ({2, 3, 4, 5, 6, 7} : Finset ℕ)).card = 6 :=
  by decide +kernel
theorem p36 : ¬ ∀ A B C U : Finset ℕ, A \ B = B \ A :=
  fun h => absurd (h (∅ : Finset ℕ) ({0} : Finset ℕ) (∅ : Finset ℕ) {0, 1, 2, 3, 4}) (by decide)
theorem p37 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (x ∈ A ∪ B ↔ (∀ y, y ∈ A → y ∈ B)) :=
  by decide +kernel
theorem p38 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (x ∈ A \ B ↔ (∀ y, y ∈ A → y ∈ B)) :=
  by decide +kernel
theorem p39 : (({3, 5, 6} : Finset ℕ) ×ˢ ({3, 5, 6} : Finset ℕ)).card = 9 :=
  by decide +kernel
theorem p40 : ¬ ((5, 197) ∈ ({1, 3} : Finset ℕ) ×ˢ ({197, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p41 : (3, 199) ∈ ({2, 3} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ) :=
  by decide +kernel
theorem p42 : (3, 200) ∈ ({3, 5} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ) :=
  by decide +kernel
theorem p43 : (5, 199) ∈ ({2, 5} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ) :=
  by decide +kernel
theorem p44 : ¬ ((3, 198) ∈ ({3, 4} : Finset ℕ) ×ˢ ({197, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p45 : ¬ ((6, 199) ∈ ({4, 5} : Finset ℕ) ×ˢ ({197, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p46 : ∀ A B : Finset ℕ, A.card = 2 → B.card = 2 → (A ×ˢ B).powerset.card = 16 :=
  by intro A B ha hb; rw [Finset.card_powerset, Finset.card_product, ha, hb]; norm_num
theorem p47 : ∀ A B : Finset ℕ, A.card = 1 → B.card = 1 → (A ∩ B).card = 1 → (A ∪ B).powerset.card = 2 :=
  by intro A B ha hb hc; have h := sieb A B ha hb hc; rw [Finset.card_powerset, h]; norm_num
theorem p48 : ¬ (((((Finset.range 8).filter (fun m => m.testBit 2)) \ ((Finset.range 8).filter (fun m => m.testBit 1))) ∩ ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 0)))) = ({2, 3, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p49 : ¬ (((Finset.range 4) \ (((Finset.range 4).filter (fun m => m.testBit 1)) ∪ ((Finset.range 4).filter (fun m => m.testBit 0)))) = ({0, 2, 3} : Finset ℕ)) :=
  by decide +kernel
theorem p50 : ¬ (((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 2)) ∩ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({0, 1, 4, 5} : Finset ℕ)) :=
  by decide +kernel
theorem p51 : ((((Finset.range 8).filter (fun m => m.testBit 1)) \ ((Finset.range 8).filter (fun m => m.testBit 2))) \ ((Finset.range 8).filter (fun m => m.testBit 0))) = ({2} : Finset ℕ) :=
  by decide +kernel
theorem p52 : ¬ (((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 0))) = ({6, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p53 : ((Finset.range 4) \ ((Finset.range 4).filter (fun m => m.testBit 1))) = ({0, 1} : Finset ℕ) :=
  by decide +kernel
theorem p54 : ((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 2)) ∩ ((Finset.range 8).filter (fun m => m.testBit 0)))) = ({0, 1, 2, 3, 4, 6} : Finset ℕ) :=
  by decide +kernel
theorem p55 : (Finset.powersetCard 2 (Finset.range 5)).card = 10 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p56 : ∃ A B : Finset ℕ, A.card = 4 ∧ B.card = 7 ∧ (A ∩ B).card = 3 :=
  ⟨Finset.range 4, Finset.Ico 1 8, by decide +kernel⟩
theorem p57 : ∃ A B : Finset ℕ, A.card = 11 ∧ B.card = 12 ∧ (A ∩ B).card = 6 :=
  ⟨Finset.range 11, Finset.Ico 5 17, by decide +kernel⟩
theorem p58 : ∃ A B : Finset ℕ, A.card = 12 ∧ B.card = 8 ∧ (A ∩ B).card = 4 :=
  ⟨Finset.range 12, Finset.Ico 8 16, by decide +kernel⟩
theorem p59 : ∀ s ∈ ([-1] : List ℤ), (-1 : ℤ) ^ (({1, 2} : Finset (Fin 4)).card + 1) = s :=
  by decide +kernel
theorem p60 : ∀ A B : Finset ℕ, A.card = 10 → B.card = 11 → (A ∩ B).card = 3 → (A ∪ B).card = 18 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p61 : ∀ A B : Finset ℕ, A.card = 5 → B.card = 8 → (A ∩ B).card = 2 → (A ∪ B).card = 11 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p62 : ∀ A B : Finset ℕ, A.card = 7 → B.card = 7 → (A ∩ B).card = 2 → (A ∪ B).card = 12 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p63 : ((Finset.Icc 1 15).filter (fun x => 5 ∣ x ∨ 3 ∣ x)).card = 7 :=
  by decide +kernel
theorem p64 : ¬ (transitiv (({(0, 0), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3))) :=
  fun h => absurd ((transitiv_coe _).1 h) (by decide +kernel)
theorem p65 : ¬ (symmetrisch (({(0, 0), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3))) :=
  fun h => absurd ((symmetrisch_coe _).1 h) (by decide +kernel)
theorem p66 : ((Finset.Icc 1 15).image (fun x => (Finset.Icc 1 15).filter (fun y => y % 3 = x % 3))).card = 3 :=
  by decide +kernel
theorem p67 : ¬ (injektiv (![0, 0, 0, 1] : Fin 4 → Fin 3)) :=
  by decide +kernel
theorem p68 : ¬ (bijektiv (![2, 2, 0] : Fin 3 → Fin 3)) :=
  by decide +kernel
theorem p69 : ¬ (Function.Injective (fun x : ℝ => x ^ 2) ∧ Function.Surjective (fun x : ℝ => x ^ 2)) :=
  by
  first
  | exact fun h => absurd h.1 (fun h => absurd (h (show (1 : ℝ) ^ 2 = (-1) ^ 2 by norm_num)) (by norm_num))
  | exact fun h => absurd h.2 (fun h => by obtain ⟨x, hx⟩ := h (-1); simp only at hx; nlinarith [sq_nonneg x])
theorem p70 : ¬ (komp (({(1000, 1), (1001, 2), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (1, 1004), (3, 1005), (4, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1001, 1003), (1001, 1004), (1001, 1005), (1002, 1003), (1002, 1004), (1002, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p71 : ¬ (komp (({(1000, 2), (1001, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1004), (3, 1004), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1000, 1005), (1001, 1004), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p72 : ¬ (komp (({(1000, 1), (1000, 3), (1001, 1), (1001, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (3, 1005), (4, 1003), (4, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1000, 1005), (1001, 1004), (1002, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p73 : ¬ (komp (({(1000, 4), (1001, 3), (1002, 2), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (0, 1004), (3, 1004), (4, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1001, 1004), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p74 : komp (({(1000, 3), (1000, 4), (1002, 1), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1003), (2, 1006), (3, 1006), (4, 1005), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1005), (1000, 1006), (1002, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p75 : ¬ (komp (({(1000, 4), (1001, 2), (1002, 1), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1005), (1, 1006), (3, 1004), (3, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1000, 1006), (1001, 1004), (1001, 1005), (1001, 1006), (1002, 1004), (1002, 1005), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p76 : ¬ ((1002, 1006) ∈ komp (({(1000, 3), (1001, 3), (1001, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (1, 1005), (3, 1004), (4, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p77 : (1001, 1004) ∈ komp (({(1000, 1), (1000, 4), (1001, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (1, 1005), (2, 1003), (3, 1004), (4, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p78 : (komp (({(1000, 3), (1001, 1), (1002, 1), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1004), (2, 1005), (3, 1005), (4, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 2 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p79 : ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → (a + b ≤ a + b) :=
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
theorem p80 : ((5 : ℤ) * (6 : ℤ) = (6 : ℤ) * (5 : ℤ)) :=
  by decide +kernel
theorem p81 : ¬ (((3 : ℤ) + 2 * (5 : ℤ) = (2 : ℤ) + 2 * (2 : ℤ))) :=
  by decide +kernel
theorem p82 : ((6 : ℤ) - (2 : ℤ) = (7 : ℤ) - (3 : ℤ)) :=
  by decide +kernel
theorem p83 : ¬ (((6 : ℤ) * (3 : ℤ) = (5 : ℤ) * (4 : ℤ))) :=
  by decide +kernel
theorem p84 : ¬ ((({(2 : ℤ), (5 : ℤ)} : Finset ℤ) = {(2 : ℤ), (7 : ℤ)})) :=
  by decide +kernel
theorem p85 : ¬ (umkehr (({(1, 2), (2, 3), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (2, 1), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p86 : umkehr (({(1, 3), (1, 4), (3, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (2, 4), (3, 1), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p87 : umkehr (({(1011, 1012), (1011, 1015), (1013, 1014)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1012, 1011), (1014, 1013), (1015, 1011)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p88 : ¬ (umkehr (({(1, 2), (2, 3), (3, 2), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (2, 3), (3, 2), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p89 : ¬ (umkehr (({(1011, 1012), (1013, 1014), (1017, 1018)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1012, 1011), (1013, 1014), (1017, 1018)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p90 : ¬ (umkehr (({(1007, 1008), (1013, 1014), (1017, 1018)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1008, 1007), (1018, 1017)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p91 : ¬ ((3, 5) ∈ umkehr (({(1, 5), (3, 5), (5, 1), (5, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p92 : komp (({(1, 2), (1, 3), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 2), (1, 3), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p93 : ¬ (komp (({(2, 1), (2, 2), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1), (2, 2), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 1), (2, 2), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p94 : ¬ (komp (({(1, 4), (2, 3), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 4), (2, 3), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (2, 3), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p95 : ¬ (komp (({(3, 2), (3, 3), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(3, 2), (3, 3), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 3), (2, 4), (3, 3), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p96 : ¬ (komp (({(1, 3), (2, 1), (2, 2), (2, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 3), (2, 1), (2, 2), (2, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (2, 1), (2, 2), (2, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p97 : ¬ (komp (({(1, 4), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 4), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (1, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p98 : ¬ ((1001, 2) ∈ ({(1000, 1), (1001, 1), (1001, 2)} : Finset (ℕ × ℕ)) ∧ (2, 1006) ∈ ({(0, 1003), (1, 1004), (1, 1006), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p99 : ¬ ((1000, 3) ∈ ({(1000, 4), (1001, 2), (1001, 3)} : Finset (ℕ × ℕ)) ∧ (3, 1003) ∈ ({(0, 1006), (2, 1004), (4, 1003), (5, 1005)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p100 : (1002, 3) ∈ ({(1000, 3), (1002, 3), (1002, 4)} : Finset (ℕ × ℕ)) ∧ (3, 1003) ∈ ({(0, 1003), (0, 1004), (0, 1006), (3, 1003)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p101 : (1001, 3) ∈ ({(1000, 1), (1000, 3), (1001, 1), (1001, 3)} : Finset (ℕ × ℕ)) ∧ (3, 1006) ∈ ({(0, 1004), (3, 1003), (3, 1006), (4, 1006), (5, 1004)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p102 : (1001, 4) ∈ ({(1000, 2), (1001, 2), (1001, 4), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (4, 1004) ∈ ({(0, 1006), (1, 1003), (1, 1005), (2, 1006), (4, 1004)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p103 : (1000, 1) ∈ ({(1000, 1), (1002, 1), (1002, 2), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (1, 1006) ∈ ({(0, 1005), (1, 1006), (2, 1006), (4, 1004)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p104 : ¬ ((-9 : ℤ) % 3 = 4) :=
  by decide +kernel
theorem p105 : ¬ ((17 : ℤ) % 7 = 1) :=
  by decide +kernel
theorem p106 : (22 : ℤ) % 7 = 1 :=
  by decide +kernel
theorem p107 : ¬ ((55 : ℤ) % 3 = 4) :=
  by decide +kernel
theorem p108 : (-9 : ℤ) % 8 = 7 :=
  by decide +kernel
theorem p109 : klasse (kongruent 5) (17) = klasse (kongruent 5) (17) :=
  (klassen_gleich _ _ _).2 (by decide +kernel)
theorem p110 : ¬ (klasse (kongruent 5) 9 = {y | ∃ i : ℤ, y = 3 + 5 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p111 : klasse (kongruent 6) 11 = {y | ∃ i : ℤ, y = 5 + 6 * i} :=
  klasse_liste (by decide +kernel)
theorem p112 : ¬ (klasse (kongruent 4) 4 = {y | ∃ i : ℤ, y = 3 + 4 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p113 : ¬ (klasse (kongruent 3) 3 = {y | ∃ i : ℤ, y = 1 + 3 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p114 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(1, 3), (4, 5), (4, 6), (5, 6)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(1, 3), (4, 5), (4, 6), (5, 6)} : Finset (ℕ × ℕ)))))).card = 3) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(1, 3), (4, 5), (4, 6), (5, 6)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(1, 3), (4, 5), (4, 6), (5, 6)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(1, 3), (4, 5), (4, 6), (5, 6)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(1, 3), (4, 5), (4, 6), (5, 6)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(1, 3), (4, 5), (4, 6), (5, 6)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(1, 3), (4, 5), (4, 6), (5, 6)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p115 : ¬ (surjektiv (![0, 4, 3, 3] : Fin 4 → Fin 5)) :=
  by decide +kernel
theorem p116 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 6, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p117 : ¬ ({x : ℕ | 1 ≤ x ∧ x % 2 = 0} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 5, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p118 : ¬ ({x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ y = 4 * x} = {x : ℕ | 1 ≤ x ∧ 4 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 4, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p119 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = x + x} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 4, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p120 : ¬ (Aequivalent ((.neg (.oder (.neg (.var 0)) (.neg (.var 1)))) : Formel (Fin 2)) ((.neg (.und (.var 0) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p121 : (fun k : ℕ => k + 8) 9 = 17 :=
  by decide +kernel
theorem p122 : ¬ (Aequivalent (.impl (.var 0) (.var 1) : Formel (Fin 2)) (.impl (.neg (.var 0)) (.neg (.var 1)))) :=
  by decide +kernel
theorem p123 : Nat.Prime (6 ^ 2 + 6 + 41) :=
  by norm_num
theorem p124 : Nat.Prime (20 ^ 2 + 20 + 41) :=
  by norm_num
theorem p125 : Nat.Prime (34 ^ 2 + 34 + 41) :=
  by norm_num
theorem p126 : Nat.Prime (48 ^ 2 + 48 + 41) :=
  by norm_num
theorem p127 : Nat.Prime (62 ^ 2 + 62 + 41) :=
  by norm_num
theorem p128 : ¬ Nat.Prime (76 ^ 2 + 76 + 41) :=
  by intro h; have := h.eq_one_or_self_of_dvd 71 (by norm_num); norm_num at this
theorem p129 : Nat.Prime (90 ^ 2 + 90 + 41) :=
  by norm_num
theorem p130 : Nat.factorial 4 < 3 ^ 4 :=
  by decide
theorem p131 : ¬ (Nat.factorial 18 < 3 ^ 18) :=
  by decide
theorem p132 : ¬ (Nat.factorial 32 < 3 ^ 32) :=
  by decide
theorem p133 : ¬ (Nat.factorial 46 < 3 ^ 46) :=
  by decide
theorem p134 : ¬ (Nat.factorial 60 < 3 ^ 60) :=
  by decide
theorem p135 : ¬ (Nat.factorial 74 < 3 ^ 74) :=
  by decide
theorem p136 : ¬ (Nat.factorial 88 < 3 ^ 88) :=
  by decide
theorem p137 : ¬ ((1 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p138 : ¬ ((15 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p139 : ¬ ((29 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p140 : ¬ ((43 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p141 : ¬ ((57 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p142 : ¬ ((71 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p143 : ¬ ((85 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p144 : ¬ ((99 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p145 : ¬ Nat.Prime (2 ^ 12 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p146 : ¬ Nat.Prime (2 ^ 26 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p147 : ¬ Nat.Prime (2 ^ 40 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 257 (by norm_num); norm_num at this
theorem p148 : ¬ Nat.Prime (2 ^ 54 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p149 : ¬ Nat.Prime (2 ^ 68 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p150 : ¬ Nat.Prime (2 ^ 82 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p151 : ¬ Nat.Prime (2 ^ 96 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 641 (by norm_num); norm_num at this
theorem p152 : Nat.Prime (9 ^ 2 - 9 + 11) :=
  by norm_num
theorem p153 : ¬ Nat.Prime (23 ^ 2 - 23 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p154 : ¬ Nat.Prime (37 ^ 2 - 37 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p155 : ¬ Nat.Prime (51 ^ 2 - 51 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 13 (by norm_num); norm_num at this
theorem p156 : ¬ Nat.Prime (65 ^ 2 - 65 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 43 (by norm_num); norm_num at this
theorem p157 : Nat.Prime (79 ^ 2 - 79 + 11) :=
  by norm_num
theorem p158 : ¬ Nat.Prime (93 ^ 2 - 93 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 13 (by norm_num); norm_num at this
theorem p159 : (euklidZeile 87 51 4) = (6, 3) ∧ 6 / 3 = 2 ∧ 6 % 3 = 0 :=
  by decide +kernel
theorem p160 : (euklidZeile 60 42 0) = (60, 42) ∧ 60 / 42 = 1 ∧ 60 % 42 = 18 :=
  by decide +kernel
theorem p161 : (euklidZeile 192 104 1) = (104, 88) ∧ 104 / 88 = 1 ∧ 104 % 88 = 16 :=
  by decide +kernel
theorem p162 : Nat.gcd 126 96 = 6 :=
  by decide +kernel
theorem p163 : {y : ℤ | ∃ n : ℤ, n ^ 3 % (8 : ℕ) = y} = (({0, 1, 3, 5, 7} : Finset ℤ) : Set ℤ) :=
  reste_gleich (by decide) (by decide +kernel)
theorem p164 : {y : ℤ | ∃ n : ℤ, n ^ 2 % (4 : ℕ) = y} = (({0, 1} : Finset ℤ) : Set ℤ) :=
  reste_gleich (by decide) (by decide +kernel)
theorem p165 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (8 : ℕ) = y} = (({2, 6} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p166 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (4 : ℕ) = y} = (({0, 3} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p167 : ∀ n : ℤ, (6 : ℤ) ∣ n * (n + 1) * (n + 2) :=
  fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp (by
  push_cast
  generalize (n : ZMod 6) = x
  revert x; decide)
theorem p168 : Sicher 12 4 37 :=
  sicher_genug (by decide) (by decide)
theorem p169 : Sicher 12 3 25 :=
  sicher_genug (by decide) (by decide)
theorem p170 : ¬ (∀ n ≥ 1, summe (fun i => i) n = n * (n + 1)) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p171 : ¬ (∀ n ≥ 1, summe (fun i => 2 * i - 1) n = 2 ^ (n + 1) - 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p172 : summe (fun i => 2 * i - 1) 4 = 16 :=
  by decide +kernel
theorem p173 : rekursion 2 2 (0) 2 = 8 :=
  by decide +kernel
theorem p174 : fibAb 2 2 3 = 6 :=
  by decide +kernel
theorem p175 : ∀ x ∈ Finset.Ico (0 : ℤ) 3, ∀ y ∈ Finset.Ico (0 : ℤ) 3, ∀ z ∈ Finset.Ico (0 : ℤ) 3, (fun a b : ℤ => (a + b + 1) % 3) ((fun a b : ℤ => (a + b + 1) % 3) x y) z = (fun a b : ℤ => (a + b + 1) % 3) x ((fun a b : ℤ => (a + b + 1) % 3) y z) :=
  by decide +kernel
theorem p176 : 7 ∈ Finset.Ico (0 : ℤ) 9 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 9, (∀ x ∈ Finset.Ico (0 : ℤ) 9, (fun a b : ℤ => (a + b + 2) % 9) x y = x ∧ (fun a b : ℤ => (a + b + 2) % 9) y x = x) ↔ y = 7 :=
  by decide +kernel
theorem p177 : 1 ∈ Finset.range 10 ∧ ∀ y ∈ Finset.range 10, (addMod 10 9 y = 0 ∧ addMod 10 y 9 = 0) ↔ y = 1 :=
  by decide +kernel
theorem p178 : OrdnungMul 11 6 10 :=
  by decide +kernel
theorem p179 : IstGruppe (Zn 13) (addMod 13) :=
  (zn_add_gruppe 13 (by decide)).toIstGruppe
theorem p180 : IstGruppe (Zn 5) (addMod 5) :=
  (zn_add_gruppe 5 (by decide)).toIstGruppe
theorem p181 : 10 ∈ Finset.range 11 ∧ ∀ y ∈ Finset.range 11, ((2 * y + 9) % 11 = 7) ↔ y = 10 :=
  by decide +kernel
theorem p182 : 7 ∈ Finset.range 13 ∧ ∀ y ∈ Finset.range 13, ((5 * y + 10) % 13 = 6) ↔ y = 7 :=
  by decide +kernel
theorem p183 : Nat.gcd 78 78 = 78 :=
  by decide +kernel
theorem p184 : 2 ^ 3 % 10 = 8 :=
  by decide +kernel
theorem p185 : ¬ (IstGruppe (Set.univ : Set ℕ) (· + ·)) :=
  fun h => absurd ((gruppe_iff _ _).1 h).2.2 (fun ⟨e, _, hn, hi⟩ => by
  have he := (hn 0 trivial).1
  obtain ⟨y, hy, h1, h2⟩ := hi 1 trivial
  try simp only at he h1
  omega)
theorem p186 : HatNeutrales ({n | 1 ≤ n} : Set ℕ) max :=
  ⟨1, le_refl 1, fun x hx => ⟨max_eq_right hx, max_eq_left hx⟩⟩
theorem p187 : Assoziativ ({-2, -1, 0, 1, 2} : Set ℤ) (· + ·) :=
  fun x _ y _ z _ => add_assoc x y z
theorem p188 : ∀ e : ℤ, (∀ a : ℤ, a + e + (-1) = a ∧ e + a + (-1) = a) ↔ e = 1 :=
  fun e => ⟨fun h => by have := (h 0).1; omega, fun h a => by omega⟩
theorem p189 : ∀ e : ℤ, (∀ a : ℤ, a + e + (6) = a ∧ e + a + (6) = a) ↔ e = -6 :=
  fun e => ⟨fun h => by have := (h 0).1; omega, fun h a => by omega⟩
theorem p190 : ¬ ((3 : ℝ) + ((3 : ℝ) / 4) + 3 * ((3 : ℝ) / 4) = 0) :=
  by norm_num
theorem p191 : (4 : ℝ) + ((-4 : ℝ) / 1) = 0 ∧ (7 : ℝ) * ((1 : ℝ) / 7) = 1 :=
  by norm_num
theorem p192 : ¬ ((7 : ℝ) + ((7 : ℝ) / 8) + 7 * ((7 : ℝ) / 8) = 0) :=
  by norm_num
theorem p193 : (5 : ℝ) + ((-5 : ℝ) / 6) + 5 * ((-5 : ℝ) / 6) = 0 :=
  by norm_num
theorem p194 : ¬ ((fun x y => (![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → Fin 3) x y) 0 0 = 2 ∧ (fun x y => (![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → Fin 3) x y) 0 0 = 2) :=
  by decide +kernel
theorem p195 : ¬ ((∀ x, (fun x y => (![![3, 2, 1, 0], ![2, 0, 3, 1], ![1, 3, 0, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) 0 x = x ∧ (fun x y => (![![3, 2, 1, 0], ![2, 0, 3, 1], ![1, 3, 0, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) x 0 = x)) :=
  by decide +kernel
theorem p196 : (∀ x, (fun x y => (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) x y) 0 x = x ∧ (fun x y => (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) x y) x 0 = x) :=
  by decide +kernel
theorem p197 : ¬ ((fun x y => (![![3, 2, 0, 1], ![2, 3, 1, 0], ![0, 1, 2, 3], ![1, 0, 3, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 0 3 = 2 ∧ (fun x y => (![![3, 2, 0, 1], ![2, 3, 1, 0], ![0, 1, 2, 3], ![1, 0, 3, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 3 0 = 2) :=
  by decide +kernel
theorem p198 : (gr 6 [(1, 2), (1, 3), (1, 5), (2, 4), (3, 4), (3, 5), (5, 6)] (by decide)).V.filter (fun v => (gr 6 [(1, 2), (1, 3), (1, 5), (2, 4), (3, 4), (3, 5), (5, 6)] (by decide)).grad v % 2 = 1) = ({1, 3, 5, 6} : Finset ℕ) :=
  by decide +kernel
theorem p199 : (gr 6 [(1, 2), (1, 4), (1, 5), (1, 6), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)] (by decide)).V.filter (fun v => (gr 6 [(1, 2), (1, 4), (1, 5), (1, 6), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)] (by decide)).grad v % 2 = 1) = ({2, 3, 4, 6} : Finset ℕ) :=
  by decide +kernel
theorem p200 : 1 ∈ ({1, 3} : Finset ℕ) :=
  by decide +kernel
theorem p201 : (gr 4 [(1, 3), (1, 4), (2, 3), (2, 4)] (by decide)).grad 1 = 2 :=
  by decide +kernel
theorem p202 : ¬ ((.inl ({(1, 5), (3, 2), (3, 4), (4, 2), (4, 5), (5, 2)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 5), (2, 4), (3, 2), (3, 4), (4, 5), (5, 2)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p203 : ¬ ((.inl ({(2, 1), (2, 4), (3, 1), (3, 4), (5, 2)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 3}, {2, 4}, {2, 5}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p204 : ¬ ((.inr ({{1, 4}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{2, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p205 : ¬ ((.inr ({{1, 3}, {1, 4}, {2, 3}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 3), (1, 4), (2, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p206 : ¬ ((.inl ({(1, 2), (1, 3), (4, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 3), (2, 1), (4, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p207 : ¬ ((.inl ({(1, 2), (1, 3), (2, 4), (4, 3), (4, 5), (5, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 3}, {2, 4}, {3, 4}, {3, 5}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p208 : ¬ ((gr 4 [(1, 4), (2, 4), (3, 4)] (by decide)).E = ({{1, 4}, {2, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p209 : (gr 5 [(1, 2), (1, 3), (1, 5), (2, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 5}, {2, 5}, {4, 5}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p210 : ¬ ((gr 5 [(1, 2), (1, 3), (2, 4), (3, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 4}, {2, 4}, {3, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p211 : ¬ ((gr 5 [(1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p212 : ¬ ((gr 5 [(1, 3), (1, 5), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 5}, {2, 3}, {2, 4}, {3, 4}, {3, 5}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p213 : ¬ (({2, 3} : Finset ℕ) ∈ (gr 4 [(1, 2), (1, 3), (3, 4)] (by decide)).E) :=
  by decide +kernel
theorem p214 : ¬ (({1, 2} : Finset ℕ) ∈ (gr 5 [(1, 3), (1, 4), (1, 5), (2, 3), (3, 4)] (by decide)).E) :=
  by decide +kernel
theorem p215 : (gr 5 [(1, 2), (1, 5), (2, 3), (3, 4), (4, 5)] (by decide)).Eulersch :=
  ⟨[1, 5, 4, 3, 2, 1], 1, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem p216 : (gr 5 [(1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5)] (by decide)).V.val.map (gr 5 [(1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5)] (by decide)).grad = (([3, 3, 3, 2, 1] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p217 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([2, 2, 2, 2] : List ℕ) : Multiset ℕ) → G.E.card = 4 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([2, 2, 2, 2] : List ℕ).sum = 8 := by decide
  omega
theorem p218 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([4, 4, 3, 3, 3, 3, 2] : List ℕ) : Multiset ℕ) → G.E.card = 11 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([4, 4, 3, 3, 3, 3, 2] : List ℕ).sum = 22 := by decide
  omega
theorem p219 : ¬ (ZnSternFin 6 = ({1, 2, 3, 4, 5} : Finset ℕ)) :=
  by decide +kernel
theorem p220 : ¬ (ZnSternFin 8 = ({1, 3, 5} : Finset ℕ)) :=
  by decide +kernel
theorem p221 : ((({3, 4, 5, 6, 7} : Finset ℕ) ×ˢ ({3, 4, 5, 6, 7} : Finset ℕ)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 ≠ 1)).card = 2 :=
  by decide +kernel
theorem p222 : (gr 6 [(1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (2, 5), (4, 5), (4, 6)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 3, 1, 1, 4, 1] : List ℕ).getD v 0) (fun v => ([0, 0, 2, 1, 1, 2, 1] : List ℕ).getD v 0) (by decide +kernel)
theorem p223 : (gr 4 [(1, 2), (1, 4), (2, 3), (3, 4)] (by decide)).Eulersch :=
  by
  have t : (gr 4 [(1, 2), (1, 4), (2, 3), (3, 4)] (by decide)).Eulersch := ⟨[1, 4, 3, 2, 1], 1, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  have o : ¬ HatOffenenEulerweg (gr 4 [(1, 2), (1, 4), (2, 3), (3, 4)] (by decide)) := offen_nein_gerade _ (by decide +kernel)
  tauto
theorem p224 : (gr 7 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 5), (4, 6), (4, 7), (5, 6)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 1, 2, 1, 5, 4] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 1, 2, 1, 2, 3] : List ℕ).getD v 0) (by decide +kernel)
theorem p225 : ¬ ((¬ (gr 7 [(1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (6, 7)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 7 [(1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (6, 7)] (by decide)))) :=
  by
  have t : ¬ (gr 7 [(1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (6, 7)] (by decide)).Eulersch := eulertour_nein _ 4 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 7 [(1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 6), (3, 7), (4, 5), (4, 7), (6, 7)] (by decide)) := ⟨[6, 7, 3, 2, 6, 1, 7, 4, 5, 1, 4], 6, 4, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p226 : (gr 5 [(1, 4), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 4, 5, 1, 1] : List ℕ).getD v 0) (fun v => ([0, 0, 2, 2, 1, 1] : List ℕ).getD v 0) (by decide +kernel)
theorem p227 : ¬ ((gr 6 [(1, 2), (1, 3), (1, 5), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 6 [(1, 2), (1, 3), (1, 5), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : ¬ HatOffenenEulerweg (gr 6 [(1, 2), (1, 3), (1, 5), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)) := offen_nein_drei _ 1 4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  tauto
theorem p228 : ¬ (gr 6 [(1, 3), (2, 3), (2, 4), (3, 4), (4, 6), (5, 6)] (by decide)).Bipartit :=
  bipartit_nein _ [1, 3, 2, 4, 3, 1] 1 ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
theorem p229 : (gr 5 [(1, 2), (2, 3), (2, 5), (3, 4)] (by decide)).Baum :=
  baum_ja _ (zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 2, 3, 2] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 2, 3, 2] : List ℕ).getD v 0) (by decide +kernel)) (by decide +kernel)
theorem p230 : ¬ (gr 7 [(1, 2), (1, 3), (1, 6), (2, 3), (2, 6), (2, 7), (3, 4), (3, 5), (4, 5), (4, 6), (4, 7), (5, 7), (6, 7)] (by decide)).Baum :=
  baum_nein_anzahl _ (by decide +kernel)
theorem p231 : ∃ A B C : Finset ℕ, (A).card = 9 ∧ (B).card = 9 ∧ (C).card = 9 ∧ (A ∩ B).card = 3 ∧ (A ∩ C).card = 3 ∧ (B ∩ C).card = 3 ∧ (A ∩ B ∩ C).card = 2 ∧ (A ∪ B ∪ C).card = 20 :=
  ⟨({0, 1, 2, 3, 4, 15, 16, 18, 19} : Finset ℕ), ({5, 6, 7, 8, 9, 15, 17, 18, 19} : Finset ℕ), ({10, 11, 12, 13, 14, 16, 17, 18, 19} : Finset ℕ), by decide +kernel⟩
theorem p232 : ∃ A B C : Finset ℕ, (A).card = 11 ∧ (B).card = 9 ∧ (C).card = 11 ∧ (A ∩ B).card = 4 ∧ (A ∩ C).card = 4 ∧ (B ∩ C).card = 4 ∧ (A ∩ B ∩ C).card = 3 ∧ (A ∪ B ∪ C).card = 22 :=
  ⟨({0, 1, 2, 3, 4, 5, 16, 17, 19, 20, 21} : Finset ℕ), ({6, 7, 8, 9, 16, 18, 19, 20, 21} : Finset ℕ), ({10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21} : Finset ℕ), by decide +kernel⟩
theorem p233 : ∃ A B C : Finset ℕ, (A).card = 7 ∧ (B).card = 5 ∧ (C).card = 7 ∧ (A ∩ B).card = 3 ∧ (A ∩ C).card = 3 ∧ (B ∩ C).card = 3 ∧ (A ∩ B ∩ C).card = 2 ∧ (A ∪ B ∪ C).card = 12 :=
  ⟨({0, 1, 2, 7, 8, 10, 11} : Finset ℕ), ({3, 7, 9, 10, 11} : Finset ℕ), ({4, 5, 6, 8, 9, 10, 11} : Finset ℕ), by decide +kernel⟩
theorem p234 : ∃ A B : Finset ℕ, A.card = 7 ∧ B.card = 7 ∧ (A ∩ B).card = 5 :=
  ⟨Finset.range 7, Finset.Ico 2 9, by decide +kernel⟩
theorem p235 : ∀ A B C : Finset ℕ, (A).card = 12 → (B).card = 8 → (A ∩ B).card = 5 → (A ∩ C).card = 4 → (B ∩ C).card = 2 → (A ∩ B ∩ C).card = 2 → (A ∪ B ∪ C).card = 18 → (C).card = 7 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p236 : (Finset.Icc (2 : ℤ) (6)).card = 5 :=
  by decide +kernel
theorem p237 : (Finset.Ioc (-1 : ℤ) (3)).card = 4 :=
  by decide +kernel
theorem p238 : ¬ (({1, 2, 6, 8} : Finset ℕ) ∩ ({3, 4, 6, 7} : Finset ℕ) = ∅) :=
  by decide +kernel
theorem p239 : Fintype.card (Fin 4 → Fin 2) = 16 :=
  by simp
theorem p240 : ¬ ((1, 1) ∈ ({(1, 2), (1, 4), (3, 2), (4, 2)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p241 : ({(1, 2), (1, 3), (3, 4), (4, 3)} : Finset (ℕ × ℕ)) ⊆ ({(1, 2), (1, 3), (1, 4), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(1, 2), (1, 3), (1, 4), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(1, 2), (1, 3), (1, 4), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(1, 2), (1, 3), (1, 4), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(1, 2), (1, 3), (1, 4), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)).powerset, ({(1, 2), (1, 3), (3, 4), (4, 3)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(1, 2), (1, 3), (1, 4), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p242 : ({(2, 3), (3, 1), (3, 2)} : Finset (ℕ × ℕ)) ⊆ ({(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ)).powerset, ({(2, 3), (3, 1), (3, 2)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p243 : ∀ t : ℝ, (fun x : ℝ => (x - (2)) / 6) (6 * t + (2)) = t :=
  by intro t; ring
theorem p244 : ¬ (∀ t : ℝ, (fun x : ℝ => (x + (1)) / 6) (6 * t + (1)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p245 : ¬ (∀ t : ℝ, (fun x : ℝ => x / 5 - (2)) (5 * t + (2)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p246 : ∃ f : Fin 4 → Fin 4, ∀ c, (Finset.univ.filter (fun x => f x = c)).card < 2 :=
  ⟨fun i => ⟨i.1 % 4, Nat.mod_lt _ (by decide +kernel)⟩, by decide +kernel⟩
theorem p247 : ∃ f : Fin 3 → Fin 3, ∀ c, (Finset.univ.filter (fun x => f x = c)).card < 2 :=
  ⟨fun i => ⟨i.1 % 3, Nat.mod_lt _ (by decide +kernel)⟩, by decide +kernel⟩
theorem p248 : ∀ n ∈ Finset.Icc 6 40, 2 ^ n > 10 * n :=
  by decide +kernel
theorem p249 : ∀ n ∈ Finset.Icc 3 40, n ^ 2 ≥ n + 6 :=
  by decide +kernel
theorem p250 : (([[0, 0, 1, 0, 0], [0, 0, 0, 0, 0], [1, 0, 0, 1, 0], [0, 0, 1, 0, 1], [0, 0, 0, 1, 0]] : List (List ℕ)).map List.sum).sum = 2 * 3 :=
  by decide +kernel
theorem p251 : (((Finset.Icc 1 6) ×ˢ (Finset.Icc 1 6)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 2), (1, 5), (2, 4), (3, 4), (3, 5), (4, 5), (4, 6)} : Finset (ℕ × ℕ)))).card = 8 :=
  by decide +kernel
theorem p252 : ∃ f : Fin 4 → Fin 3, ∀ e ∈ ([(0, 2), (0, 3), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p253 : ∃ f : Fin 4 → Fin 3, ∀ e ∈ ([(0, 1), (0, 3), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p254 : ∃ f : Fin 4 → Fin 3, ∀ e ∈ ([(0, 1), (0, 3), (1, 2), (1, 3)] : List (Fin 4 × Fin 4)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p255 : ∃ f : Fin 4 → Fin 4, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0)] : List (Fin 4 × Fin 4))) = decide ((f u, f v) ∈ ([(0, 1), (1, 0), (1, 2), (1, 3), (2, 1), (3, 1)] : List (Fin 4 × Fin 4))) :=
  ⟨![1, 0, 2, 3], by decide +kernel⟩
theorem p256 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.neg (.var 1)) : Formel (Fin 2))) = [true, false, true, false] :=
  by decide +kernel
theorem p257 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.oder (.var 1) (.var 0)) : Formel (Fin 2))) = [false, true, true, true] :=
  by decide +kernel
theorem p258 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.var 1) (.neg (.oder (.neg (.var 0)) (.var 1)))) : Formel (Fin 2))) = [false, false, false, false] :=
  by decide +kernel
theorem p259 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.oder (.var 1) (.var 1)) : Formel (Fin 2))) = [false, true, false, true] :=
  by decide +kernel
theorem p260 : ∀ c : Fin 3, ((c ≠ 1 → c ≠ 2) ∧ (c ≠ 0 → c = 2)) ↔ c = 0 :=
  by decide +kernel
theorem p261 : ∀ c : Fin 3, ((c ≠ 2 → c = 1) ∧ (c ≠ 0 → c = 2)) ↔ c = 2 :=
  by decide +kernel
theorem p262 : ∀ c : Fin 3, ((c ≠ 2 → c ≠ 1) ∧ (c ≠ 1 → c ≠ 2)) ↔ c = 0 :=
  by decide +kernel
theorem p263 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c = 1) ∧ (c ≠ 1 → c ≠ 0)) ↔ c = 2) :=
  by decide +kernel
theorem p264 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c = 2) ∧ (c ≠ 0 → c ≠ 2)) ↔ c = 2) :=
  by decide +kernel
theorem p265 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c ≠ 1) ∧ (c ≠ 1 → c = 2)) ↔ c = 0) :=
  by decide +kernel
theorem p266 : ∀ c : Fin 3, ((c ≠ 1 → c ≠ 2) ∧ (c ≠ 2 → c ≠ 1)) ↔ c = 0 :=
  by decide +kernel
theorem p267 : ∀ B : Fin 3 → Bool, wert B ((.und (.oder (.var 0) (.var 1)) (.neg (.var 2))) : Formel (Fin 3)) = wert B ((.und (.oder (.var 0) (.var 1)) (.neg (.var 2))) : Formel (Fin 3)) :=
  by decide +kernel
theorem p268 : ¬ (Aequivalent ((.und (.var 0) (.oder (.var 1) (.var 2))) : Formel (Fin 3)) ((.oder (.und (.var 0) (.var 1)) (.var 2)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p269 : ((Finset.Icc 1 20).filter (fun x => (5 ∣ x))).card = 4 :=
  by decide +kernel
theorem p270 : ((Finset.Icc 1 20).filter (fun x => (4 ∣ x))).card = 5 :=
  by decide +kernel
theorem p271 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (x ∈ A \ B ↔ (x ∈ A ∨ x ∈ B)) :=
  by decide +kernel
theorem p272 : ((Finset.Icc 1 15).filter (fun x => 3 ∣ x ∨ 5 ∣ x)).card = 7 :=
  by decide +kernel
theorem p273 : ((Finset.Icc 1 20).filter (fun x => 3 ∣ x ∨ 5 ∣ x)).card = 9 :=
  by decide +kernel
theorem p274 : ((Finset.Icc 1 12).image (fun x => (Finset.Icc 1 12).filter (fun y => y % 3 = x % 3))).card = 3 :=
  by decide +kernel
theorem p275 : ((Finset.Icc 1 8 ×ˢ Finset.Icc 1 8).filter (fun p => (p.1 ∣ p.2))).card = 20 :=
  by decide +kernel
theorem p276 : Function.Injective (fun x : ℤ => -x) ∧ Function.Surjective (fun x : ℤ => -x) :=
  ⟨fun a b h => by simp only at h; omega, fun y => ⟨-y, by simp⟩⟩
theorem p277 : ∀ a b c d e f : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ e → 1 ≤ f → (a < c) → (c < e) → (a < e) :=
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
theorem p278 : ∀ a b c d e f : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ e → 1 ≤ f → (a + b = c + d) → (c + d = e + f) → (a + b = e + f) :=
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
theorem p279 : ¬ (klasse (kongruent 5) 8 = {y | ∃ i : ℤ, y = 2 + 5 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p280 : ¬ (klasse (kongruent 6) 10 = {y | ∃ i : ℤ, y = 5 + 6 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p281 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = x + x} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 5, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p282 : ¬ ({x : ℕ | 1 ≤ x ∧ 1 ≤ x ^ 2} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 2
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 6, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p283 : ¬ (Aequivalent ((.neg (.neg (.oder (.var 0) (.var 1)))) : Formel (Fin 2)) ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p284 : ¬ (2 ^ 3 > 3 ^ 2) :=
  by decide
theorem p285 : 2 ^ 17 > 17 ^ 2 :=
  by decide
theorem p286 : 2 ^ 31 > 31 ^ 2 :=
  by decide
theorem p287 : 2 ^ 45 > 45 ^ 2 :=
  by decide
theorem p288 : 2 ^ 59 > 59 ^ 2 :=
  by decide
theorem p289 : 2 ^ 73 > 73 ^ 2 :=
  by decide
theorem p290 : 2 ^ 87 > 87 ^ 2 :=
  by decide
theorem p291 : ∀ n : ℤ, (2 : ℤ) ∣ n * (n + 1) * (n + 2) :=
  fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by
  push_cast
  generalize (n : ZMod 2) = x
  revert x; decide)
theorem p292 : ¬ ∀ n : ℤ, 1 ≤ n → (12 : ℤ) ∣ n * (n + 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p293 : ¬ ∀ n : ℤ, 1 ≤ n → (4 : ℤ) ∣ n ^ 3 + 2 * n :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p294 : ¬ Sicher 3 3 6 :=
  sicher_nicht (fun x => ⟨x.1 % 3, Nat.mod_lt _ (by decide)⟩) (by decide +kernel)
theorem p295 : rekursion 3 1 (-1) 3 = 0 :=
  by decide +kernel
theorem p296 : rekursion 0 2 (1) 3 = 7 :=
  by decide +kernel
theorem p297 : rekursion 1 2 (2) 2 = 10 :=
  by decide +kernel
theorem p298 : rekursion 2 1 (-1) 2 = 0 :=
  by decide +kernel
theorem p299 : rekursion 2 1 (2) 2 = 6 :=
  by decide +kernel
theorem p300 : ∀ x ∈ Finset.Ico (0 : ℤ) 3, ∀ y ∈ Finset.Ico (0 : ℤ) 3, ∀ z ∈ Finset.Ico (0 : ℤ) 3, (fun a b : ℤ => (a * b) % 3) ((fun a b : ℤ => (a * b) % 3) x y) z = (fun a b : ℤ => (a * b) % 3) x ((fun a b : ℤ => (a * b) % 3) y z) :=
  by decide +kernel
theorem p301 : ∀ x ∈ Finset.Ico (0 : ℤ) 4, ∀ y ∈ Finset.Ico (0 : ℤ) 4, ∀ z ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => max a b) ((fun a b : ℤ => max a b) x y) z = (fun a b : ℤ => max a b) x ((fun a b : ℤ => max a b) y z) :=
  by decide +kernel
theorem p302 : 7 ∈ Finset.Ico (0 : ℤ) 8 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 8, (∀ x ∈ Finset.Ico (0 : ℤ) 8, (fun a b : ℤ => min a b) x y = x ∧ (fun a b : ℤ => min a b) y x = x) ↔ y = 7 :=
  by decide +kernel
theorem p303 : 3 ∈ Finset.Ico (0 : ℤ) 4 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 4, (∀ x ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => (a + b + 1) % 4) x y = x ∧ (fun a b : ℤ => (a + b + 1) % 4) y x = x) ↔ y = 3 :=
  by decide +kernel
theorem p304 : 4 ∈ Finset.Ico (0 : ℤ) 6 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 6, (∀ x ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (a + b + 2) % 6) x y = x ∧ (fun a b : ℤ => (a + b + 2) % 6) y x = x) ↔ y = 4 :=
  by decide +kernel
theorem p305 : IstGruppe (Zn 10) (addMod 10) :=
  (zn_add_gruppe 10 (by decide)).toIstGruppe
theorem p306 : ¬ (IstGruppe (Zn 4) (mulMod 4)) :=
  zn_mal_nicht (by decide)
theorem p307 : ¬ (IstKoerper (Zn 4) (addMod 4) (mulMod 4) 0) :=
  fun h => absurd ((zp_koerper_iff 4 (by decide)).1 h) (by norm_num)
theorem p308 : 2 ^ 4 % 11 = 5 :=
  by decide +kernel
theorem p309 : ¬ HatInverse (Set.univ : Set ℤ) (· * ·) :=
  fun ⟨e, _, hn, hi⟩ => by
  have he := (hn 1 trivial).1
  obtain ⟨y, hy, h1, h2⟩ := hi 2 trivial
  try simp only at he h1
  simp only [mul_one] at he; omega
theorem p310 : ∀ v ∈ (gr 8 [(1, 2), (1, 8), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)] (by decide)).V, (gr 8 [(1, 2), (1, 8), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)] (by decide)).grad v = 2 :=
  by decide +kernel
theorem p311 : 8 ∈ ZnSternFin 9 ∧ ∀ y ∈ ZnSternFin 9, (mulMod 9 8 y = 1) ↔ y = 8 :=
  by decide +kernel
theorem p312 : 7 ∈ ZnSternFin 11 ∧ ∀ y ∈ ZnSternFin 11, (mulMod 11 8 y = 1) ↔ y = 7 :=
  by decide +kernel
theorem p313 : Aequivalent ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p314 : ¬ (Aequivalent ((.und (.var 1) (.var 0)) : Formel (Fin 2)) ((.oder (.var 1) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p315 : ¬ (Aequivalent ((.impl (.oder (.neg (.var 2)) (.neg (.var 0))) (.var 1)) : Formel (Fin 3)) ((.und (.oder (.neg (.var 2)) (.neg (.var 0))) (.var 1)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p316 : ¬ (Aequivalent ((.aequiv (.neg (.var 1)) (.var 0)) : Formel (Fin 2)) ((.impl (.neg (.var 1)) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p317 : Aequivalent ((.aequiv (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2)) ((.aequiv (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p318 : ¬ (Aequivalent ((.und (.var 1) (.var 0)) : Formel (Fin 2)) ((.und (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p319 : ¬ (Aequivalent ((.impl (.und (.var 1) (.neg (.var 0))) (.neg (.var 2))) : Formel (Fin 3)) ((.impl (.oder (.var 0) (.neg (.var 2))) (.var 1)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p320 : ¬ (Aequivalent ((.impl (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) ((.und (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p321 : ¬ (Aequivalent ((.aequiv (.und (.var 0) (.var 2)) (.var 1)) : Formel (Fin 3)) ((.aequiv (.und (.neg (.var 1)) (.var 2)) (.var 0)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p322 : ¬ (Aequivalent ((.oder (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2)) ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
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
