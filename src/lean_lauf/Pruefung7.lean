import PruefVorspann
set_option maxRecDepth 100000
set_option linter.all false
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel DiskreteStrukturen.Relationen DiskreteStrukturen.Beweise
open DiskreteStrukturen.Algebra DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph Pruef
theorem p0 : wert ![false, true] ((.aequiv (.var 0) (.neg (.var 1))) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p1 : (![false, false] : Fin 2 → Bool) ∈ ({![false, false], ![true, false]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p2 : ∀ B : Fin 2 → Bool, wert B ((.oder (.neg (.var 1)) (.var 0)) : Formel (Fin 2)) = true ↔ B ∈ ({![false, false], ![true, false], ![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p3 : ∀ B : Fin 2 → Bool, wert B ((.impl (.neg (.var 0)) (.und (.var 0) (.var 1))) : Formel (Fin 2)) = false ↔ B ∈ ({![false, false], ![false, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p4 : wert ![true, true] ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p5 : ¬ ((∀ x ∈ ({4, 5, 6, 7, 9} : Finset ℕ), (¬ (2 ∣ x)))) :=
  by decide +kernel
theorem p6 : Fintype.card (Belegung (Fin 3)) = 8 :=
  (Fintype.card_fun).trans (by decide +kernel)
theorem p7 : modelle ((.impl (.aequiv (.var 2) (.var 1)) (.oder (.neg (.var 2)) (.var 0))) : Formel (Fin 3)) = 7 :=
  by decide +kernel
theorem p8 : ¬ (Aequivalent ((.neg (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.und (.neg (.var 0)) (.neg (.neg (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p9 : ¬ (Aequivalent ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.und (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p10 : ¬ (Aequivalent ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.neg (.und (.var 1) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p11 : ¬ (Aequivalent ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.und (.neg (.var 1)) (.und (.neg (.var 0)) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p12 : Vollstaendig ∅ {jNicht} {jOder} :=
  voll_nicht_oder
theorem p13 : Vollstaendig {false} ∅ {jImpl} :=
  voll_impl_falsch
theorem p14 : ¬ (Aequivalent ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) ((.neg (.und (.var 0) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p15 : Tautologie ((.oder (.impl (.var 0) (.oder (.var 1) (.var 1))) (.var 0)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p16 : ¬ Erfuellbar ((.und (.oder (.neg (.var 0)) (.und (.neg (.var 1)) (.neg (.var 0)))) (.und (.und (.neg (.var 1)) (.neg (.var 0))) (.var 1))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p17 : Erfuellbar ((.aequiv (.aequiv (.neg (.var 0)) (.impl (.neg (.var 1)) (.var 0))) (.oder (.neg (.var 0)) (.oder (.var 1) (.var 1)))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.aequiv (.aequiv (.neg (.var 0)) (.impl (.neg (.var 1)) (.var 0))) (.oder (.neg (.var 0)) (.oder (.var 1) (.var 1)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p18 : ¬ (Tautologie ((.oder (.aequiv (.neg (.var 1)) (.und (.var 1) (.var 0))) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p19 : ¬ (Tautologie ((.impl (.und (.impl (.var 0) (.var 1)) (.impl (.var 0) (.var 2))) (.impl (.var 1) (.var 2))) : Formel (Fin 3))) :=
  by decide +kernel
theorem p20 : (∀ x ∈ ({1, 2, 3, 4, 5} : Finset ℕ), (∃ y ∈ ({1, 2, 3, 4, 5} : Finset ℕ), (3 ∣ (x + y)))) :=
  by decide +kernel
theorem p21 : ∀ (α : Type) (P Q : α → Prop), (((∃ x, P x) ∨ (∃ x, Q x)) ↔ (∃ x, P x ∨ Q x)) :=
  fun α P Q => by first | exact forall_and | exact forall_and.symm | exact exists_or | exact exists_or.symm
theorem p22 : ¬ ∀ P : Fin 2 → Fin 2 → Bool, ((¬ (∃ x, ∀ y, (P x y = true))) ↔ (∀ x, ∀ y, ¬ (P x y = true))) :=
  by decide +kernel
theorem p23 : ((Finset.Icc 1 30).filter (fun x => (¬ (4 ∣ x)))).card = 23 :=
  by decide +kernel
theorem p24 : (∅ : Finset ℕ) ⊆ ({2, 4, 5, 7} : Finset ℕ) :=
  by decide +kernel
theorem p25 : ¬ ((.inr (∅ : Finset ℕ) : ℕ ⊕ Finset ℕ) ∈ ({.inl 2, .inl 3, .inl 7, .inl 8, .inl 9} : Finset (ℕ ⊕ Finset ℕ))) :=
  by decide +kernel
theorem p26 : (∅ : Finset (ℕ ⊕ Finset (ℕ ⊕ Finset ℕ))).powerset.powerset.card = 2 :=
  by first | decide +kernel | simp [Finset.pair_comm]
theorem p27 : ¬ (({2, 3, 4, 5, 6} : Finset ℕ) ∩ ({6, 7, 9} : Finset ℕ) = ({2, 3, 4, 5} : Finset ℕ)) :=
  by decide +kernel
theorem p28 : ¬ (({1, 2, 4, 7, 8} : Finset ℕ) ∩ ({3, 4, 6, 9} : Finset ℕ) = ({1, 2, 7, 8} : Finset ℕ)) :=
  by decide +kernel
theorem p29 : ¬ (({5, 6, 9} : Finset ℕ) ∩ ({8, 9} : Finset ℕ) = ({5, 6, 8, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p30 : ¬ (({2, 5, 6, 7, 8} : Finset ℕ) ∪ ({2, 5, 6, 8, 9} : Finset ℕ) = ({9} : Finset ℕ)) :=
  by decide +kernel
theorem p31 : ¬ (({1, 2, 5, 6, 7} : Finset ℕ) ∩ ({3, 5} : Finset ℕ) = ({1, 2, 6, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p32 : 2 ∈ ({2, 3, 4, 5, 7, 8, 9} : Finset ℕ) :=
  by decide +kernel
theorem p33 : ({1, 2, 6, 7} : Finset ℕ) ∩ ({6, 7, 9} : Finset ℕ) = ({6, 7} : Finset ℕ) :=
  by decide +kernel
theorem p34 : ({1, 4, 5, 6} : Finset ℕ) ∪ ({1, 3, 5, 6, 8, 9} : Finset ℕ) = ({1, 3, 4, 5, 6, 8, 9} : Finset ℕ) :=
  by decide +kernel
theorem p35 : ((({1, 2, 3, 4, 7} : Finset ℕ) ∩ ({2, 3, 4, 6, 9} : Finset ℕ)) ∪ ({1, 2, 4, 5, 6, 9} : Finset ℕ)).card = 7 :=
  by decide +kernel
theorem p36 : ¬ ∀ A B C U : Finset ℕ, A ∩ B = ∅ → A = ∅ ∨ B = ∅ :=
  fun h => absurd (h ({0} : Finset ℕ) ({1} : Finset ℕ) (∅ : Finset ℕ) {0, 1, 2, 3, 4}) (by decide)
theorem p37 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (A ⊆ B ↔ (x ∈ A ∨ x ∈ B)) :=
  by decide +kernel
theorem p38 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (x ∈ A ∩ B ↔ (x ∈ A ∨ x ∈ B)) :=
  by decide +kernel
theorem p39 : (({1, 2, 5, 6} : Finset ℕ) ×ˢ ({1, 2, 5, 6} : Finset ℕ)).card = 16 :=
  by decide +kernel
theorem p40 : ¬ ((2, 199) ∈ ({3, 5} : Finset ℕ) ×ˢ ({197, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p41 : ¬ ((6, 198) ∈ ({1, 3} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ)) :=
  by decide +kernel
theorem p42 : ¬ ((6, 198) ∈ ({2, 3} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p43 : ¬ ((3, 199) ∈ ({2, 5} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p44 : ¬ ((4, 198) ∈ ({1, 4} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p45 : (5, 199) ∈ ({4, 5} : Finset ℕ) ×ˢ ({197, 199} : Finset ℕ) :=
  by decide +kernel
theorem p46 : ∃ A B : Finset ℕ, A.card = 1 ∧ B.card = 1 ∧ (A ∩ B).card = 0 :=
  ⟨Finset.range 1, Finset.Ico 1 2, by decide +kernel⟩
theorem p47 : ∃ A B : Finset ℕ, A.card = 4 ∧ B.card = 3 ∧ (A ∩ B).card = 2 :=
  ⟨Finset.range 4, Finset.Ico 2 5, by decide +kernel⟩
theorem p48 : ¬ ((((Finset.range 8).filter (fun m => m.testBit 2)) ∩ (((Finset.range 8).filter (fun m => m.testBit 1)) ∪ ((Finset.range 8).filter (fun m => m.testBit 0)))) = ({2, 3, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p49 : ¬ ((((Finset.range 8).filter (fun m => m.testBit 0)) ∩ ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({0, 2, 3, 4, 6, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p50 : ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1))) = ({0, 1, 4, 5} : Finset ℕ) :=
  by decide +kernel
theorem p51 : ¬ (((Finset.range 4) \ ((Finset.range 4).filter (fun m => m.testBit 0))) = ({3} : Finset ℕ)) :=
  by decide +kernel
theorem p52 : (((Finset.range 8).filter (fun m => m.testBit 2)) ∩ ((Finset.range 8).filter (fun m => m.testBit 1))) = ({6, 7} : Finset ℕ) :=
  by decide +kernel
theorem p53 : ¬ ((((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1))) ∩ ((Finset.range 8).filter (fun m => m.testBit 2))) = ({0, 2, 4, 5, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p54 : (((Finset.range 4) \ ((Finset.range 4).filter (fun m => m.testBit 0))) ∩ ((Finset.range 4) \ ((Finset.range 4).filter (fun m => m.testBit 1)))) = ({0} : Finset ℕ) :=
  by decide +kernel
theorem p55 : (Finset.powersetCard 2 (Finset.range 4)).card = 6 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p56 : ∀ A B : Finset ℕ, A.card = 13 → B.card = 9 → (A ∩ B).card = 5 → (A ∪ B).card = 17 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p57 : ∀ A B : Finset ℕ, A.card = 7 → B.card = 3 → (A ∩ B).card = 1 → (A ∪ B).card = 9 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p58 : ∀ A B : Finset ℕ, A.card = 13 → B.card = 7 → (A ∩ B).card = 6 → (A ∪ B).card = 14 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p59 : ¬ (∀ s ∈ ([1, -1] : List ℤ), (-1 : ℤ) ^ (({1, 2} : Finset (Fin 4)).card + 1) = s) :=
  by decide +kernel
theorem p60 : ¬ (∀ s ∈ ([0] : List ℤ), (-1 : ℤ) ^ (({0, 1} : Finset (Fin 3)).card + 1) = s) :=
  by decide +kernel
theorem p61 : ∃ A B : Finset ℕ, A.card = 11 ∧ B.card = 12 ∧ (A ∩ B).card = 5 :=
  ⟨Finset.range 11, Finset.Ico 6 18, by decide +kernel⟩
theorem p62 : ∃ A B : Finset ℕ, A.card = 5 ∧ B.card = 9 ∧ (A ∩ B).card = 2 :=
  ⟨Finset.range 5, Finset.Ico 3 12, by decide +kernel⟩
theorem p63 : ∃ A B : Finset ℕ, A.card = 9 ∧ B.card = 12 ∧ (A ∩ B).card = 5 :=
  ⟨Finset.range 9, Finset.Ico 4 16, by decide +kernel⟩
theorem p64 : reflexiv (({(0, 0), (1, 1), (1, 2), (2, 0), (2, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) :=
  (reflexiv_coe _).2 (by decide +kernel)
theorem p65 : symmetrisch (({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) :=
  (symmetrisch_coe _).2 (by decide +kernel)
theorem p66 : ((Finset.Icc 1 13).image (fun x => (Finset.Icc 1 13).filter (fun y => y % 3 = x % 3))).card = 3 :=
  by decide +kernel
theorem p67 : ((Finset.Icc 1 7 ×ˢ Finset.Icc 1 7).filter (fun p => (p.1 ≤ p.2))).card = 28 :=
  by decide +kernel
theorem p68 : ¬ (bijektiv (![0, 2, 3] : Fin 3 → Fin 4)) :=
  by decide +kernel
theorem p69 : ¬ (Function.Injective (fun x : ℤ => x.natAbs) ∧ Function.Surjective (fun x : ℤ => x.natAbs)) :=
  by
  first
  | exact fun h => absurd h.1 (fun h => absurd (h (show (1 : ℤ).natAbs = (-1 : ℤ).natAbs from rfl)) (by decide))
  | exact fun h => absurd h.2 (fun y => ⟨(y : ℤ), by simp⟩)
theorem p70 : abzaehlbar (Finset.Icc 1 100 : Finset ℕ) :=
  Or.inl (Finset.finite_toSet _)
theorem p71 : komp (({(1000, 2), (1001, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1004), (3, 1004), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1001, 1004), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p72 : ¬ (komp (({(1000, 3), (1000, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (2, 1003), (4, 1003), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1004), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p73 : ¬ (komp (({(1000, 4), (1001, 3), (1002, 2), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (0, 1004), (3, 1004), (4, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1001, 1004), (1002, 1004), (1002, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p74 : ¬ (komp (({(1000, 3), (1000, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (2, 1006), (3, 1003), (4, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1006), (1002, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p75 : ¬ (komp (({(1000, 4), (1001, 2), (1002, 1), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1005), (1, 1006), (3, 1004), (3, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p76 : ¬ ((1000, 1004) ∈ komp (({(1000, 4), (1001, 1), (1001, 2), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (1, 1005), (3, 1003), (4, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p77 : (1002, 1004) ∈ komp (({(1000, 3), (1001, 1), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1005), (2, 1004), (2, 1005), (4, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p78 : (komp (({(1000, 3), (1001, 1), (1002, 1), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1006), (2, 1006), (3, 1003), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 3 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p79 : ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → (a * b = a * b) :=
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
theorem p80 : ¬ (((5 : ℤ) * (6 : ℤ) = (5 : ℤ) * (2 : ℤ))) :=
  by decide +kernel
theorem p81 : ¬ (((3 : ℤ) + (6 : ℤ) = (4 : ℤ) + (7 : ℤ))) :=
  by decide +kernel
theorem p82 : ¬ (((5 : ℤ) + 2 * (4 : ℤ) = (3 : ℤ) + 2 * (3 : ℤ))) :=
  by decide +kernel
theorem p83 : ¬ (((4 : ℤ) - (5 : ℤ) = (6 : ℤ) - (3 : ℤ))) :=
  by decide +kernel
theorem p84 : ¬ (((4 : ℤ) + 2 * (6 : ℤ) = (2 : ℤ) + 2 * (6 : ℤ))) :=
  by decide +kernel
theorem p85 : ¬ ((max (6 : ℤ) (4 : ℤ) = max (5 : ℤ) (1 : ℤ))) :=
  by decide +kernel
theorem p86 : ¬ (umkehr (({(2, 1), (2, 4), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 1), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p87 : ¬ (umkehr (({(1007, 1008), (1009, 1010), (1011, 1012)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1008, 1007), (1009, 1010), (1011, 1012)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p88 : ¬ (umkehr (({(1, 3), (2, 1), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (1, 4), (3, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p89 : ¬ (umkehr (({(1007, 1008), (1009, 1016), (1011, 1012)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1008, 1007), (1016, 1009)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p90 : umkehr (({(1007, 1008), (1013, 1014), (1013, 1019)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1008, 1007), (1014, 1013), (1019, 1013)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p91 : (1, 3) ∈ umkehr (({(1, 2), (1, 3), (2, 3), (3, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p92 : komp (({(2, 2), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p93 : ¬ (komp (({(2, 2), (2, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (2, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (2, 4), (3, 2), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p94 : komp (({(1, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p95 : komp (({(1, 2), (2, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 2), (2, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (2, 2), (3, 3), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p96 : ¬ (komp (({(1, 1), (1, 4), (3, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (1, 4), (3, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (1, 4), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p97 : ¬ (komp (({(1, 1), (1, 3), (2, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (1, 3), (2, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (1, 3), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p98 : ¬ ((1001, 5) ∈ ({(1001, 1), (1002, 1), (1002, 3), (1002, 4)} : Finset (ℕ × ℕ)) ∧ (5, 1005) ∈ ({(0, 1003), (1, 1003), (1, 1005), (2, 1006), (5, 1005)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p99 : (1000, 1) ∈ ({(1000, 1), (1000, 4), (1002, 1), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (1, 1006) ∈ ({(0, 1004), (1, 1003), (1, 1006), (4, 1005), (5, 1003)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p100 : (1000, 2) ∈ ({(1000, 1), (1000, 2), (1001, 2), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (2, 1004) ∈ ({(0, 1003), (2, 1004), (2, 1005), (5, 1005)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p101 : ¬ ((1001, 1) ∈ ({(1001, 2), (1001, 4), (1002, 1), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (1, 1005) ∈ ({(0, 1006), (1, 1004), (3, 1006), (4, 1005), (5, 1005)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p102 : ¬ ((1001, 5) ∈ ({(1001, 2), (1001, 3), (1002, 2)} : Finset (ℕ × ℕ)) ∧ (5, 1006) ∈ ({(1, 1004), (3, 1005), (3, 1006), (4, 1005), (5, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p103 : ¬ ((1002, 2) ∈ ({(1001, 2), (1001, 4), (1002, 4)} : Finset (ℕ × ℕ)) ∧ (2, 1006) ∈ ({(1, 1005), (2, 1005), (2, 1006), (4, 1006), (5, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p104 : ¬ ((36 : ℤ) % 4 = 1) :=
  by decide +kernel
theorem p105 : (17 : ℤ) % 7 = 3 :=
  by decide +kernel
theorem p106 : ¬ ((-7 : ℤ) % 8 = 0) :=
  by decide +kernel
theorem p107 : ¬ ((29 : ℤ) % 4 = 0) :=
  by decide +kernel
theorem p108 : ¬ ((-14 : ℤ) % 6 = 1) :=
  by decide +kernel
theorem p109 : ¬ (klasse (kongruent 4) (11) = klasse (kongruent 4) (14)) :=
  fun h => absurd ((klassen_gleich _ _ _).1 h) (by decide +kernel)
theorem p110 : ¬ (klasse (kongruent 3) (-12) = klasse (kongruent 3) (-7)) :=
  fun h => absurd ((klassen_gleich _ _ _).1 h) (by decide +kernel)
theorem p111 : ¬ (klasse (kongruent 4) 7 = {y | ∃ i : ℤ, y = 2 + 4 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p112 : ¬ (klasse (kongruent 3) 5 = {y | ∃ i : ℤ, y = 1 + 3 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p113 : klasse (kongruent 3) 4 = {y | ∃ i : ℤ, y = 1 + 3 * i} :=
  klasse_liste (by decide +kernel)
theorem p114 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(1, 3), (1, 6), (3, 6)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(1, 3), (1, 6), (3, 6)} : Finset (ℕ × ℕ)))))).card = 4) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(1, 3), (1, 6), (3, 6)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(1, 3), (1, 6), (3, 6)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(1, 3), (1, 6), (3, 6)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(1, 3), (1, 6), (3, 6)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(1, 3), (1, 6), (3, 6)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(1, 3), (1, 6), (3, 6)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p115 : ¬ (bijektiv (![3, 0, 1, 3] : Fin 4 → Fin 4)) :=
  by decide +kernel
theorem p116 : bijektiv (![2, 1, 3, 0] : Fin 4 → Fin 4) :=
  by decide +kernel
theorem p117 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ 1 < x ∧ z = 2 * x + 1} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 5, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p118 : ¬ ({x : ℕ | 1 ≤ x ∧ x < 4} = {x : ℕ | 1 ≤ x ∧ 4 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 4, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p119 : ¬ ({x : ℕ | 1 ≤ x ∧ 1 ≤ x ^ 2} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 2
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 16, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p120 : Aequivalent ((.und (.oder (.var 0) (.var 1)) (.oder (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.var 0) : Formel (Fin 2)) :=
  by decide +kernel
theorem p121 : (fun k : ℕ => k + 5) 9 = 14 :=
  by decide +kernel
theorem p122 : (fun k : ℕ => k + 7) 29 = 36 :=
  by decide +kernel
theorem p123 : Nat.Prime (3 ^ 2 + 3 + 41) :=
  by norm_num
theorem p124 : Nat.Prime (17 ^ 2 + 17 + 41) :=
  by norm_num
theorem p125 : Nat.Prime (31 ^ 2 + 31 + 41) :=
  by norm_num
theorem p126 : Nat.Prime (45 ^ 2 + 45 + 41) :=
  by norm_num
theorem p127 : Nat.Prime (59 ^ 2 + 59 + 41) :=
  by norm_num
theorem p128 : Nat.Prime (73 ^ 2 + 73 + 41) :=
  by norm_num
theorem p129 : ¬ Nat.Prime (87 ^ 2 + 87 + 41) :=
  by intro h; have := h.eq_one_or_self_of_dvd 43 (by norm_num); norm_num at this
theorem p130 : Nat.factorial 1 < 3 ^ 1 :=
  by decide
theorem p131 : ¬ (Nat.factorial 15 < 3 ^ 15) :=
  by decide
theorem p132 : ¬ (Nat.factorial 29 < 3 ^ 29) :=
  by decide
theorem p133 : ¬ (Nat.factorial 43 < 3 ^ 43) :=
  by decide
theorem p134 : ¬ (Nat.factorial 57 < 3 ^ 57) :=
  by decide
theorem p135 : ¬ (Nat.factorial 71 < 3 ^ 71) :=
  by decide
theorem p136 : ¬ (Nat.factorial 85 < 3 ^ 85) :=
  by decide
theorem p137 : ¬ (Nat.factorial 99 < 3 ^ 99) :=
  by decide
theorem p138 : (12 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p139 : (26 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p140 : (40 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p141 : (54 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p142 : (68 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p143 : (82 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p144 : (96 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p145 : ¬ Nat.Prime (2 ^ 9 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p146 : ¬ Nat.Prime (2 ^ 23 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p147 : ¬ Nat.Prime (2 ^ 37 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p148 : ¬ Nat.Prime (2 ^ 51 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p149 : ¬ Nat.Prime (2 ^ 65 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p150 : ¬ Nat.Prime (2 ^ 79 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p151 : ¬ Nat.Prime (2 ^ 93 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p152 : Nat.Prime (6 ^ 2 - 6 + 11) :=
  by norm_num
theorem p153 : ¬ Nat.Prime (20 ^ 2 - 20 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p154 : ¬ Nat.Prime (34 ^ 2 - 34 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p155 : Nat.Prime (48 ^ 2 - 48 + 11) :=
  by norm_num
theorem p156 : Nat.Prime (62 ^ 2 - 62 + 11) :=
  by norm_num
theorem p157 : Nat.Prime (76 ^ 2 - 76 + 11) :=
  by norm_num
theorem p158 : ¬ Nat.Prime (90 ^ 2 - 90 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 13 (by norm_num); norm_num at this
theorem p159 : (euklidZeile 56 44 2).2 = 8 :=
  by decide +kernel
theorem p160 : (euklidZeile 40 24 2).1 / (euklidZeile 40 24 2).2 = 2 :=
  by decide +kernel
theorem p161 : (euklidZeile 128 56 0).1 / (euklidZeile 128 56 0).2 = 2 :=
  by decide +kernel
theorem p162 : Nat.gcd 140 90 = 10 :=
  by decide +kernel
theorem p163 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (8 : ℕ) = y} = (({1, 4, 7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p164 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({2, 3} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p165 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({0, 3, 4, 5, 7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p166 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({0, 3, 4, 5, 6, 7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p167 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (5 : ℕ) = y} = (({2} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p168 : ¬ ∀ n : ℤ, 1 ≤ n → (9 : ℤ) ∣ n * (n + 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p169 : ¬ SicherNachbarn 6 6 :=
  fun h => absurd (h ((Finset.range 6).image (fun i => 2 * i + 1)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem p170 : ¬ (∀ n ≥ 1, summe (fun i => 2 * i - 1) n = 2 ^ n - 1) :=
  fun h => absurd (h 2 (by decide)) (by decide)
theorem p171 : ¬ (∀ n ≥ 1, summe (fun i => 2 * i) n = n * (n + 1) / 2) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p172 : summe (fun i => 2 * i - 1) 6 = 36 :=
  by decide +kernel
theorem p173 : rekursion 2 2 (2) 2 = 14 :=
  by decide +kernel
theorem p174 : fibAb 1 2 4 = 8 :=
  by decide +kernel
theorem p175 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 3, ∀ y ∈ Finset.Ico (0 : ℤ) 3, (fun a b : ℤ => (2 * a + b) % 3) x y = (fun a b : ℤ => (2 * a + b) % 3) y x) :=
  by decide +kernel
theorem p176 : 6 ∈ Finset.Ico (0 : ℤ) 7 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 7, (∀ x ∈ Finset.Ico (0 : ℤ) 7, (fun a b : ℤ => min a b) x y = x ∧ (fun a b : ℤ => min a b) y x = x) ↔ y = 6 :=
  by decide +kernel
theorem p177 : 9 ∈ Finset.Ico 1 11 ∧ ∀ y ∈ Finset.Ico 1 11, (mulMod 11 5 y = 1 ∧ mulMod 11 y 5 = 1) ↔ y = 9 :=
  by decide +kernel
theorem p178 : OrdnungAdd 8 4 2 :=
  by decide +kernel
theorem p179 : OrdnungAdd 20 15 4 :=
  by decide +kernel
theorem p180 : ¬ (IstGruppe (Zn 13) (mulMod 13)) :=
  zn_mal_nicht (by decide)
theorem p181 : IstKoerper (Zn 3) (addMod 3) (mulMod 3) 0 :=
  (zp_koerper_iff 3 (by decide)).2 (by norm_num)
theorem p182 : 0 ∈ Finset.range 5 ∧ ∀ y ∈ Finset.range 5, ((3 * y + 3) % 5 = 3) ↔ y = 0 :=
  by decide +kernel
theorem p183 : Nat.gcd 20 20 = 20 :=
  by decide +kernel
theorem p184 : 4 ^ 4 % 5 = 1 :=
  by decide +kernel
theorem p185 : IstGruppe ((({1, -1} : Finset ℤ) : Set ℤ) : Set ℤ) (· * ·) :=
  gruppe_ja (by decide +kernel)
theorem p186 : Assoziativ ({n | 1 ≤ n} : Set ℕ) max :=
  fun x _ y _ z _ => max_assoc x y z
theorem p187 : Assoziativ (Set.univ : Set (Set ℕ)) (· ∪ ·) :=
  fun x _ y _ z _ => Set.union_assoc x y z
theorem p188 : IstGruppe (Set.univ : Set ℤ) (fun a b => a + b + (1)) :=
  stern_gruppe (1)
theorem p189 : IstGruppe (Set.univ : Set ℤ) (fun a b => a + b + (2)) :=
  stern_gruppe (2)
theorem p190 : ∀ a b : ℝ, b ≠ 0 → (a + ((0 : ℝ) / 1) = a ∧ b * ((1 : ℝ) / 1) = b ∧ ((0 : ℝ) / 1) + a = a ∧ ((1 : ℝ) / 1) * b = b) :=
  by intro a b _; norm_num
theorem p191 : ¬ ((4 : ℝ) + ((-4 : ℝ) / 1) = 0 ∧ (7 : ℝ) * ((-7 : ℝ) / 1) = 1) :=
  by norm_num
theorem p192 : ¬ ((5 : ℝ) + ((1 : ℝ) / 5) = 0 ∧ (4 : ℝ) * ((1 : ℝ) / 4) = 1) :=
  by norm_num
theorem p193 : ¬ ((5 : ℝ) + ((-5 : ℝ) / 1) + 5 * ((-5 : ℝ) / 1) = 0) :=
  by norm_num
theorem p194 : IstGruppe ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) (fun x y => (![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → Fin 3) x y) :=
  gruppe_ja (by decide +kernel)
theorem p195 : ¬ ((∀ x, (fun x y => (![![0, 1, 2, 3], ![1, 3, 0, 2], ![2, 0, 3, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) 2 x = x ∧ (fun x y => (![![0, 1, 2, 3], ![1, 3, 0, 2], ![2, 0, 3, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) x 2 = x)) :=
  by decide +kernel
theorem p196 : ¬ ((∀ x, (fun x y => (![![1, 2, 3, 0], ![2, 3, 0, 1], ![3, 0, 1, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) 0 x = x ∧ (fun x y => (![![1, 2, 3, 0], ![2, 3, 0, 1], ![3, 0, 1, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) x 0 = x)) :=
  by decide +kernel
theorem p197 : (fun x y => (![![3, 2, 0, 1], ![2, 3, 1, 0], ![0, 1, 2, 3], ![1, 0, 3, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 0 1 = 2 ∧ (fun x y => (![![3, 2, 0, 1], ![2, 3, 1, 0], ![0, 1, 2, 3], ![1, 0, 3, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 1 0 = 2 :=
  by decide +kernel
theorem p198 : 3 ∈ ({3, 7} : Finset ℕ) :=
  by decide +kernel
theorem p199 : 1 ∈ ({1, 3, 4, 6} : Finset ℕ) :=
  by decide +kernel
theorem p200 : 1 ∈ ({1, 3, 4, 5} : Finset ℕ) :=
  by decide +kernel
theorem p201 : (gr 6 [(1, 3), (2, 3), (3, 4), (3, 5), (3, 6)] (by decide)).grad 5 = 1 :=
  by decide +kernel
theorem p202 : (.inl ({(2, 3), (3, 1), (4, 3), (5, 1), (5, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(2, 3), (3, 1), (4, 3), (5, 1), (5, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p203 : ¬ ((.inr ({{1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 5}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p204 : (.inr ({{1, 3}, {1, 4}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 3}, {1, 4}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p205 : ¬ ((.inl ({(2, 4), (2, 5), (3, 4), (3, 5), (4, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(2, 5), (3, 4), (3, 5), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p206 : ¬ ((.inr ({{1, 2}, {2, 4}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {2, 3}, {2, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p207 : ¬ ((.inr ({{1, 2}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 2), (2, 3), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p208 : ¬ ((gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)).E = ({{1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p209 : ¬ ((gr 5 [(1, 2), (1, 4), (2, 5), (3, 4), (3, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 4}, {2, 3}, {2, 5}, {3, 4}, {3, 5}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p210 : ¬ ((gr 5 [(1, 2), (1, 3), (2, 4), (3, 5)] (by decide)).E = ({{1, 2}, {2, 4}, {3, 5}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p211 : (gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 5}, {2, 3}, {2, 4}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p212 : (gr 4 [(1, 2), (1, 3), (1, 4), (2, 3)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 4}, {2, 3}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p213 : ¬ (({2, 4} : Finset ℕ) ∈ (gr 5 [(1, 2), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)] (by decide)).E) :=
  by decide +kernel
theorem p214 : ({4, 5} : Finset ℕ) ∈ (gr 6 [(1, 6), (2, 4), (2, 5), (3, 4), (4, 5), (4, 6)] (by decide)).E :=
  by decide +kernel
theorem p215 : (K 7).E.card = 21 :=
  (K_kanten 7 (by decide)).trans (by decide +kernel)
theorem p216 : (gr 9 [(1, 2), (1, 9), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)] (by decide)).E.card = 9 :=
  by decide +kernel
theorem p217 : (gr 4 [(1, 3), (2, 3), (2, 4)] (by decide)).V.val.map (gr 4 [(1, 3), (2, 3), (2, 4)] (by decide)).grad = (([2, 2, 1, 1] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p218 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([4, 2, 1, 1, 1, 1] : List ℕ) : Multiset ℕ) → G.E.card = 5 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([4, 2, 1, 1, 1, 1] : List ℕ).sum = 10 := by decide
  omega
theorem p219 : ZnSternFin 6 = ({1, 5} : Finset ℕ) :=
  by decide +kernel
theorem p220 : ¬ (ZnSternFin 9 = ({2, 4, 5, 6, 7, 8} : Finset ℕ)) :=
  by decide +kernel
theorem p221 : 12 ∈ ZnSternFin 13 ∧ ∀ y ∈ ZnSternFin 13, (mulMod 13 12 y = 1) ↔ y = 12 :=
  by decide +kernel
theorem p222 : ¬ ((gr 4 [(1, 2), (2, 3), (2, 4), (3, 4)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 4 [(1, 2), (2, 3), (2, 4), (3, 4)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 4 [(1, 2), (2, 3), (2, 4), (3, 4)] (by decide)) := ⟨[2, 4, 3, 2, 1], 2, 1, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p223 : ¬ ((¬ (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)))) :=
  by
  have t : ¬ (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)).Eulersch := eulertour_nein _ 2 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)) := ⟨[4, 3, 1, 4, 2], 4, 2, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p224 : (¬ (gr 6 [(1, 4), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 6 [(1, 4), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide))) :=
  by
  have t : ¬ (gr 6 [(1, 4), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : ¬ HatOffenenEulerweg (gr 6 [(1, 4), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)) := offen_nein_drei _ 1 2 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  tauto
theorem p225 : ¬ ((gr 4 [(1, 3), (1, 4), (2, 3), (3, 4)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 4 [(1, 3), (1, 4), (2, 3), (3, 4)] (by decide)).Eulersch := eulertour_nein _ 2 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 4 [(1, 3), (1, 4), (2, 3), (3, 4)] (by decide)) := ⟨[3, 4, 1, 3, 2], 3, 2, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p226 : (HatOffenenEulerweg (gr 6 [(1, 2), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] (by decide)) ∧ ¬ (gr 6 [(1, 2), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 6 [(1, 2), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 6 [(1, 2), (2, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] (by decide)) := ⟨[4, 6, 5, 2, 6, 3, 4, 2, 1], 4, 1, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p227 : (¬ (gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)] (by decide))) :=
  by
  have t : ¬ (gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)] (by decide)).Eulersch := eulertour_nein _ 2 (by decide +kernel)
  have o : ¬ HatOffenenEulerweg (gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)] (by decide)) := offen_nein_drei _ 2 4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  tauto
theorem p228 : (gr 4 [(1, 3), (1, 4), (2, 3)] (by decide)).Bipartit :=
  bipartit_ja (fun v => decide (v ∈ ({3, 4} : Finset ℕ))) (by decide +kernel)
theorem p229 : ∀ G : Graph ℕ, G.Baum → G.V.card = 7 → G.E.card = 6 :=
  fun G h hn => by have := baum_kanten G h; omega
theorem p230 : ¬ (gr 7 [(1, 3), (1, 6), (1, 7), (2, 4), (2, 6), (3, 4), (3, 6), (4, 6), (4, 7), (5, 7)] (by decide)).Baum :=
  baum_nein_anzahl _ (by decide +kernel)
theorem p231 : ∀ A B C : Finset ℕ, (A).card = 12 → (B).card = 12 → (C).card = 12 → (A ∩ B).card = 5 → (A ∩ C).card = 5 → (B ∩ C).card = 5 → (A ∩ B ∩ C).card = 2 → (A ∪ B ∪ C).card = 23 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p232 : ∀ A B C : Finset ℕ, (A).card = 7 → (B).card = 12 → (C).card = 7 → (A ∩ B).card = 4 → (A ∩ C).card = 4 → (B ∩ C).card = 4 → (A ∩ B ∩ C).card = 2 → (A ∪ B ∪ C).card = 16 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p233 : ∀ A B C : Finset ℕ, (A).card = 8 → (B).card = 8 → (C).card = 8 → (A ∩ B).card = 4 → (A ∩ C).card = 4 → (B ∩ C).card = 4 → (A ∩ B ∩ C).card = 3 → (A ∪ B ∪ C).card = 15 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p234 : ∀ A B C : Finset ℕ, (A).card = 14 → (B).card = 11 → (C).card = 13 → (A ∩ B ∩ C).card = 3 → (A ∪ B ∪ C).card = 23 → (A ∩ B).card = (A ∩ C).card → (A ∩ B).card = (B ∩ C).card → (A ∩ B).card = 6 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p235 : ∃ A B C : Finset ℕ, (A).card = 7 ∧ (B).card = 4 ∧ (C).card = 11 ∧ (A ∩ B).card = 2 ∧ (A ∩ C).card = 4 ∧ (B ∩ C).card = 2 ∧ (A ∩ B ∩ C).card = 1 ∧ (A ∪ B ∪ C).card = 15 :=
  ⟨({0, 1, 9, 10, 11, 12, 14} : Finset ℕ), ({2, 9, 13, 14} : Finset ℕ), ({3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14} : Finset ℕ), by decide +kernel⟩
theorem p236 : ∃ A B C : Finset ℕ, (A).card = 4 ∧ (B).card = 9 ∧ (C).card = 6 ∧ (A ∩ B).card = 2 ∧ (A ∩ C).card = 2 ∧ (B ∩ C).card = 2 ∧ (A ∩ B ∩ C).card = 1 ∧ (A ∪ B ∪ C).card = 14 :=
  ⟨({0, 10, 11, 13} : Finset ℕ), ({1, 2, 3, 4, 5, 6, 10, 12, 13} : Finset ℕ), ({7, 8, 9, 11, 12, 13} : Finset ℕ), by decide +kernel⟩
theorem p237 : ¬ (((-4) : ℝ) ∈ Set.Ico ((-3) : ℝ) ((1) : ℝ)) :=
  by norm_num [Set.mem_Ico]
theorem p238 : ¬ (∀ A B : Finset ℕ, (A \ B) ∩ (A) = ∅) :=
  fun h => by
  have h1 := h {1} {1}
  have h2 := h {1} ∅
  have h3 := h ∅ {1}
  revert h1 h2 h3
  decide
theorem p239 : Fintype.card (Fin 6 → Fin 2) = 64 :=
  by simp
theorem p240 : ({(1, 3), (2, 1), (2, 3), (4, 2)} : Finset (ℕ × ℕ)) ⊆ ({(1, 3), (2, 1), (2, 3), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(1, 3), (2, 1), (2, 3), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(1, 3), (2, 1), (2, 3), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(1, 3), (2, 1), (2, 3), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(1, 3), (2, 1), (2, 3), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)).powerset, ({(1, 3), (2, 1), (2, 3), (4, 2)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(1, 3), (2, 1), (2, 3), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p241 : (4, 4) ∈ ({(3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p242 : ({(3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ)).card = 8 :=
  by decide +kernel
theorem p243 : ¬ (∀ t : ℝ, (fun x : ℝ => 6 * x - (2)) (6 * t + (2)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p244 : ∀ x : ℝ, 5 * x + (-5) = -10 ↔ x = -1 :=
  by intro x; constructor <;> intro h <;> linarith
theorem p245 : ¬ (∀ t : ℝ, (fun x : ℝ => x / 4 - (2)) (4 * t + (2)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p246 : ∀ f : Fin 16 → Fin 5, ∃ c, 4 ≤ (Finset.univ.filter (fun x => f x = c)).card :=
  fun f => by
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := 3) f (by simp)
  exact ⟨c, hc⟩
theorem p247 : ∃ f : Fin 4 → Fin 2, ∀ c, (Finset.univ.filter (fun x => f x = c)).card < 3 :=
  ⟨fun i => ⟨i.1 % 2, Nat.mod_lt _ (by decide +kernel)⟩, by decide +kernel⟩
theorem p248 : ¬ ((fun n : ℕ => n ^ 2 ≥ n + 12) 3) :=
  by decide +kernel
theorem p249 : ¬ ((fun n : ℕ => 2 ^ n > 4 * n) 4) :=
  by decide +kernel
theorem p250 : (([[0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]] : List (List ℕ)).getD 1 []).getD 2 0 = 1 :=
  by decide +kernel
theorem p251 : (((Finset.Icc 1 6) ×ˢ (Finset.Icc 1 6)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 2), (1, 4), (1, 5), (2, 5), (2, 6), (3, 4), (4, 6)} : Finset (ℕ × ℕ)))).card = 8 :=
  by decide +kernel
theorem p252 : (((Finset.Icc 1 6) ×ˢ (Finset.Icc 1 6)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)} : Finset (ℕ × ℕ)))).card = 8 :=
  by decide +kernel
theorem p253 : ¬ (∃ f : Fin 6 → Fin 2, ∀ e ∈ ([(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (2, 3)] : List (Fin 6 × Fin 6)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p254 : ¬ (∃ f : Fin 4 → Fin 1, ∀ e ∈ ([(0, 2), (1, 2), (2, 3)] : List (Fin 4 × Fin 4)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p255 : ¬ (∃ f : Fin 4 → Fin 4, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 3), (1, 3), (2, 3), (3, 0), (3, 1), (3, 2)] : List (Fin 4 × Fin 4))) = decide ((f u, f v) ∈ ([(0, 3), (1, 2), (1, 3), (2, 1), (3, 0), (3, 1)] : List (Fin 4 × Fin 4)))) :=
  by decide +kernel
theorem p256 : ∃ f : Fin 4 → Fin 4, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 3), (1, 3), (2, 3), (3, 0), (3, 1), (3, 2)] : List (Fin 4 × Fin 4))) = decide ((f u, f v) ∈ ([(0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0)] : List (Fin 4 × Fin 4))) :=
  ⟨![1, 2, 3, 0], by decide +kernel⟩
theorem p257 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.und (.var 0) (.var 1)) (.neg (.var 1))) : Formel (Fin 2))) = [false, false, false, false] :=
  by decide +kernel
theorem p258 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.neg (.var 0)) : Formel (Fin 2))) = [true, true, false, false] :=
  by decide +kernel
theorem p259 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) = [false, true, true, true] :=
  by decide +kernel
theorem p260 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.impl (.var 0) (.var 0)) : Formel (Fin 2))) = [true, true, true, true] :=
  by decide +kernel
theorem p261 : ∀ c : Fin 3, ((c ≠ 0 → c ≠ 2) ∧ (c ≠ 1 → c ≠ 0)) ↔ c = 1 :=
  by decide +kernel
theorem p262 : ∀ c : Fin 3, ((c ≠ 0 → c = 1) ∧ (c ≠ 2 → c = 1)) ↔ c = 1 :=
  by decide +kernel
theorem p263 : ∀ c : Fin 3, ((c ≠ 1 → c = 0) ∧ (c ≠ 2 → c ≠ 0)) ↔ c = 1 :=
  by decide +kernel
theorem p264 : ∀ c : Fin 3, ((c ≠ 0 → c ≠ 1) ∧ (c ≠ 1 → c = 0)) ↔ c = 0 :=
  by decide +kernel
theorem p265 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c ≠ 1) ∧ (c ≠ 0 → c = 1)) ↔ c = 1) :=
  by decide +kernel
theorem p266 : ∀ c : Fin 3, ((c ≠ 1 → c ≠ 0) ∧ (c ≠ 0 → c ≠ 1)) ↔ c = 2 :=
  by decide +kernel
theorem p267 : ∀ B : Fin 3 → Bool, wert B ((.oder (.und (.var 0) (.neg (.var 1))) (.neg (.var 2))) : Formel (Fin 3)) = wert B ((.oder (.und (.var 0) (.neg (.var 1))) (.neg (.var 2))) : Formel (Fin 3)) :=
  by decide +kernel
theorem p268 : wert ![true, false] ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p269 : ((Finset.Icc 1 30).filter (fun x => (4 ∣ x))).card = 7 :=
  by decide +kernel
theorem p270 : ((Finset.Icc 1 36).filter (fun x => (3 ∣ x))).card = 12 :=
  by decide +kernel
theorem p271 : ((Finset.Icc 1 36).filter (fun x => ((4 ∣ x) ∧ (2 ∣ x)))).card = 9 :=
  by decide +kernel
theorem p272 : ((Finset.Icc 1 20).filter (fun x => 2 ∣ x ∨ 3 ∣ x)).card = 13 :=
  by decide +kernel
theorem p273 : ((Finset.Icc 1 12).filter (fun x => 5 ∣ x ∨ 3 ∣ x)).card = 6 :=
  by decide +kernel
theorem p274 : ((Finset.Icc 1 10).image (fun x => (Finset.Icc 1 10).filter (fun y => y % 4 = x % 4))).card = 4 :=
  by decide +kernel
theorem p275 : ((Finset.Icc 1 7).image (fun x => (Finset.Icc 1 7).filter (fun y => y % 2 = x % 2))).card = 2 :=
  by decide +kernel
theorem p276 : ¬ (Function.Injective (fun x : ℤ => x.natAbs)) :=
  fun h => absurd (h (show (1 : ℤ).natAbs = (-1 : ℤ).natAbs from rfl)) (by decide)
theorem p277 : ¬ (abzaehlbar ℝ) :=
  ueberabzaehlbare_mengen.1
theorem p278 : ¬ (∀ a b c d e f : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ e → 1 ≤ f → (a = d) → (c = f) → (a = f)) :=
  fun h => absurd (h 1 1 2 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
theorem p279 : ¬ (klasse (kongruent 5) 5 = {y | ∃ i : ℤ, y = 4 + 5 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p280 : ¬ (klasse (kongruent 6) 9 = {y | ∃ i : ℤ, y = 4 + 6 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p281 : ¬ ({x : ℕ | 1 ≤ x ∧ x < 9} = {x : ℕ | 1 ≤ x ∧ 9 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 9, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p282 : ¬ ({x : ℕ | 1 ≤ x ∧ 1 ≤ x ^ 2} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 2
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 14, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p283 : ¬ ({x : ℕ | 1 ≤ x ∧ x % 2 = 0} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 8, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p284 : 2 ∈ ({2, 3, 4} : Finset ℕ) :=
  by decide +kernel
theorem p285 : 2 ^ 14 > 14 ^ 2 :=
  by decide
theorem p286 : 2 ^ 28 > 28 ^ 2 :=
  by decide
theorem p287 : 2 ^ 42 > 42 ^ 2 :=
  by decide
theorem p288 : 2 ^ 56 > 56 ^ 2 :=
  by decide
theorem p289 : 2 ^ 70 > 70 ^ 2 :=
  by decide
theorem p290 : 2 ^ 84 > 84 ^ 2 :=
  by decide
theorem p291 : 2 ^ 98 > 98 ^ 2 :=
  by decide
theorem p292 : ¬ ∀ n : ℤ, 1 ≤ n → (5 : ℤ) ∣ n ^ 3 - n :=
  fun h => absurd (h 2 (by decide)) (by decide)
theorem p293 : ¬ ∀ n : ℤ, 1 ≤ n → (9 : ℤ) ∣ n * (n + 1) * (n + 2) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p294 : Sicher 5 3 11 :=
  sicher_genug (by decide) (by decide)
theorem p295 : rekursion 2 2 (-1) 2 = 5 :=
  by decide +kernel
theorem p296 : rekursion 3 1 (2) 2 = 7 :=
  by decide +kernel
theorem p297 : rekursion 2 1 (-1) 3 = -1 :=
  by decide +kernel
theorem p298 : rekursion 2 1 (2) 3 = 8 :=
  by decide +kernel
theorem p299 : rekursion 1 2 (-1) 2 = 1 :=
  by decide +kernel
theorem p300 : ∀ x ∈ Finset.Ico (0 : ℤ) 4, ∀ y ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => max a b) x y = (fun a b : ℤ => max a b) y x :=
  by decide +kernel
theorem p301 : ∀ x ∈ Finset.Ico (0 : ℤ) 6, ∀ y ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => max a b) x y = (fun a b : ℤ => max a b) y x :=
  by decide +kernel
theorem p302 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 6, ∀ y ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (2 * a + b) % 6) x y = (fun a b : ℤ => (2 * a + b) % 6) y x) :=
  by decide +kernel
theorem p303 : 1 ∈ Finset.Ico (0 : ℤ) 6 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 6, (∀ x ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (a * b) % 6) x y = x ∧ (fun a b : ℤ => (a * b) % 6) y x = x) ↔ y = 1 :=
  by decide +kernel
theorem p304 : 3 ∈ Finset.Ico (0 : ℤ) 8 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 8, (∀ x ∈ Finset.Ico (0 : ℤ) 8, (fun a b : ℤ => (a + b + 5) % 8) x y = x ∧ (fun a b : ℤ => (a + b + 5) % 8) y x = x) ↔ y = 3 :=
  by decide +kernel
theorem p305 : IstGruppe (Zn 4) (addMod 4) :=
  (zn_add_gruppe 4 (by decide)).toIstGruppe
theorem p306 : ¬ (IstGruppe (Zn 7) (mulMod 7)) :=
  zn_mal_nicht (by decide)
theorem p307 : ¬ (IstKoerper (Zn 6) (addMod 6) (mulMod 6) 0) :=
  fun h => absurd ((zp_koerper_iff 6 (by decide)).1 h) (by norm_num)
theorem p308 : 2 ^ 2 % 11 = 4 :=
  by decide +kernel
theorem p309 : HatNeutrales (Set.univ : Set ℕ) (· * ·) :=
  ⟨1, trivial, fun x _ => ⟨one_mul x, mul_one x⟩⟩
theorem p310 : (gr 9 [(1, 2), (1, 9), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)] (by decide)).Eulersch :=
  ⟨[1, 9, 8, 7, 6, 5, 4, 3, 2, 1], 1, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem p311 : 6 ∈ ZnSternFin 11 ∧ ∀ y ∈ ZnSternFin 11, (mulMod 11 2 y = 1) ↔ y = 6 :=
  by decide +kernel
theorem p312 : 8 ∈ ZnSternFin 13 ∧ ∀ y ∈ ZnSternFin 13, (mulMod 13 5 y = 1) ↔ y = 8 :=
  by decide +kernel
theorem p313 : ∀ n ≥ 1, 2 ^ n > n :=
  fun n _ => Nat.lt_two_pow_self
theorem p314 : ¬ (Aequivalent ((.impl (.var 1) (.var 0)) : Formel (Fin 2)) ((.impl (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p315 : Aequivalent ((.impl (.und (.neg (.var 0)) (.neg (.var 2))) (.var 1)) : Formel (Fin 3)) ((.impl (.und (.neg (.var 0)) (.neg (.var 2))) (.var 1)) : Formel (Fin 3)) :=
  by decide +kernel
theorem p316 : Aequivalent ((.aequiv (.neg (.var 1)) (.var 0)) : Formel (Fin 2)) ((.aequiv (.neg (.var 1)) (.var 0)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p317 : ¬ (Aequivalent ((.impl (.und (.neg (.var 0)) (.neg (.var 1))) (.var 2)) : Formel (Fin 3)) ((.und (.und (.neg (.var 0)) (.neg (.var 1))) (.var 2)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p318 : ¬ (Aequivalent ((.impl (.var 1) (.var 0)) : Formel (Fin 2)) ((.oder (.var 1) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p319 : ¬ (Aequivalent ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) ((.und (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p320 : ¬ (Aequivalent ((.aequiv (.neg (.var 1)) (.var 0)) : Formel (Fin 2)) ((.impl (.var 1) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p321 : ¬ (Aequivalent ((.impl (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.aequiv (.var 1) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p322 : Aequivalent ((.impl (.und (.neg (.var 1)) (.neg (.var 0))) (.var 2)) : Formel (Fin 3)) ((.impl (.und (.neg (.var 1)) (.neg (.var 0))) (.var 2)) : Formel (Fin 3)) :=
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
