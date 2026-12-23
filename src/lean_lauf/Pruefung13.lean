import PruefVorspann
set_option maxRecDepth 100000
set_option linter.all false
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel DiskreteStrukturen.Relationen DiskreteStrukturen.Beweise
open DiskreteStrukturen.Algebra DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph Pruef
theorem p0 : wert ![true, false] ((.und (.und (.neg (.var 0)) (.var 1)) (.impl (.var 0) (.var 1))) : Formel (Fin 2)) = false :=
  by decide +kernel
theorem p1 : (![false, false, true] : Fin 3 → Bool) ∈ ({![false, false, true], ![false, true, true], ![true, false, true], ![true, true, false], ![true, true, true]} : Finset (Fin 3 → Bool)) :=
  by decide +kernel
theorem p2 : (![false, true] : Fin 2 → Bool) ∈ ({![false, true], ![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p3 : wert ![false, true] ((.und (.var 0) (.var 1)) : Formel (Fin 2)) = false :=
  by decide +kernel
theorem p4 : (∀ x ∈ ({2, 3, 4} : Finset ℕ), (x ≠ 7)) :=
  by decide +kernel
theorem p5 : ¬ ((∀ x ∈ ({3, 4, 7, 8} : Finset ℕ), (x < 4))) :=
  by decide +kernel
theorem p6 : modelle ((.und (.aequiv (.var 2) (.var 1)) (.aequiv (.var 1) (.var 0))) : Formel (Fin 3)) = 2 :=
  by decide +kernel
theorem p7 : modelle ((.und (.neg (.neg (.var 0))) (.aequiv (.neg (.var 1)) (.var 2))) : Formel (Fin 3)) = 2 :=
  by decide +kernel
theorem p8 : ¬ (Aequivalent ((.neg (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.oder (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p9 : ¬ (Aequivalent ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.oder (.und (.var 1) (.neg (.var 1))) (.oder (.var 0) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p10 : ¬ (Aequivalent ((.neg (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.var 1) : Formel (Fin 2))) :=
  by decide +kernel
theorem p11 : ¬ (Aequivalent ((.impl (.oder (.var 0) (.var 1)) (.var 2)) : Formel (Fin 3)) ((.oder (.impl (.var 0) (.var 2)) (.impl (.var 1) (.var 2))) : Formel (Fin 3))) :=
  by decide +kernel
theorem p12 : Vollstaendig ∅ {jNicht} {jImpl} :=
  voll_nicht_impl
theorem p13 : ¬ (Aequivalent ((.und (.var 0) (.var 1)) : Formel (Fin 2)) ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p14 : ¬ (Erfuellbar ((.impl (.und (.var 0) (.und (.var 0) (.var 1))) (.var 0)) : Formel (Fin 2)) ∧ ¬ Tautologie ((.impl (.und (.var 0) (.und (.var 0) (.var 1))) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p15 : ¬ (Tautologie ((.und (.neg (.var 0)) (.und (.oder (.var 1) (.var 1)) (.impl (.var 0) (.neg (.var 1))))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p16 : ¬ (¬ Erfuellbar ((.oder (.var 1) (.impl (.var 1) (.und (.var 0) (.var 0)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p17 : ¬ (Erfuellbar ((.oder (.und (.var 1) (.aequiv (.neg (.var 1)) (.var 0))) (.aequiv (.neg (.var 1)) (.neg (.var 1)))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.oder (.und (.var 1) (.aequiv (.neg (.var 1)) (.var 0))) (.aequiv (.neg (.var 1)) (.neg (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p18 : ¬ (Tautologie ((.neg (.oder (.oder (.var 1) (.var 0)) (.neg (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p19 : ¬ ((∃ x ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), ((x * x) = 3))) :=
  by decide +kernel
theorem p20 : ∀ (α : Type) (P Q : α → Prop), ((∀ x, P x ∧ Q x) ↔ ((∀ x, P x) ∧ (∀ x, Q x))) :=
  fun α P Q => by first | exact forall_and | exact forall_and.symm | exact exists_or | exact exists_or.symm
theorem p21 : ¬ ∀ P Q : Fin 2 → Bool, ((∃ x, (P x = true) ∨ (Q x = true)) ↔ ((∀ x, (P x = true)) ∧ (∀ x, (Q x = true)))) :=
  by decide +kernel
theorem p22 : ¬ ∀ P : Fin 2 → Fin 2 → Bool, ((¬ (∃ x, ∃ y, (P x y = true))) ↔ (∀ x, ∃ y, ¬ (P x y = true))) :=
  by decide +kernel
theorem p23 : ((Finset.Icc 1 36).filter (fun x => ((2 ∣ x) ∧ (2 ∣ x)))).card = 18 :=
  by decide +kernel
theorem p24 : ¬ ((.inr ({2, 3, 4, 5, 7} : Finset ℕ) : ℕ ⊕ Finset ℕ) ∈ ({.inl 2, .inl 3, .inl 4, .inl 5, .inl 7} : Finset (ℕ ⊕ Finset ℕ))) :=
  by decide +kernel
theorem p25 : ({.inl 1, .inl 1, .inl 2, .inl 2, .inl 3} : Finset (ℕ ⊕ Finset (ℕ ⊕ Finset ℕ))).card = 3 :=
  by first | decide +kernel | simp [Finset.pair_comm]
theorem p26 : ¬ (({4, 5} : Finset ℕ) ∩ ({5, 9} : Finset ℕ) = ({4, 5, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p27 : ¬ (({1, 2, 5, 6, 7} : Finset ℕ) ∩ ({2, 7} : Finset ℕ) = ({1, 5, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p28 : ¬ (({1, 2, 5, 7, 8} : Finset ℕ) ∪ ({1, 4, 6, 8, 9} : Finset ℕ) = ({2, 5, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p29 : ({1, 3, 5, 8} : Finset ℕ) ∩ ({4, 5, 7} : Finset ℕ) = ({5} : Finset ℕ) :=
  by decide +kernel
theorem p30 : ¬ (({4, 7, 8} : Finset ℕ) \ ({1, 2, 4, 5, 9} : Finset ℕ) = ({1, 2, 5, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p31 : ¬ (({1, 3, 6} : Finset ℕ) ∪ ({1, 2, 5, 8} : Finset ℕ) = ({3, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p32 : 2 ∈ ({2, 8} : Finset ℕ) :=
  by decide +kernel
theorem p33 : ({4, 6, 7, 8} : Finset ℕ) \ ({1, 2, 5, 6, 7} : Finset ℕ) = ({4, 8} : Finset ℕ) :=
  by decide +kernel
theorem p34 : ({1, 2, 3, 4, 6, 8} : Finset ℕ) \ ({1, 2, 4, 7, 9} : Finset ℕ) = ({3, 6, 8} : Finset ℕ) :=
  by decide +kernel
theorem p35 : ((({3, 6, 7, 8, 9} : Finset ℕ) ∪ ({1, 4, 9} : Finset ℕ)) ∩ ({2, 5, 6, 7, 8, 9} : Finset ℕ)).card = 4 :=
  by decide +kernel
theorem p36 : ∀ {α : Type} (A B C U : Set α), (A \ B) ∪ (A ∩ B) = A :=
  by
  intro α A B C U
  first
  | exact fun h => Set.inter_eq_left.mpr h
  | (ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff]; tauto)
theorem p37 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (A = B ↔ (∀ y, y ∈ A → y ∈ B)) :=
  by decide +kernel
theorem p38 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (A ⊆ B ↔ (x ∈ A ∧ x ∉ B)) :=
  by decide +kernel
theorem p39 : (({3, 5, 7} : Finset ℕ) ×ˢ ({1, 4} : Finset ℕ)).card = 6 :=
  by decide +kernel
theorem p40 : ¬ ((1, 201) ∈ ({1, 3} : Finset ℕ) ×ˢ ({197, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p41 : ¬ ((3, 199) ∈ ({2, 4} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p42 : (3, 197) ∈ ({3, 4} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ) :=
  by decide +kernel
theorem p43 : ¬ ((4, 198) ∈ ({1, 2} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p44 : ¬ ((199, 4) ∈ ({4, 5} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p45 : ¬ ((6, 197) ∈ ({1, 4} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ)) :=
  by decide +kernel
theorem p46 : ∃ A B : Finset ℕ, A.card = 1 ∧ B.card = 4 ∧ (A ∩ B).card = 0 :=
  ⟨Finset.range 1, Finset.Ico 1 5, by decide +kernel⟩
theorem p47 : ∀ A B : Finset ℕ, A.card = 3 → B.card = 2 → (A ∩ B).card = 1 → (A ∪ B).powerset.card = 16 :=
  by intro A B ha hb hc; have h := sieb A B ha hb hc; rw [Finset.card_powerset, h]; norm_num
theorem p48 : ((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 1)) \ ((Finset.range 8).filter (fun m => m.testBit 0)))) = ({0, 1, 3, 4, 5, 7} : Finset ℕ) :=
  by decide +kernel
theorem p49 : ¬ ((((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 0))) ∪ ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({4} : Finset ℕ)) :=
  by decide +kernel
theorem p50 : ¬ (((Finset.range 4) \ ((Finset.range 4).filter (fun m => m.testBit 0))) = ({1, 2, 3} : Finset ℕ)) :=
  by decide +kernel
theorem p51 : ¬ ((((Finset.range 8).filter (fun m => m.testBit 1)) ∪ ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 2)))) = ({2, 3, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p52 : ¬ (((Finset.range 4) \ ((Finset.range 4).filter (fun m => m.testBit 1))) = ({0} : Finset ℕ)) :=
  by decide +kernel
theorem p53 : ((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 0)) ∩ ((Finset.range 8).filter (fun m => m.testBit 2)))) = ({0, 1, 2, 3, 4, 6} : Finset ℕ) :=
  by decide +kernel
theorem p54 : ({1, 2} : Finset ℕ).powerset.card = 4 :=
  (Finset.card_powerset _).trans (by decide +kernel)
theorem p55 : (Finset.powersetCard 4 (Finset.range 7)).card = 35 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p56 : ∀ A B : Finset ℕ, A.card = 4 → B.card = 8 → (A ∩ B).card = 3 → (A ∪ B).card = 9 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p57 : ∀ A B : Finset ℕ, A.card = 10 → B.card = 10 → (A ∩ B).card = 2 → (A ∪ B).card = 18 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p58 : ∀ A B : Finset ℕ, A.card = 10 → B.card = 6 → (A ∩ B).card = 2 → (A ∪ B).card = 14 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p59 : ¬ (∀ s ∈ ([0] : List ℤ), (-1 : ℤ) ^ (({1, 3} : Finset (Fin 5)).card + 1) = s) :=
  by decide +kernel
theorem p60 : ∃ A B : Finset ℕ, A.card = 7 ∧ B.card = 7 ∧ (A ∩ B).card = 3 :=
  ⟨Finset.range 7, Finset.Ico 4 11, by decide +kernel⟩
theorem p61 : ∃ A B : Finset ℕ, A.card = 9 ∧ B.card = 9 ∧ (A ∩ B).card = 1 :=
  ⟨Finset.range 9, Finset.Ico 8 17, by decide +kernel⟩
theorem p62 : ∃ A B : Finset ℕ, A.card = 8 ∧ B.card = 5 ∧ (A ∩ B).card = 1 :=
  ⟨Finset.range 8, Finset.Ico 7 12, by decide +kernel⟩
theorem p63 : ((Finset.Icc 1 20).filter (fun x => 5 ∣ x ∨ 2 ∣ x)).card = 12 :=
  by decide +kernel
theorem p64 : ¬ (symmetrisch (({(0, 0), (0, 1), (1, 0), (1, 2), (2, 0), (2, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3))) :=
  fun h => absurd ((symmetrisch_coe _).1 h) (by decide +kernel)
theorem p65 : ((Finset.Icc 1 15).image (fun x => (Finset.Icc 1 15).filter (fun y => y % 5 = x % 5))).card = 5 :=
  by decide +kernel
theorem p66 : ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter (fun p => (p.1 < p.2))).card = 15 :=
  by decide +kernel
theorem p67 : ¬ (surjektiv (![0, 1, 0] : Fin 3 → Fin 3)) :=
  by decide +kernel
theorem p68 : surjektiv (![1, 1, 2, 0] : Fin 4 → Fin 3) :=
  by decide +kernel
theorem p69 : ¬ (Function.Surjective (fun x : ℕ+ => x ^ 2)) :=
  fun h => by
  obtain ⟨x, hx⟩ := h 2
  have h1 := congrArg PNat.val hx
  simp only [PNat.pow_coe, PNat.val_ofNat] at h1
  have h2 : (x : ℕ) ≤ 1 := by nlinarith
  generalize (x : ℕ) = n at h1 h2
  interval_cases n <;> omega
theorem p70 : ¬ (komp (({(1000, 2), (1001, 3), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (1, 1006), (2, 1003), (2, 1005), (3, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1004), (1000, 1006), (1001, 1003), (1001, 1005), (1002, 1003), (1002, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p71 : ¬ (komp (({(1000, 1), (1000, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (1, 1006), (4, 1003), (4, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p72 : komp (({(1000, 3), (1002, 2), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (0, 1005), (0, 1006), (3, 1005), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1005), (1002, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p73 : ¬ (komp (({(1000, 2), (1001, 2), (1002, 1), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1006), (2, 1003), (5, 1003), (5, 1004), (5, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1002, 1003), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p74 : ¬ (komp (({(1000, 1), (1000, 2), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (0, 1006), (1, 1003), (2, 1006), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1006), (1001, 1006), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p75 : komp (({(1000, 2), (1001, 1), (1001, 4), (1002, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (1, 1006), (3, 1004), (5, 1003), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1001, 1003), (1001, 1006), (1002, 1003), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p76 : ¬ ((1000, 1006) ∈ komp (({(1000, 3), (1000, 4), (1002, 1), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (0, 1006), (1, 1004), (4, 1003), (4, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p77 : (komp (({(1000, 2), (1000, 4), (1001, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1003), (2, 1005), (4, 1004), (4, 1005), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 3 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p78 : (komp (({(1001, 2), (1001, 3), (1002, 1), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1004), (2, 1003), (2, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 3 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p79 : ((4 : ℤ) * (3 : ℤ) = (3 : ℤ) * (4 : ℤ)) :=
  by decide +kernel
theorem p80 : ¬ (((5 : ℤ) * (4 : ℤ) = (3 : ℤ) * (4 : ℤ))) :=
  by decide +kernel
theorem p81 : ¬ (((4 : ℤ) * (5 : ℤ) = (3 : ℤ) * (6 : ℤ))) :=
  by decide +kernel
theorem p82 : ¬ (((6 : ℤ) - (2 : ℤ) = (3 : ℤ) - (1 : ℤ))) :=
  by decide +kernel
theorem p83 : ¬ ((({(3 : ℤ), (4 : ℤ)} : Finset ℤ) = {(4 : ℤ), (5 : ℤ)})) :=
  by decide +kernel
theorem p84 : (({(2 : ℤ), (5 : ℤ)} : Finset ℤ) = {(5 : ℤ), (2 : ℤ)}) :=
  by decide +kernel
theorem p85 : ¬ (umkehr (({(1, 2), (1, 3), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (2, 1), (3, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p86 : ¬ (umkehr (({(1, 3), (1, 4), (3, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (1, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p87 : ¬ (umkehr (({(2, 1), (3, 1), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 1), (3, 1), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p88 : ¬ (umkehr (({(1, 2), (2, 3), (3, 2), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 3), (2, 4), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p89 : umkehr (({(2, 4), (3, 1), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (2, 4), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p90 : ¬ (umkehr (({(1007, 1008), (1013, 1014), (1017, 1018)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1007, 1008), (1013, 1014), (1017, 1018)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p91 : ¬ ((3, 5) ∈ umkehr (({(1, 2), (3, 5), (4, 3), (5, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p92 : ¬ (komp (({(1, 2), (1, 3), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 2), (1, 3), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (1, 3), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p93 : komp (({(3, 3), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(3, 3), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(3, 1), (3, 3), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p94 : ¬ (komp (({(1, 4), (2, 3), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 4), (2, 3), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (2, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p95 : komp (({(1, 3), (2, 2), (2, 3), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 3), (2, 2), (2, 3), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (2, 2), (2, 3), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p96 : komp (({(1, 3), (2, 1), (2, 2), (2, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 3), (2, 1), (2, 2), (2, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 1), (2, 2), (2, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p97 : ¬ (komp (({(1, 2), (1, 3), (3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 2), (1, 3), (3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (1, 3), (3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p98 : (1001, 1) ∈ ({(1000, 1), (1001, 1), (1001, 2)} : Finset (ℕ × ℕ)) ∧ (1, 1006) ∈ ({(0, 1003), (1, 1004), (1, 1006), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p99 : ¬ ((1000, 3) ∈ ({(1000, 1), (1000, 4), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (3, 1006) ∈ ({(1, 1006), (2, 1003), (4, 1004), (5, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p100 : ¬ ((1002, 2) ∈ ({(1000, 3), (1002, 3), (1002, 4)} : Finset (ℕ × ℕ)) ∧ (2, 1003) ∈ ({(0, 1003), (0, 1004), (0, 1006), (3, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p101 : ¬ ((1002, 4) ∈ ({(1001, 2), (1001, 3), (1002, 2)} : Finset (ℕ × ℕ)) ∧ (4, 1006) ∈ ({(0, 1005), (2, 1006), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p102 : ¬ ((1001, 5) ∈ ({(1000, 2), (1001, 2), (1001, 4), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (5, 1004) ∈ ({(0, 1006), (1, 1003), (1, 1005), (2, 1006), (4, 1004)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p103 : ¬ ((-17 : ℤ) % 2 = -1) :=
  by decide +kernel
theorem p104 : (-4 : ℤ) % 8 = 4 :=
  by decide +kernel
theorem p105 : ¬ ((-16 : ℤ) % 3 = 1) :=
  by decide +kernel
theorem p106 : ¬ ((-16 : ℤ) % 5 = -1) :=
  by decide +kernel
theorem p107 : ¬ ((55 : ℤ) % 3 = 3) :=
  by decide +kernel
theorem p108 : (54 : ℤ) % 8 = 6 :=
  by decide +kernel
theorem p109 : klasse (kongruent 4) (8) = klasse (kongruent 4) (20) :=
  (klassen_gleich _ _ _).2 (by decide +kernel)
theorem p110 : ¬ (klasse (kongruent 4) 5 = {y | ∃ i : ℤ, y = 3 + 4 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p111 : ¬ (klasse (kongruent 6) 11 = {y | ∃ i : ℤ, y = 4 + 6 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p112 : ¬ (klasse (kongruent 6) 6 = {y | ∃ i : ℤ, y = 5 + 6 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p113 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(3, 5), (3, 6), (5, 6)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(3, 5), (3, 6), (5, 6)} : Finset (ℕ × ℕ)))))).card = 4) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(3, 5), (3, 6), (5, 6)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(3, 5), (3, 6), (5, 6)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(3, 5), (3, 6), (5, 6)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(3, 5), (3, 6), (5, 6)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(3, 5), (3, 6), (5, 6)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(3, 5), (3, 6), (5, 6)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p114 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ)))))).card = 3) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(2, 4), (2, 6), (3, 5), (4, 6)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p115 : ¬ (surjektiv (![0, 0, 3, 3] : Fin 4 → Fin 4)) :=
  by decide +kernel
theorem p116 : ¬ ({x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ y = 7 * x} = {x : ℕ | 1 ≤ x ∧ 7 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 7, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p117 : ¬ ({x : ℕ | 1 ≤ x ∧ x < 6} = {x : ℕ | 1 ≤ x ∧ 6 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 6, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p118 : ¬ ({x : ℕ | 1 ≤ x ∧ 1 ≤ x ^ 2} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 2
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 4, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p119 : ¬ (Aequivalent ((.oder (.var 0) (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.oder (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p120 : ¬ (Aequivalent ((.neg (.impl (.var 0) (.var 1))) : Formel (Fin 2)) ((.und (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p121 : (fun k : ℕ => k + 7) 6 = 13 :=
  by decide +kernel
theorem p122 : ¬ (Aequivalent (.neg (.impl (.var 0) (.var 1)) : Formel (Fin 2)) (.impl (.var 1) (.var 0))) :=
  by decide +kernel
theorem p123 : Nat.Prime (9 ^ 2 + 9 + 41) :=
  by norm_num
theorem p124 : Nat.Prime (23 ^ 2 + 23 + 41) :=
  by norm_num
theorem p125 : Nat.Prime (37 ^ 2 + 37 + 41) :=
  by norm_num
theorem p126 : Nat.Prime (51 ^ 2 + 51 + 41) :=
  by norm_num
theorem p127 : ¬ Nat.Prime (65 ^ 2 + 65 + 41) :=
  by intro h; have := h.eq_one_or_self_of_dvd 61 (by norm_num); norm_num at this
theorem p128 : Nat.Prime (79 ^ 2 + 79 + 41) :=
  by norm_num
theorem p129 : Nat.Prime (93 ^ 2 + 93 + 41) :=
  by norm_num
theorem p130 : ¬ (Nat.factorial 7 < 3 ^ 7) :=
  by decide
theorem p131 : ¬ (Nat.factorial 21 < 3 ^ 21) :=
  by decide
theorem p132 : ¬ (Nat.factorial 35 < 3 ^ 35) :=
  by decide
theorem p133 : ¬ (Nat.factorial 49 < 3 ^ 49) :=
  by decide
theorem p134 : ¬ (Nat.factorial 63 < 3 ^ 63) :=
  by decide
theorem p135 : ¬ (Nat.factorial 77 < 3 ^ 77) :=
  by decide
theorem p136 : ¬ (Nat.factorial 91 < 3 ^ 91) :=
  by decide
theorem p137 : (4 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p138 : (18 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p139 : (32 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p140 : (46 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p141 : (60 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p142 : (74 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p143 : (88 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p144 : Nat.Prime (2 ^ 1 + 1) :=
  by norm_num
theorem p145 : ¬ Nat.Prime (2 ^ 15 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p146 : ¬ Nat.Prime (2 ^ 29 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p147 : ¬ Nat.Prime (2 ^ 43 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p148 : ¬ Nat.Prime (2 ^ 57 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p149 : ¬ Nat.Prime (2 ^ 71 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p150 : ¬ Nat.Prime (2 ^ 85 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p151 : ¬ Nat.Prime (2 ^ 99 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p152 : ¬ Nat.Prime (12 ^ 2 - 12 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p153 : Nat.Prime (26 ^ 2 - 26 + 11) :=
  by norm_num
theorem p154 : Nat.Prime (40 ^ 2 - 40 + 11) :=
  by norm_num
theorem p155 : ¬ Nat.Prime (54 ^ 2 - 54 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 13 (by norm_num); norm_num at this
theorem p156 : Nat.Prime (68 ^ 2 - 68 + 11) :=
  by norm_num
theorem p157 : Nat.Prime (82 ^ 2 - 82 + 11) :=
  by norm_num
theorem p158 : ¬ Nat.Prime (96 ^ 2 - 96 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 23 (by norm_num); norm_num at this
theorem p159 : (euklidZeile 22 15 1).2 = 7 :=
  by decide +kernel
theorem p160 : (euklidZeile 126 91 0).1 % (euklidZeile 126 91 0).2 = 35 :=
  by decide +kernel
theorem p161 : (euklidZeile 161 28 2).2 = 7 :=
  by decide +kernel
theorem p162 : Nat.gcd 182 63 = 7 :=
  by decide +kernel
theorem p163 : {y : ℤ | ∃ n : ℤ, n ^ 2 % (3 : ℕ) = y} = (({0, 1} : Finset ℤ) : Set ℤ) :=
  reste_gleich (by decide) (by decide +kernel)
theorem p164 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (4 : ℕ) = y} = (({0, 1, 2, 3} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p165 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (4 : ℕ) = y} = (({0, 2} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p166 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (5 : ℕ) = y} = (({0, 1, 3} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p167 : ¬ ∀ n : ℤ, 1 ≤ n → (9 : ℤ) ∣ n ^ 3 - n :=
  fun h => absurd (h 2 (by decide)) (by decide)
theorem p168 : ¬ SicherNachbarn 3 3 :=
  fun h => absurd (h ((Finset.range 3).image (fun i => 2 * i + 1)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem p169 : ¬ Sicher 4 2 4 :=
  sicher_nicht (fun x => ⟨x.1 % 4, Nat.mod_lt _ (by decide)⟩) (by decide +kernel)
theorem p170 : ¬ (∀ n ≥ 1, summe (fun i => 2 * i) n = n ^ 2) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p171 : ¬ (∀ n ≥ 1, (1 + summe (fun i => 2 ^ i) n) = (n * (n + 1) / 2) ^ 2) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p172 : rekursion 3 2 (2) 2 = 18 :=
  by decide +kernel
theorem p173 : rekursion 1 2 (2) 3 = 22 :=
  by decide +kernel
theorem p174 : ∀ x ∈ Finset.Ico (0 : ℤ) 4, ∀ y ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => (a * b) % 4) x y = (fun a b : ℤ => (a * b) % 4) y x :=
  by decide +kernel
theorem p175 : ∀ x ∈ Finset.Ico (0 : ℤ) 3, ∀ y ∈ Finset.Ico (0 : ℤ) 3, ∀ z ∈ Finset.Ico (0 : ℤ) 3, (fun a b : ℤ => max a b) ((fun a b : ℤ => max a b) x y) z = (fun a b : ℤ => max a b) x ((fun a b : ℤ => max a b) y z) :=
  by decide +kernel
theorem p176 : 1 ∈ Finset.Ico (0 : ℤ) 4 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 4, (∀ x ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => (a * b) % 4) x y = x ∧ (fun a b : ℤ => (a * b) % 4) y x = x) ↔ y = 1 :=
  by decide +kernel
theorem p177 : 7 ∈ Finset.range 14 ∧ ∀ y ∈ Finset.range 14, (addMod 14 7 y = 0 ∧ addMod 14 y 7 = 0) ↔ y = 7 :=
  by decide +kernel
theorem p178 : OrdnungMul 7 3 6 :=
  by decide +kernel
theorem p179 : IstGruppe (Zn 3 \ {0}) (mulMod 3) :=
  zn_ohne_null_prim (by norm_num)
theorem p180 : IstKoerper (Zn 17) (addMod 17) (mulMod 17) 0 :=
  (zp_koerper_iff 17 (by decide)).2 (by norm_num)
theorem p181 : 2 ∈ Finset.range 7 ∧ ∀ y ∈ Finset.range 7, ((6 * y + 3) % 7 = 1) ↔ y = 2 :=
  by decide +kernel
theorem p182 : 0 ∈ Finset.range 7 ∧ ∀ y ∈ Finset.range 7, ((2 * y + 5) % 7 = 5) ↔ y = 0 :=
  by decide +kernel
theorem p183 : Nat.gcd 77 77 = 77 :=
  by decide +kernel
theorem p184 : 2 ^ 4 % 10 = 6 :=
  by decide +kernel
theorem p185 : IstGruppe (Set.univ : Set ℤ) (· + ·) :=
  int_add_abelsche_gruppe.toIstGruppe
theorem p186 : HatNeutrales ({-1, 0, 1} : Set ℤ) (· + ·) :=
  ⟨0, by simp, fun x _ => ⟨zero_add x, add_zero x⟩⟩
theorem p187 : Abgeschlossen (Set.univ : Set (Set ℕ)) (· ∩ ·) :=
  fun _ _ _ _ => trivial
theorem p188 : IstGruppe (Set.univ : Set ℤ) (fun a b => a + b + (5)) :=
  stern_gruppe (5)
theorem p189 : ∀ x : ℤ, (2 + x + (3) = -3 ∧ x + (2) + (3) = -3) ↔ x = -8 :=
  fun x => by omega
theorem p190 : ¬ ((-1 : ℝ) + ((1 : ℝ) / -1) = 0 ∧ (2 : ℝ) * ((1 : ℝ) / 2) = 1) :=
  by norm_num
theorem p191 : (2 : ℝ) + ((-2 : ℝ) / 3) + 2 * ((-2 : ℝ) / 3) = 0 :=
  by norm_num
theorem p192 : ¬ ((-1 : ℝ) + ((-1 : ℝ) / 1) = 0 ∧ (5 : ℝ) * ((1 : ℝ) / 5) = 1) :=
  by norm_num
theorem p193 : ¬ ((∀ x, (fun x y => (![![1, 3, 0, 2], ![3, 2, 1, 0], ![0, 1, 2, 3], ![2, 0, 3, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 3 x = x ∧ (fun x y => (![![1, 3, 0, 2], ![3, 2, 1, 0], ![0, 1, 2, 3], ![2, 0, 3, 1]] : Fin 4 → Fin 4 → Fin 4) x y) x 3 = x)) :=
  by decide +kernel
theorem p194 : ¬ ((fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 1 3 = 0 ∧ (fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 3 1 = 0) :=
  by decide +kernel
theorem p195 : IstGruppe ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) (fun x y => (![![2, 0, 3, 1], ![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 3, 0, 2]] : Fin 4 → Fin 4 → Fin 4) x y) :=
  gruppe_ja (by decide +kernel)
theorem p196 : (fun x y => (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) x y) 1 2 = 0 ∧ (fun x y => (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) x y) 2 1 = 0 :=
  by decide +kernel
theorem p197 : (fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 2 3 = 0 ∧ (fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 3 2 = 0 :=
  by decide +kernel
theorem p198 : 1 ∈ ({1, 2, 3, 6} : Finset ℕ) :=
  by decide +kernel
theorem p199 : 2 ∈ ({2, 3, 4, 7} : Finset ℕ) :=
  by decide +kernel
theorem p200 : (gr 6 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5), (5, 6)] (by decide)).V.filter (fun v => (gr 6 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5), (5, 6)] (by decide)).grad v % 2 = 1) = ({1, 2, 3, 6} : Finset ℕ) :=
  by decide +kernel
theorem p201 : (gr 5 [(1, 2), (2, 3), (2, 5), (3, 5), (4, 5)] (by decide)).grad 5 = 3 :=
  by decide +kernel
theorem p202 : (.inl ({(1, 5), (3, 2), (3, 4), (4, 2), (4, 5), (5, 2)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 5), (3, 2), (3, 4), (4, 2), (4, 5), (5, 2)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p203 : ¬ ((.inl ({(1, 2), (2, 3), (3, 1), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 2), (3, 1), (3, 2), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p204 : ¬ ((.inr ({{1, 4}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 3}, {1, 4}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p205 : ¬ ((.inl ({(1, 4), (3, 2), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 4}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p206 : (.inl ({(1, 2), (1, 3), (4, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 2), (1, 3), (4, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p207 : ¬ ((.inr ({{1, 3}, {1, 4}, {2, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 4}, {2, 3}, {2, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p208 : ¬ ((gr 4 [(1, 4), (2, 4), (3, 4)] (by decide)).E = ({{1, 3}, {1, 4}, {2, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p209 : ¬ ((gr 5 [(1, 3), (1, 5), (2, 4), (3, 4), (3, 5), (4, 5)] (by decide)).E = ({{1, 3}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p210 : ¬ ((gr 4 [(1, 2), (1, 4), (3, 4)] (by decide)).E = ({{1, 2}, {1, 4}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p211 : ¬ ((gr 4 [(1, 4), (2, 3), (2, 4), (3, 4)] (by decide)).E = ({{2, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p212 : ¬ ((gr 4 [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)] (by decide)).E = ({{1, 2}, {1, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p213 : ¬ (({4, 6} : Finset ℕ) ∈ (gr 6 [(1, 2), (1, 6), (2, 3), (2, 5), (3, 4), (3, 5)] (by decide)).E) :=
  by decide +kernel
theorem p214 : ∀ v ∈ (K 4).V, (K 4).grad v = 3 :=
  fun v hv => (grad_K 4 v (Finset.mem_range.mp hv)).trans (by decide +kernel)
theorem p215 : (gr 7 [(1, 2), (1, 7), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)] (by decide)).E.card = 7 :=
  by decide +kernel
theorem p216 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([4, 2, 2, 2, 1, 1] : List ℕ) : Multiset ℕ) → G.E.card = 6 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([4, 2, 2, 2, 1, 1] : List ℕ).sum = 12 := by decide
  omega
theorem p217 : (gr 5 [(1, 2), (2, 3), (3, 4), (3, 5)] (by decide)).V.val.map (gr 5 [(1, 2), (2, 3), (3, 4), (3, 5)] (by decide)).grad = (([3, 2, 1, 1, 1] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p218 : (gr 5 [(1, 2), (1, 3), (1, 4), (2, 3), (2, 5)] (by decide)).V.val.map (gr 5 [(1, 2), (1, 3), (1, 4), (2, 3), (2, 5)] (by decide)).grad = (([3, 3, 2, 1, 1] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p219 : ¬ (ZnSternFin 12 = ({5, 7, 8, 9, 10, 11} : Finset ℕ)) :=
  by decide +kernel
theorem p220 : 3 ∈ ZnSternFin 10 ∧ ∀ y ∈ ZnSternFin 10, (mulMod 10 7 y = 1) ↔ y = 3 :=
  by decide +kernel
theorem p221 : ((({2, 3, 4, 5, 6} : Finset ℕ) ×ˢ ({2, 3, 4, 5, 6} : Finset ℕ)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 ≠ 1)).card = 4 :=
  by decide +kernel
theorem p222 : ¬ ((¬ (gr 6 [(1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (2, 5), (4, 5), (4, 6)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 6 [(1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (2, 5), (4, 5), (4, 6)] (by decide)))) :=
  by
  have t : ¬ (gr 6 [(1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (2, 5), (4, 5), (4, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 6 [(1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (2, 5), (4, 5), (4, 6)] (by decide)) := ⟨[2, 5, 4, 6, 1, 4, 2, 3, 1], 2, 1, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p223 : (HatOffenenEulerweg (gr 7 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (5, 7), (6, 7)] (by decide)) ∧ ¬ (gr 7 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (5, 7), (6, 7)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 7 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (5, 7), (6, 7)] (by decide)).Eulersch := eulertour_nein _ 3 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 7 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (5, 7), (6, 7)] (by decide)) := ⟨[6, 7, 3, 6, 4, 2, 7, 5, 3, 2, 5, 1, 3], 6, 3, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p224 : ¬ ((HatOffenenEulerweg (gr 7 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 5), (4, 6), (4, 7), (5, 6)] (by decide)) ∧ ¬ (gr 7 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 5), (4, 6), (4, 7), (5, 6)] (by decide)).Eulersch)) :=
  by
  have t : ¬ (gr 7 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 5), (4, 6), (4, 7), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : ¬ HatOffenenEulerweg (gr 7 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 5), (4, 6), (4, 7), (5, 6)] (by decide)) := offen_nein_drei _ 1 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  tauto
theorem p225 : (¬ (gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)] (by decide))) :=
  by
  have t : ¬ (gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : ¬ HatOffenenEulerweg (gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)] (by decide)) := offen_nein_drei _ 1 3 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  tauto
theorem p226 : (HatOffenenEulerweg (gr 5 [(1, 4), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)] (by decide)) ∧ ¬ (gr 5 [(1, 4), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 5 [(1, 4), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)] (by decide)).Eulersch := eulertour_nein _ 4 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 5 [(1, 4), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)] (by decide)) := ⟨[5, 4, 2, 3, 5, 1, 4], 5, 4, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p227 : (gr 5 [(1, 3), (1, 5), (2, 4), (3, 4)] (by decide)).Bipartit :=
  bipartit_ja (fun v => decide (v ∈ ({3, 5, 2} : Finset ℕ))) (by decide +kernel)
theorem p228 : ¬ (gr 6 [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 5), (2, 6), (3, 4), (4, 5)] (by decide)).Bipartit :=
  bipartit_nein _ [1, 2, 3, 1] 1 ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
theorem p229 : ∃ G : Graph ℕ, G.Baum ∧ G.V.card = 12 :=
  ⟨wegGraph 12, baum_ja _ (zusammen_ja _ 1 (by decide +kernel) (fun v => v - 1) (fun v => v) (by decide +kernel)) (by decide +kernel), by decide +kernel⟩
theorem p230 : (gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)] (by decide)).E.card = 8 :=
  by decide +kernel
theorem p231 : ∀ A B C : Finset ℕ, (A).card = 7 → (B).card = 8 → (C).card = 6 → (A ∩ B).card = 5 → (A ∩ C).card = 2 → (B ∩ C).card = 2 → (A ∩ B ∩ C).card = 2 → (A ∪ B ∪ C).card = 14 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p232 : ∀ A B C : Finset ℕ, (A).card = 11 → (B).card = 9 → (C).card = 7 → (A ∩ B).card = 3 → (A ∩ C).card = 3 → (B ∩ C).card = 3 → (A ∩ B ∩ C).card = 0 → (A ∪ B ∪ C).card = 18 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p233 : ∀ A B C : Finset ℕ, (A).card = 11 → (B).card = 11 → (C).card = 11 → (A ∩ B ∩ C).card = 2 → (A ∪ B ∪ C).card = 23 → (A ∩ B).card = (A ∩ C).card → (A ∩ B).card = (B ∩ C).card → (A ∩ B).card = 4 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p234 : ∀ A B : Finset ℕ, (A).card = 8 → (B).card = 7 → (A ∪ B).card = 12 → (A ∩ B).card = 3 :=
  by
  intro A B h0 h1 h2
  have h := Finset.card_union_add_card_inter A B
  push_cast at *
  omega
theorem p235 : ∃ A B C : Finset ℕ, (A).card = 13 ∧ (B).card = 13 ∧ (C).card = 9 ∧ (A ∩ B).card = 7 ∧ (A ∩ C).card = 4 ∧ (B ∩ C).card = 6 ∧ (A ∩ B ∩ C).card = 3 ∧ (A ∪ B ∪ C).card = 21 :=
  ⟨({0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 18, 19, 20} : Finset ℕ), ({5, 6, 7, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20} : Finset ℕ), ({8, 9, 14, 15, 16, 17, 18, 19, 20} : Finset ℕ), by decide +kernel⟩
theorem p236 : ((7) : ℝ) ∈ Set.Ioc ((2) : ℝ) ((7) : ℝ) :=
  by norm_num [Set.mem_Ioc]
theorem p237 : (Finset.Icc (2 : ℤ) (5)).card = 4 :=
  by decide +kernel
theorem p238 : ({2, 3, 7, 8} : Finset ℕ) ∩ ({1, 4, 5} : Finset ℕ) = ∅ :=
  by decide +kernel
theorem p239 : Fintype.card (Fin 2 → Fin 2) = 4 :=
  by simp
theorem p240 : ({(1, 2), (1, 3), (2, 3), (2, 4)} : Finset (ℕ × ℕ)) ⊆ ({(1, 2), (1, 3), (1, 4), (2, 3), (2, 4)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(1, 2), (1, 3), (1, 4), (2, 3), (2, 4)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(1, 2), (1, 3), (1, 4), (2, 3), (2, 4)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(1, 2), (1, 3), (1, 4), (2, 3), (2, 4)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(1, 2), (1, 3), (1, 4), (2, 3), (2, 4)} : Finset (ℕ × ℕ)).powerset, ({(1, 2), (1, 3), (2, 3), (2, 4)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(1, 2), (1, 3), (1, 4), (2, 3), (2, 4)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p241 : ¬ ((2, 2) ∈ ({(1, 1), (1, 3), (1, 4), (2, 4), (3, 1), (3, 3), (3, 4)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p242 : (1, 2) ∈ ({(1, 2), (1, 3), (1, 4), (4, 2)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p243 : ¬ (∀ t : ℝ, (fun x : ℝ => x / 2 - (-3)) (2 * t + (-3)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p244 : ∀ t : ℝ, (fun x : ℝ => (x - (1)) / 5) (5 * t + (1)) = t :=
  by intro t; ring
theorem p245 : ¬ (∀ t : ℝ, (fun x : ℝ => 5 * x - (2)) (5 * t + (2)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p246 : ∃ f : Fin 7 → Fin 2, ∀ c, (Finset.univ.filter (fun x => f x = c)).card < 5 :=
  ⟨fun i => ⟨i.1 % 2, Nat.mod_lt _ (by decide +kernel)⟩, by decide +kernel⟩
theorem p247 : ∀ f : Fin 17 → Fin 5, ∃ c, 4 ≤ (Finset.univ.filter (fun x => f x = c)).card :=
  fun f => by
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := 3) f (by simp)
  exact ⟨c, hc⟩
theorem p248 : ¬ ((fun n : ℕ => n ^ 2 ≥ n + 10) 3) :=
  by decide +kernel
theorem p249 : (([[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]] : List (List ℕ)).map List.sum).sum = 2 * 2 :=
  by decide +kernel
theorem p250 : (([[0, 1, 1, 0], [1, 0, 0, 1], [1, 0, 0, 1], [0, 1, 1, 0]] : List (List ℕ)).map List.sum).sum = 2 * 4 :=
  by decide +kernel
theorem p251 : (((Finset.Icc 1 6) ×ˢ (Finset.Icc 1 6)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 2), (1, 5), (2, 3), (2, 6), (4, 6), (5, 6)} : Finset (ℕ × ℕ)))).card = 9 :=
  by decide +kernel
theorem p252 : ¬ (∃ f : Fin 6 → Fin 1, ∀ e ∈ ([(0, 1), (0, 2), (0, 5), (1, 4), (2, 3), (3, 5)] : List (Fin 6 × Fin 6)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p253 : ¬ (∃ f : Fin 5 → Fin 2, ∀ e ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p254 : ¬ (∃ f : Fin 5 → Fin 2, ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (1, 3), (1, 4), (2, 4), (3, 4)] : List (Fin 5 × Fin 5)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p255 : ¬ (∃ f : Fin 4 → Fin 4, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0)] : List (Fin 4 × Fin 4))) = decide ((f u, f v) ∈ ([(0, 2), (1, 3), (2, 0), (2, 3), (3, 1), (3, 2)] : List (Fin 4 × Fin 4)))) :=
  by decide +kernel
theorem p256 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.neg (.und (.neg (.var 1)) (.und (.neg (.var 1)) (.var 0)))) : Formel (Fin 2))) = [true, true, false, true] :=
  by decide +kernel
theorem p257 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.oder (.var 0) (.var 0)) : Formel (Fin 2))) = [false, false, true, true] :=
  by decide +kernel
theorem p258 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.aequiv (.var 0) (.neg (.var 1))) : Formel (Fin 2))) = [false, true, true, false] :=
  by decide +kernel
theorem p259 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.aequiv (.var 1) (.var 1)) : Formel (Fin 2))) = [true, true, true, true] :=
  by decide +kernel
theorem p260 : ∀ c : Fin 3, ((c ≠ 0 → c ≠ 1) ∧ (c ≠ 1 → c ≠ 2)) ↔ c = 0 :=
  by decide +kernel
theorem p261 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c = 2) ∧ (c ≠ 0 → c ≠ 1)) ↔ c = 0) :=
  by decide +kernel
theorem p262 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c ≠ 0) ∧ (c ≠ 1 → c ≠ 2)) ↔ c = 2) :=
  by decide +kernel
theorem p263 : ∀ c : Fin 3, ((c ≠ 2 → c ≠ 1) ∧ (c ≠ 0 → c ≠ 2)) ↔ c = 0 :=
  by decide +kernel
theorem p264 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c ≠ 0) ∧ (c ≠ 0 → c ≠ 2)) ↔ c = 2) :=
  by decide +kernel
theorem p265 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c = 2) ∧ (c ≠ 2 → c ≠ 1)) ↔ c = 1) :=
  by decide +kernel
theorem p266 : ∀ B : Fin 2 → Bool, wert B ((.und (.var 0) (.var 1)) : Formel (Fin 2)) = wert B ((.und (.var 0) (.var 1)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p267 : ∀ B : Fin 3 → Bool, wert B ((.oder (.und (.var 0) (.var 1)) (.neg (.var 2))) : Formel (Fin 3)) = wert B ((.oder (.und (.var 0) (.var 1)) (.neg (.var 2))) : Formel (Fin 3)) :=
  by decide +kernel
theorem p268 : ¬ ∀ P Q : Fin 2 → Bool, ((∀ x, (P x = true) ∨ (Q x = true)) ↔ ((∀ x, (P x = true)) ∨ (∀ x, (Q x = true)))) :=
  by decide +kernel
theorem p269 : ((Finset.Icc 1 30).filter (fun x => (¬ (5 ∣ x)))).card = 24 :=
  by decide +kernel
theorem p270 : ((Finset.Icc 1 30).filter (fun x => (¬ (2 ∣ x)))).card = 15 :=
  by decide +kernel
theorem p271 : (Finset.powersetCard 3 (Finset.range 9)).card = 84 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p272 : ((Finset.Icc 1 30).filter (fun x => 5 ∣ x ∨ 2 ∣ x)).card = 18 :=
  by decide +kernel
theorem p273 : ((Finset.Icc 1 10).image (fun x => (Finset.Icc 1 10).filter (fun y => y % 3 = x % 3))).card = 3 :=
  by decide +kernel
theorem p274 : ((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => y % 5 = x % 5))).card = 5 :=
  by decide +kernel
theorem p275 : ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter (fun p => (p.1 ∣ p.2))).card = 14 :=
  by decide +kernel
theorem p276 : Function.Surjective (fun x : ℤ => x.natAbs) :=
  fun y => ⟨(y : ℤ), by simp⟩
theorem p277 : ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → (({a, b} : Finset ℤ) = {a, b}) :=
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
theorem p278 : ∀ a b c d : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → (|a - c| ≤ 1) → (|c - a| ≤ 1) :=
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
theorem p279 : ¬ (klasse (kongruent 5) 8 = {y | ∃ i : ℤ, y = 4 + 5 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p280 : ¬ (klasse (kongruent 6) 8 = {y | ∃ i : ℤ, 1 ≤ i ∧ y = 2 * i}) :=
  klasse_vielfache_nicht (by decide) (by decide)
theorem p281 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ 1 < x ∧ z = 2 * x + 1} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 9, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p282 : ¬ ({x : ℕ | 1 ≤ x ∧ x < 5} = {x : ℕ | 1 ≤ x ∧ 5 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 5, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p283 : ¬ (Aequivalent ((.neg (.neg (.oder (.var 0) (.var 1)))) : Formel (Fin 2)) ((.und (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p284 : 2 ^ 6 > 6 ^ 2 :=
  by decide
theorem p285 : 2 ^ 20 > 20 ^ 2 :=
  by decide
theorem p286 : 2 ^ 34 > 34 ^ 2 :=
  by decide
theorem p287 : 2 ^ 48 > 48 ^ 2 :=
  by decide
theorem p288 : 2 ^ 62 > 62 ^ 2 :=
  by decide
theorem p289 : 2 ^ 76 > 76 ^ 2 :=
  by decide
theorem p290 : 2 ^ 90 > 90 ^ 2 :=
  by decide
theorem p291 : ¬ ∀ n : ℤ, 1 ≤ n → (4 : ℤ) ∣ n ^ 2 + n :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p292 : ¬ ∀ n : ℤ, 1 ≤ n → (8 : ℤ) ∣ n ^ 3 + 2 * n :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p293 : Sicher 5 4 16 :=
  sicher_genug (by decide) (by decide)
theorem p294 : SicherNachbarn 7 8 :=
  nachbarn_genug 7 8 (by decide)
theorem p295 : rekursion 1 1 (2) 2 = 5 :=
  by decide +kernel
theorem p296 : rekursion 3 1 (2) 3 = 9 :=
  by decide +kernel
theorem p297 : rekursion 3 2 (2) 3 = 38 :=
  by decide +kernel
theorem p298 : rekursion 2 2 (-1) 3 = 9 :=
  by decide +kernel
theorem p299 : fibAb 0 1 4 = 3 :=
  by decide +kernel
theorem p300 : ∀ x ∈ Finset.Ico (0 : ℤ) 6, ∀ y ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (a + b + 1) % 6) x y = (fun a b : ℤ => (a + b + 1) % 6) y x :=
  by decide +kernel
theorem p301 : ∀ x ∈ Finset.Ico (0 : ℤ) 4, ∀ y ∈ Finset.Ico (0 : ℤ) 4, ∀ z ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => (a + b) % 4) ((fun a b : ℤ => (a + b) % 4) x y) z = (fun a b : ℤ => (a + b) % 4) x ((fun a b : ℤ => (a + b) % 4) y z) :=
  by decide +kernel
theorem p302 : 5 ∈ Finset.Ico (0 : ℤ) 7 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 7, (∀ x ∈ Finset.Ico (0 : ℤ) 7, (fun a b : ℤ => (a + b + 2) % 7) x y = x ∧ (fun a b : ℤ => (a + b + 2) % 7) y x = x) ↔ y = 5 :=
  by decide +kernel
theorem p303 : 4 ∈ Finset.Ico (0 : ℤ) 8 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 8, (∀ x ∈ Finset.Ico (0 : ℤ) 8, (fun a b : ℤ => (a + b + 4) % 8) x y = x ∧ (fun a b : ℤ => (a + b + 4) % 8) y x = x) ↔ y = 4 :=
  by decide +kernel
theorem p304 : 3 ∈ Finset.Ico (0 : ℤ) 6 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 6, (∀ x ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (a + b + 3) % 6) x y = x ∧ (fun a b : ℤ => (a + b + 3) % 6) y x = x) ↔ y = 3 :=
  by decide +kernel
theorem p305 : ¬ (IstGruppe (Zn 9 \ {0}) (mulMod 9)) :=
  zn_ohne_null_nicht (a := 3) (b := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem p306 : ¬ (IstGruppe (Zn 4 \ {0}) (mulMod 4)) :=
  zn_ohne_null_nicht (a := 2) (b := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem p307 : 3 ^ 4 % 10 = 1 :=
  by decide +kernel
theorem p308 : 4 ^ 3 % 11 = 9 :=
  by decide +kernel
theorem p309 : ∀ v ∈ (K 5).V, (K 5).grad v = 4 :=
  fun v hv => (grad_K 5 v (Finset.mem_range.mp hv)).trans (by decide +kernel)
theorem p310 : ¬ (ZnSternFin 14 = ({1, 3, 5, 9, 11} : Finset ℕ)) :=
  by decide +kernel
theorem p311 : 4 ∈ ZnSternFin 13 ∧ ∀ y ∈ ZnSternFin 13, (mulMod 13 10 y = 1) ↔ y = 4 :=
  by decide +kernel
theorem p312 : ((({4, 5, 6, 7} : Finset ℕ) ×ˢ ({4, 5, 6, 7} : Finset ℕ)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 = 1)).card = 5 :=
  by decide +kernel
theorem p313 : ¬ (Aequivalent ((.aequiv (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.und (.var 1) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p314 : ¬ (Aequivalent ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) ((.und (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p315 : ¬ (Aequivalent ((.impl (.und (.var 1) (.var 2)) (.var 0)) : Formel (Fin 3)) ((.impl (.oder (.var 1) (.var 2)) (.var 0)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p316 : ¬ (Aequivalent ((.und (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) ((.oder (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p317 : ¬ (Aequivalent ((.oder (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.aequiv (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p318 : ¬ (Aequivalent ((.aequiv (.und (.var 0) (.var 2)) (.neg (.var 1))) : Formel (Fin 3)) ((.aequiv (.und (.neg (.var 1)) (.neg (.var 2))) (.neg (.var 0))) : Formel (Fin 3))) :=
  by decide +kernel
theorem p319 : Aequivalent ((.oder (.var 1) (.var 0)) : Formel (Fin 2)) ((.oder (.var 1) (.var 0)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p320 : ¬ (Aequivalent ((.impl (.var 0) (.neg (.var 1))) : Formel (Fin 2)) ((.und (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p321 : ¬ (Aequivalent ((.aequiv (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2)) ((.aequiv (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p322 : ¬ (Aequivalent ((.oder (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2)) ((.impl (.var 1) (.var 0)) : Formel (Fin 2))) :=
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
