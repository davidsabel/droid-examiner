import PruefVorspann
set_option maxRecDepth 100000
set_option linter.all false
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel DiskreteStrukturen.Relationen DiskreteStrukturen.Beweise
open DiskreteStrukturen.Algebra DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph Pruef
theorem p0 : wert ![false, true] ((.und (.und (.neg (.var 0)) (.neg (.var 1))) (.neg (.var 1))) : Formel (Fin 2)) = false :=
  by decide +kernel
theorem p1 : wert ![false, false] ((.oder (.oder (.var 1) (.var 0)) (.oder (.var 0) (.var 1))) : Formel (Fin 2)) = false :=
  by decide +kernel
theorem p2 : (![true, true] : Fin 2 → Bool) ∈ ({![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p3 : (![false, false] : Fin 2 → Bool) ∈ ({![false, false], ![false, true], ![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p4 : wert ![false, false] ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) = false :=
  by decide +kernel
theorem p5 : ¬ ((∀ x ∈ ({1, 5, 6, 7, 9} : Finset ℕ), (2 ∣ x))) :=
  by decide +kernel
theorem p6 : (∃ x ∈ ({2, 3, 4, 5, 6} : Finset ℕ), (¬ (2 ∣ x))) :=
  by decide +kernel
theorem p7 : modelle ((.oder (.impl (.neg (.var 1)) (.var 2)) (.und (.var 2) (.neg (.var 0)))) : Formel (Fin 3)) = 6 :=
  by decide +kernel
theorem p8 : ¬ (Aequivalent ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.und (.oder (.var 0) (.var 0)) (.oder (.neg (.var 1)) (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p9 : ¬ (Aequivalent ((.neg (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.var 0) : Formel (Fin 2))) :=
  by decide +kernel
theorem p10 : ¬ (Aequivalent ((.neg (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.oder (.var 0) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p11 : ¬ (Aequivalent ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.oder (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p12 : Aequivalent ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) ((.impl (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p13 : Vollstaendig ∅ {jNicht} {jUnd} :=
  voll_nicht_und
theorem p14 : ¬ (Aequivalent ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) ((.neg (.und (.neg (.var 0)) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p15 : ¬ (Erfuellbar ((.und (.und (.und (.neg (.var 1)) (.var 0)) (.und (.var 1) (.neg (.var 1)))) (.neg (.neg (.var 1)))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.und (.und (.und (.neg (.var 1)) (.var 0)) (.und (.var 1) (.neg (.var 1)))) (.neg (.neg (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p16 : ¬ (Tautologie ((.aequiv (.und (.impl (.neg (.var 0)) (.var 0)) (.aequiv (.var 1) (.var 1))) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p17 : ¬ (¬ Erfuellbar ((.neg (.und (.aequiv (.neg (.var 0)) (.var 0)) (.neg (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p18 : ¬ (Erfuellbar ((.oder (.und (.var 0) (.oder (.neg (.var 0)) (.neg (.var 1)))) (.oder (.var 1) (.aequiv (.var 0) (.var 1)))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.oder (.und (.var 0) (.oder (.neg (.var 0)) (.neg (.var 1)))) (.oder (.var 1) (.aequiv (.var 0) (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p19 : ¬ (Tautologie ((.impl (.und (.impl (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p20 : (∀ x ∈ ({1, 2, 3, 4} : Finset ℕ), (∃ y ∈ ({1, 2, 3, 4} : Finset ℕ), (3 ∣ (x + y)))) :=
  by decide +kernel
theorem p21 : ¬ ∀ P Q : Fin 2 → Bool, ((∀ x, (P x = true) ∧ (Q x = true)) ↔ ((∃ x, (P x = true)) ∧ (∃ x, (Q x = true)))) :=
  by decide +kernel
theorem p22 : ∀ (α : Type) (P Q : α → Prop), (((∀ x, P x) ∧ (∀ x, Q x)) ↔ (∀ x, P x ∧ Q x)) :=
  fun α P Q => by first | exact forall_and | exact forall_and.symm | exact exists_or | exact exists_or.symm
theorem p23 : ¬ ∀ P : Fin 2 → Fin 2 → Bool, ((¬ (∀ x, ∀ y, (P x y = true))) ↔ (∀ x, ∀ y, ¬ (P x y = true))) :=
  by decide +kernel
theorem p24 : ((Finset.Icc 1 24).filter (fun x => (3 ∣ x))).card = 8 :=
  by decide +kernel
theorem p25 : ({1} : Finset ℕ) ⊆ ({1, 2} : Finset ℕ) :=
  by decide +kernel
theorem p26 : ({.inr (∅ : Finset (ℕ ⊕ Finset ℕ))} : Finset (ℕ ⊕ Finset (ℕ ⊕ Finset ℕ))).powerset.card = 2 :=
  by first | decide +kernel | simp [Finset.pair_comm]
theorem p27 : ¬ (({1, 3, 6, 8, 9} : Finset ℕ) ∪ ({3, 4, 5, 6, 9} : Finset ℕ) = ({3, 6, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p28 : ¬ (({1, 5, 6, 8, 9} : Finset ℕ) ∩ ({3, 5, 6, 8} : Finset ℕ) = ({3} : Finset ℕ)) :=
  by decide +kernel
theorem p29 : ¬ (({3, 6} : Finset ℕ) ∩ ({1, 3, 4, 7, 8} : Finset ℕ) = ({1, 3, 4, 6, 7, 8} : Finset ℕ)) :=
  by decide +kernel
theorem p30 : ¬ (({3, 5, 7, 9} : Finset ℕ) \ ({5, 6, 7, 8, 9} : Finset ℕ) = ({5, 7, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p31 : ¬ (({4, 7, 9} : Finset ℕ) ∪ ({5, 7, 8} : Finset ℕ) = ({7} : Finset ℕ)) :=
  by decide +kernel
theorem p32 : ({1, 3, 7, 9} : Finset ℕ) ∪ ({1, 2, 4, 7, 9} : Finset ℕ) = ({1, 2, 3, 4, 7, 9} : Finset ℕ) :=
  by decide +kernel
theorem p33 : ({1, 3, 4, 6, 7, 9} : Finset ℕ) \ ({1, 2, 3, 8} : Finset ℕ) = ({4, 6, 7, 9} : Finset ℕ) :=
  by decide +kernel
theorem p34 : 2 ∈ ({2, 9} : Finset ℕ) :=
  by decide +kernel
theorem p35 : (({1, 3, 5} : Finset ℕ) \ (({2, 3, 4} : Finset ℕ) ∪ ({1, 2, 3, 4, 5, 7} : Finset ℕ))).card = 0 :=
  by decide +kernel
theorem p36 : (({1, 2, 6, 7} : Finset ℕ) \ (({1, 5, 6, 7} : Finset ℕ) ∪ ({1, 3, 5, 6, 7} : Finset ℕ))).card = 1 :=
  by decide +kernel
theorem p37 : ¬ ∀ A B C U : Finset ℕ, (A \ B) ∪ B = A :=
  fun h => absurd (h (∅ : Finset ℕ) ({0} : Finset ℕ) (∅ : Finset ℕ) {0, 1, 2, 3, 4}) (by decide)
theorem p38 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (x ∈ A ∩ B ↔ (x ∈ A ∧ x ∉ B)) :=
  by decide +kernel
theorem p39 : (({5, 6} : Finset ℕ) ×ˢ ({1, 4} : Finset ℕ)).card = 4 :=
  by decide +kernel
theorem p40 : (({3, 6} : Finset ℕ) ×ˢ ({2, 6, 8} : Finset ℕ) ×ˢ ({2, 6, 8} : Finset ℕ)).card = 18 :=
  by decide +kernel
theorem p41 : ¬ ((198, 2) ∈ ({2, 4} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ)) :=
  by decide +kernel
theorem p42 : (1, 200) ∈ ({1, 2} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ) :=
  by decide +kernel
theorem p43 : ¬ ((197, 3) ∈ ({3, 4} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ)) :=
  by decide +kernel
theorem p44 : ¬ ((5, 201) ∈ ({4, 5} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ)) :=
  by decide +kernel
theorem p45 : (4, 199) ∈ ({4, 5} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ) :=
  by decide +kernel
theorem p46 : ∃ A B : Finset ℕ, A.card = 1 ∧ B.card = 2 ∧ (A ∩ B).card = 0 :=
  ⟨Finset.range 1, Finset.Ico 1 3, by decide +kernel⟩
theorem p47 : ∀ A : Finset ℕ, A.card = 2 → A.powerset.powerset.card = 16 :=
  by intro A ha; rw [Finset.card_powerset, Finset.card_powerset, ha]; norm_num
theorem p48 : ∃ A B : Finset ℕ, A.card = 2 ∧ B.card = 1 ∧ (A ∩ B).card = 1 :=
  ⟨Finset.range 2, Finset.Ico 1 2, by decide +kernel⟩
theorem p49 : (((Finset.range 8).filter (fun m => m.testBit 0)) \ ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({3, 7} : Finset ℕ) :=
  by decide +kernel
theorem p50 : ¬ (((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 0)) \ ((Finset.range 8).filter (fun m => m.testBit 2)))) = ({4} : Finset ℕ)) :=
  by decide +kernel
theorem p51 : ((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 0)) ∩ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({0, 1, 2, 4, 5, 6} : Finset ℕ) :=
  by decide +kernel
theorem p52 : ¬ (((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 2)) ∩ ((Finset.range 8).filter (fun m => m.testBit 0)))) = ({2, 3, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p53 : ¬ (((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1))) = ({3} : Finset ℕ)) :=
  by decide +kernel
theorem p54 : ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 2))) = ({0, 1, 2, 3} : Finset ℕ) :=
  by decide +kernel
theorem p55 : ({1, 2, 3} : Finset ℕ).powerset.card = 8 :=
  (Finset.card_powerset _).trans (by decide +kernel)
theorem p56 : (Finset.powersetCard 3 (Finset.range 6)).card = 20 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p57 : ∃ A B : Finset ℕ, A.card = 10 ∧ B.card = 11 ∧ (A ∩ B).card = 4 :=
  ⟨Finset.range 10, Finset.Ico 6 17, by decide +kernel⟩
theorem p58 : ∃ A B : Finset ℕ, A.card = 8 ∧ B.card = 12 ∧ (A ∩ B).card = 4 :=
  ⟨Finset.range 8, Finset.Ico 4 16, by decide +kernel⟩
theorem p59 : ¬ (∀ A B C : Finset ℕ, ((A ∪ B ∪ C).card : ℤ) = A.card + B.card + C.card + (1) * ((A ∩ B).card + (A ∩ C).card + (B ∩ C).card) + (1) * (A ∩ B ∩ C).card) :=
  fun h => absurd (h {0} {0} {0}) (by decide)
theorem p60 : ¬ (∀ s ∈ ([-1] : List ℤ), (-1 : ℤ) ^ (({0, 1, 2} : Finset (Fin 3)).card + 1) = s) :=
  by decide +kernel
theorem p61 : ∀ A B : Finset ℕ, A.card = 5 → B.card = 6 → (A ∩ B).card = 2 → (A ∪ B).card = 9 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p62 : ∀ A B : Finset ℕ, A.card = 13 → B.card = 14 → (A ∩ B).card = 5 → (A ∪ B).card = 22 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p63 : ∀ A B : Finset ℕ, A.card = 6 → B.card = 4 → (A ∩ B).card = 1 → (A ∪ B).card = 9 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p64 : ((Finset.Icc 1 24).filter (fun x => 2 ∣ x ∨ 5 ∣ x)).card = 14 :=
  by decide +kernel
theorem p65 : ¬ (symmetrisch (({(0, 0), (0, 1), (1, 0), (1, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3))) :=
  fun h => absurd ((symmetrisch_coe _).1 h) (by decide +kernel)
theorem p66 : ((Finset.Icc 1 10).image (fun x => (Finset.Icc 1 10).filter (fun y => y % 5 = x % 5))).card = 5 :=
  by decide +kernel
theorem p67 : ((Finset.Icc 1 8 ×ˢ Finset.Icc 1 8).filter (fun p => (p.1 ≤ p.2))).card = 36 :=
  by decide +kernel
theorem p68 : ¬ (bijektiv (![2, 2, 3] : Fin 3 → Fin 4)) :=
  by decide +kernel
theorem p69 : Function.Surjective (fun x : ℤ => -x) :=
  fun y => ⟨-y, by simp⟩
theorem p70 : abzaehlbar {x : ℕ | 1 ≤ x ∧ 3 ∣ x} :=
  abz_vielfache
theorem p71 : ¬ (komp (({(1000, 2), (1001, 3), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (1, 1006), (2, 1003), (2, 1005), (3, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1005), (1001, 1004), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p72 : ¬ (komp (({(1001, 4), (1002, 1), (1002, 2), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1004), (1, 1006), (2, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1001, 1004), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p73 : ¬ (komp (({(1000, 3), (1002, 2), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (0, 1005), (0, 1006), (3, 1005), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1005), (1001, 1004), (1002, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p74 : komp (({(1000, 1), (1000, 2), (1001, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (1, 1005), (2, 1005), (3, 1003), (4, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1000, 1005), (1001, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p75 : komp (({(1000, 1), (1000, 2), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (0, 1006), (1, 1003), (2, 1006), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1006), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p76 : ¬ (komp (({(1001, 1), (1001, 4), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (1, 1006), (3, 1004), (4, 1006), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1001, 1004), (1001, 1005), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p77 : ¬ ((1000, 1005) ∈ komp (({(1000, 4), (1002, 1), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1006), (2, 1004), (2, 1005), (4, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p78 : (komp (({(1000, 1), (1000, 4), (1001, 1), (1001, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1004), (0, 1006), (1, 1006), (4, 1005), (5, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 4 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p79 : (komp (({(1000, 1), (1000, 2), (1002, 2), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (2, 1003), (2, 1005), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 4 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p80 : ¬ (((4 : ℤ) * (3 : ℤ) = (6 : ℤ) * (5 : ℤ))) :=
  by decide +kernel
theorem p81 : ¬ ((({(4 : ℤ), (6 : ℤ)} : Finset ℤ) = {(4 : ℤ), (3 : ℤ)})) :=
  by decide +kernel
theorem p82 : ¬ (((5 : ℤ) * (2 : ℤ) = (4 : ℤ) * (3 : ℤ))) :=
  by decide +kernel
theorem p83 : ((3 : ℤ) + 2 * (6 : ℤ) = (7 : ℤ) + 2 * (4 : ℤ)) :=
  by decide +kernel
theorem p84 : ¬ (((2 : ℤ) + (4 : ℤ) = (1 : ℤ) + (6 : ℤ))) :=
  by decide +kernel
theorem p85 : ¬ (((5 : ℤ) + (5 : ℤ) = (7 : ℤ) + (7 : ℤ))) :=
  by decide +kernel
theorem p86 : ¬ (umkehr (({(1, 2), (3, 1), (3, 2), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (3, 1), (3, 2), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p87 : ¬ (umkehr (({(1, 4), (2, 3), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (3, 2), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p88 : umkehr (({(3, 4), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (2, 4), (3, 4), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p89 : umkehr (({(1007, 1008), (1009, 1016), (1011, 1015)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1008, 1007), (1015, 1011), (1016, 1009)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p90 : ¬ (umkehr (({(1, 3), (2, 3), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (3, 1), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p91 : (5, 3) ∈ umkehr (({(1, 4), (3, 4), (3, 5), (5, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p92 : (1, 3) ∈ umkehr (({(3, 1), (3, 2), (3, 4), (4, 5)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p93 : komp (({(2, 2), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (2, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p94 : ¬ (komp (({(1, 4), (2, 4), (3, 3), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 4), (2, 4), (3, 3), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (2, 1), (3, 2), (3, 3), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p95 : komp (({(2, 2), (3, 1), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (3, 1), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p96 : komp (({(3, 3), (3, 4), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(3, 3), (3, 4), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(3, 2), (3, 3), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p97 : komp (({(1, 1), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p98 : (1002, 1) ∈ ({(1000, 4), (1001, 2), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (1, 1004) ∈ ({(1, 1003), (1, 1004), (5, 1003), (5, 1004)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p99 : ¬ ((1001, 4) ∈ ({(1000, 1), (1000, 3), (1001, 3), (1001, 4)} : Finset (ℕ × ℕ)) ∧ (4, 1003) ∈ ({(1, 1003), (1, 1006), (3, 1003), (4, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p100 : ¬ ((1000, 1) ∈ ({(1000, 2), (1000, 3), (1002, 2)} : Finset (ℕ × ℕ)) ∧ (1, 1006) ∈ ({(1, 1006), (2, 1003), (2, 1006), (4, 1003), (5, 1005)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p101 : ¬ ((1000, 5) ∈ ({(1000, 1), (1000, 4), (1001, 3), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (5, 1003) ∈ ({(1, 1004), (4, 1003), (4, 1004), (5, 1005), (5, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p102 : (1001, 4) ∈ ({(1000, 4), (1001, 1), (1001, 4), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (4, 1003) ∈ ({(0, 1004), (2, 1003), (3, 1004), (3, 1006), (4, 1003)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p103 : ¬ ((1002, 3) ∈ ({(1002, 1), (1002, 2), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (3, 1004) ∈ ({(0, 1004), (0, 1005), (1, 1004), (3, 1003), (5, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p104 : ¬ ((39 : ℤ) % 5 = 1) :=
  by decide +kernel
theorem p105 : ¬ ((-4 : ℤ) % 8 = 6) :=
  by decide +kernel
theorem p106 : ¬ ((-20 : ℤ) % 2 = 1) :=
  by decide +kernel
theorem p107 : (51 : ℤ) % 2 = 1 :=
  by decide +kernel
theorem p108 : ¬ ((-8 : ℤ) % 5 = 3) :=
  by decide +kernel
theorem p109 : klasse (kongruent 7) (-3) = klasse (kongruent 7) (-10) :=
  (klassen_gleich _ _ _).2 (by decide +kernel)
theorem p110 : klasse (kongruent 3) (0) = klasse (kongruent 3) (12) :=
  (klassen_gleich _ _ _).2 (by decide +kernel)
theorem p111 : ¬ (klasse (kongruent 6) 7 = {y | ∃ i : ℤ, y = 2 + 6 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p112 : ¬ (klasse (kongruent 5) 7 = {y | ∃ i : ℤ, y = 3 + 5 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p113 : ¬ (klasse (kongruent 4) 6 = {y | ∃ i : ℤ, y = 1 + 4 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p114 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(1, 3), (1, 4), (2, 5), (2, 6), (3, 4), (5, 6)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(1, 3), (1, 4), (2, 5), (2, 6), (3, 4), (5, 6)} : Finset (ℕ × ℕ)))))).card = 2) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(1, 3), (1, 4), (2, 5), (2, 6), (3, 4), (5, 6)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(1, 3), (1, 4), (2, 5), (2, 6), (3, 4), (5, 6)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(1, 3), (1, 4), (2, 5), (2, 6), (3, 4), (5, 6)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(1, 3), (1, 4), (2, 5), (2, 6), (3, 4), (5, 6)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(1, 3), (1, 4), (2, 5), (2, 6), (3, 4), (5, 6)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(1, 3), (1, 4), (2, 5), (2, 6), (3, 4), (5, 6)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p115 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(1, 3), (1, 6), (2, 4), (2, 5), (3, 6), (4, 5)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(1, 3), (1, 6), (2, 4), (2, 5), (3, 6), (4, 5)} : Finset (ℕ × ℕ)))))).card = 2) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(1, 3), (1, 6), (2, 4), (2, 5), (3, 6), (4, 5)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(1, 3), (1, 6), (2, 4), (2, 5), (3, 6), (4, 5)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(1, 3), (1, 6), (2, 4), (2, 5), (3, 6), (4, 5)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(1, 3), (1, 6), (2, 4), (2, 5), (3, 6), (4, 5)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(1, 3), (1, 6), (2, 4), (2, 5), (3, 6), (4, 5)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(1, 3), (1, 6), (2, 4), (2, 5), (3, 6), (4, 5)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p116 : ¬ (surjektiv (![3, 2, 1, 1] : Fin 4 → Fin 4)) :=
  by decide +kernel
theorem p117 : {x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ x = 7 * y} = {x : ℕ | 1 ≤ x ∧ 7 ∣ x} :=
  by
  ext x; constructor
  · rintro ⟨h, y, _, rfl⟩; exact ⟨h, Dvd.intro _ rfl⟩
  · rintro ⟨h, y, rfl⟩; exact ⟨h, y, by omega, rfl⟩
theorem p118 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ 1 < x ∧ z = 2 * x + 1} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 2, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p119 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ 1 < x ∧ z = 2 * x + 1} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 4, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p120 : Aequivalent ((.impl (.var 0) (.neg (.var 0))) : Formel (Fin 2)) ((.neg (.var 0)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p121 : ¬ (Aequivalent ((.oder (.und (.var 0) (.var 1)) (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.und (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p122 : (fun k : ℕ => k + 9) 5 = 14 :=
  by decide +kernel
theorem p123 : ¬ (Aequivalent (.neg (.impl (.var 0) (.var 1)) : Formel (Fin 2)) (.impl (.neg (.var 0)) (.neg (.var 1)))) :=
  by decide +kernel
theorem p124 : Nat.Prime (12 ^ 2 + 12 + 41) :=
  by norm_num
theorem p125 : Nat.Prime (26 ^ 2 + 26 + 41) :=
  by norm_num
theorem p126 : ¬ Nat.Prime (40 ^ 2 + 40 + 41) :=
  by intro h; have := h.eq_one_or_self_of_dvd 41 (by norm_num); norm_num at this
theorem p127 : Nat.Prime (54 ^ 2 + 54 + 41) :=
  by norm_num
theorem p128 : Nat.Prime (68 ^ 2 + 68 + 41) :=
  by norm_num
theorem p129 : ¬ Nat.Prime (82 ^ 2 + 82 + 41) :=
  by intro h; have := h.eq_one_or_self_of_dvd 41 (by norm_num); norm_num at this
theorem p130 : ¬ Nat.Prime (96 ^ 2 + 96 + 41) :=
  by intro h; have := h.eq_one_or_self_of_dvd 47 (by norm_num); norm_num at this
theorem p131 : ¬ (Nat.factorial 10 < 3 ^ 10) :=
  by decide
theorem p132 : ¬ (Nat.factorial 24 < 3 ^ 24) :=
  by decide
theorem p133 : ¬ (Nat.factorial 38 < 3 ^ 38) :=
  by decide
theorem p134 : ¬ (Nat.factorial 52 < 3 ^ 52) :=
  by decide
theorem p135 : ¬ (Nat.factorial 66 < 3 ^ 66) :=
  by decide
theorem p136 : ¬ (Nat.factorial 80 < 3 ^ 80) :=
  by decide
theorem p137 : ¬ (Nat.factorial 94 < 3 ^ 94) :=
  by decide
theorem p138 : ¬ ((7 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p139 : ¬ ((21 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p140 : ¬ ((35 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p141 : ¬ ((49 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p142 : ¬ ((63 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p143 : ¬ ((77 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p144 : ¬ ((91 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p145 : Nat.Prime (2 ^ 4 + 1) :=
  by norm_num
theorem p146 : ¬ Nat.Prime (2 ^ 18 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p147 : ¬ Nat.Prime (2 ^ 32 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 641 (by norm_num); norm_num at this
theorem p148 : ¬ Nat.Prime (2 ^ 46 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p149 : ¬ Nat.Prime (2 ^ 60 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p150 : ¬ Nat.Prime (2 ^ 74 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p151 : ¬ Nat.Prime (2 ^ 88 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 257 (by norm_num); norm_num at this
theorem p152 : Nat.Prime (1 ^ 2 - 1 + 11) :=
  by norm_num
theorem p153 : ¬ Nat.Prime (15 ^ 2 - 15 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 13 (by norm_num); norm_num at this
theorem p154 : Nat.Prime (29 ^ 2 - 29 + 11) :=
  by norm_num
theorem p155 : ¬ Nat.Prime (43 ^ 2 - 43 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 23 (by norm_num); norm_num at this
theorem p156 : Nat.Prime (57 ^ 2 - 57 + 11) :=
  by norm_num
theorem p157 : ¬ Nat.Prime (71 ^ 2 - 71 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p158 : Nat.Prime (85 ^ 2 - 85 + 11) :=
  by norm_num
theorem p159 : ¬ Nat.Prime (99 ^ 2 - 99 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p160 : (euklidZeile 312 264 2) = (48, 24) ∧ 48 / 24 = 2 ∧ 48 % 24 = 0 :=
  by decide +kernel
theorem p161 : (euklidZeile 78 66 1) = (66, 12) ∧ 66 / 12 = 5 ∧ 66 % 12 = 6 :=
  by decide +kernel
theorem p162 : Nat.gcd 25 18 = 1 :=
  by decide +kernel
theorem p163 : Nat.gcd 208 88 = 8 :=
  by decide +kernel
theorem p164 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (3 : ℕ) = y} = (({2} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p165 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (4 : ℕ) = y} = (({0} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p166 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({0, 1, 2, 3, 4, 6, 7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p167 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (5 : ℕ) = y} = (({3} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p168 : ¬ ∀ n : ℤ, 1 ≤ n → (6 : ℤ) ∣ n ^ 3 + 2 * n :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p169 : Sicher 4 4 13 :=
  sicher_genug (by decide) (by decide)
theorem p170 : ¬ (∀ n ≥ 1, summe (fun i => 2 * i - 1) n = (n * (n + 1) / 2) ^ 2) :=
  fun h => absurd (h 2 (by decide)) (by decide)
theorem p171 : ¬ (∀ n ≥ 1, summe (fun i => i) n = n ^ 2 + 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p172 : (1 + summe (fun i => 2 ^ i) 5) = 63 :=
  by decide +kernel
theorem p173 : rekursion 0 2 (0) 3 = 0 :=
  by decide +kernel
theorem p174 : fibAb 2 3 3 = 8 :=
  by decide +kernel
theorem p175 : ∀ x ∈ Finset.Ico (0 : ℤ) 3, ∀ y ∈ Finset.Ico (0 : ℤ) 3, (fun a b : ℤ => max a b) x y = (fun a b : ℤ => max a b) y x :=
  by decide +kernel
theorem p176 : 0 ∈ Finset.Ico (0 : ℤ) 9 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 9, (∀ x ∈ Finset.Ico (0 : ℤ) 9, (fun a b : ℤ => max a b) x y = x ∧ (fun a b : ℤ => max a b) y x = x) ↔ y = 0 :=
  by decide +kernel
theorem p177 : 0 ∈ Finset.Ico (0 : ℤ) 8 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 8, (∀ x ∈ Finset.Ico (0 : ℤ) 8, (fun a b : ℤ => max a b) x y = x ∧ (fun a b : ℤ => max a b) y x = x) ↔ y = 0 :=
  by decide +kernel
theorem p178 : 10 ∈ Finset.Ico 1 11 ∧ ∀ y ∈ Finset.Ico 1 11, (mulMod 11 10 y = 1 ∧ mulMod 11 y 10 = 1) ↔ y = 10 :=
  by decide +kernel
theorem p179 : OrdnungMul 5 3 4 :=
  by decide +kernel
theorem p180 : IstGruppe (Zn 5 \ {0}) (mulMod 5) :=
  zn_ohne_null_prim (by norm_num)
theorem p181 : ¬ (IstKoerper (Zn 10) (addMod 10) (mulMod 10) 0) :=
  fun h => absurd ((zp_koerper_iff 10 (by decide)).1 h) (by norm_num)
theorem p182 : 8 ∈ Finset.range 11 ∧ ∀ y ∈ Finset.range 11, ((7 * y + 6) % 11 = 7) ↔ y = 8 :=
  by decide +kernel
theorem p183 : Nat.gcd 42 21 = 21 :=
  by decide +kernel
theorem p184 : Nat.gcd 10 15 = 5 :=
  by decide +kernel
theorem p185 : 2 ^ 2 % 7 = 4 :=
  by decide +kernel
theorem p186 : IstGruppe ({0}ᶜ : Set ℝ) (· * ·) :=
  real_mul_abelsche_gruppe.toIstGruppe
theorem p187 : HatNeutrales (Set.univ : Set ℚ) (· * ·) :=
  ⟨1, trivial, fun x _ => ⟨one_mul x, mul_one x⟩⟩
theorem p188 : HatNeutrales (Set.univ : Set (Set ℕ)) (· ∩ ·) :=
  ⟨Set.univ, trivial, fun x _ => ⟨Set.univ_inter x, Set.inter_univ x⟩⟩
theorem p189 : ∀ x : ℤ, (-1 + x + (-2) = 2 ∧ x + (-1) + (-2) = 2) ↔ x = 5 :=
  fun x => by omega
theorem p190 : ∀ x : ℤ, (-5 + x + (-1) = 1 ∧ x + (-5) + (-1) = 1) ↔ x = 7 :=
  fun x => by omega
theorem p191 : ¬ ((-1 : ℝ) + ((-1 : ℝ) / 1) = 0 ∧ (2 : ℝ) * ((1 : ℝ) / 2) = 1) :=
  by norm_num
theorem p192 : (4 : ℝ) + ((-4 : ℝ) / 5) + 4 * ((-4 : ℝ) / 5) = 0 :=
  by norm_num
theorem p193 : (-1 : ℝ) + ((1 : ℝ) / 1) = 0 ∧ (5 : ℝ) * ((1 : ℝ) / 5) = 1 :=
  by norm_num
theorem p194 : (∀ x, (fun x y => (![![2, 0, 1], ![0, 1, 2], ![1, 2, 0]] : Fin 3 → Fin 3 → Fin 3) x y) 1 x = x ∧ (fun x y => (![![2, 0, 1], ![0, 1, 2], ![1, 2, 0]] : Fin 3 → Fin 3 → Fin 3) x y) x 1 = x) :=
  by decide +kernel
theorem p195 : (fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 1 1 = 0 ∧ (fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 1 1 = 0 :=
  by decide +kernel
theorem p196 : ¬ ((fun x y => (![![2, 0, 3, 1], ![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 3, 0, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 0 1 = 1 ∧ (fun x y => (![![2, 0, 3, 1], ![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 3, 0, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 1 0 = 1) :=
  by decide +kernel
theorem p197 : ¬ ((∀ x, (fun x y => (![![1, 0, 3, 2], ![0, 1, 2, 3], ![3, 2, 0, 1], ![2, 3, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) 2 x = x ∧ (fun x y => (![![1, 0, 3, 2], ![0, 1, 2, 3], ![3, 2, 0, 1], ![2, 3, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) x 2 = x)) :=
  by decide +kernel
theorem p198 : ¬ ((∀ x, (fun x y => (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) x y) 1 x = x ∧ (fun x y => (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) x y) x 1 = x)) :=
  by decide +kernel
theorem p199 : (gr 4 [(1, 2), (2, 3), (2, 4), (3, 4)] (by decide)).V.filter (fun v => (gr 4 [(1, 2), (2, 3), (2, 4), (3, 4)] (by decide)).grad v % 2 = 1) = ({1, 2} : Finset ℕ) :=
  by decide +kernel
theorem p200 : (gr 7 [(1, 2), (1, 5), (1, 6), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 5), (3, 7), (4, 5), (4, 7), (5, 7)] (by decide)).V.filter (fun v => (gr 7 [(1, 2), (1, 5), (1, 6), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 5), (3, 7), (4, 5), (4, 7), (5, 7)] (by decide)).grad v % 2 = 1) = ({4, 5} : Finset ℕ) :=
  by decide +kernel
theorem p201 : (gr 6 [(1, 3), (1, 4), (1, 5), (2, 5), (2, 6), (3, 4)] (by decide)).grad 6 = 1 :=
  by decide +kernel
theorem p202 : (gr 7 [(1, 3), (1, 5), (2, 4), (2, 7), (3, 4), (3, 5), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] (by decide)).grad 2 = 2 :=
  by decide +kernel
theorem p203 : (.inr ({{1, 2}, {1, 3}, {1, 5}, {2, 3}, {3, 4}, {3, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 3}, {1, 5}, {2, 3}, {3, 4}, {3, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p204 : ¬ ((.inl ({(1, 4), (2, 4), (3, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(2, 4), (3, 1), (4, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p205 : ¬ ((.inr ({{1, 2}, {1, 3}, {2, 4}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 3}, {2, 5}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p206 : ¬ ((.inl ({(2, 1), (2, 3), (4, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 4}, {2, 3}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p207 : ¬ ((.inr ({{1, 2}, {1, 3}, {2, 3}, {3, 4}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 3}, {2, 3}, {2, 4}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p208 : ¬ ((gr 5 [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {3, 4}, {3, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p209 : ¬ ((gr 4 [(1, 2), (1, 4), (2, 4), (3, 4)] (by decide)).E = ({{1, 2}, {1, 4}, {2, 3}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p210 : ¬ ((gr 5 [(1, 3), (1, 5), (2, 4), (3, 4), (3, 5), (4, 5)] (by decide)).E = ({{1, 3}, {1, 5}, {2, 4}, {3, 4}, {3, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p211 : ¬ ((gr 4 [(1, 3), (2, 4), (3, 4)] (by decide)).E = ({{1, 2}, {1, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p212 : ¬ ((gr 4 [(1, 4), (2, 3), (2, 4), (3, 4)] (by decide)).E = ({{1, 2}, {1, 4}, {2, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p213 : ¬ ((gr 4 [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p214 : ¬ (({2, 6} : Finset ℕ) ∈ (gr 6 [(1, 2), (1, 4), (3, 4), (3, 6), (4, 5), (5, 6)] (by decide)).E) :=
  by decide +kernel
theorem p215 : ∀ v ∈ (K 3).V, (K 3).grad v = 2 :=
  fun v hv => (grad_K 3 v (Finset.mem_range.mp hv)).trans (by decide +kernel)
theorem p216 : ¬ (gr 5 [(1, 2), (1, 5), (2, 3), (3, 4), (4, 5)] (by decide)).Bipartit :=
  bipartit_nein _ [1, 2, 3, 4, 5, 1] 1 ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
theorem p217 : (gr 4 [(1, 2), (1, 3), (2, 4)] (by decide)).V.val.map (gr 4 [(1, 2), (1, 3), (2, 4)] (by decide)).grad = (([2, 2, 1, 1] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p218 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([3, 3, 2, 2, 2] : List ℕ) : Multiset ℕ) → G.E.card = 6 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([3, 3, 2, 2, 2] : List ℕ).sum = 12 := by decide
  omega
theorem p219 : (gr 5 [(1, 2), (1, 3), (1, 5), (2, 4), (4, 5)] (by decide)).V.val.map (gr 5 [(1, 2), (1, 3), (1, 5), (2, 4), (4, 5)] (by decide)).grad = (([3, 2, 2, 2, 1] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p220 : ¬ (ZnSternFin 10 = ({3, 4, 6, 7, 8, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p221 : 7 ∈ ZnSternFin 10 ∧ ∀ y ∈ ZnSternFin 10, (mulMod 10 3 y = 1) ↔ y = 7 :=
  by decide +kernel
theorem p222 : ((({4, 5, 6, 7, 8} : Finset ℕ) ×ˢ ({4, 5, 6, 7, 8} : Finset ℕ)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 = 1)).card = 7 :=
  by decide +kernel
theorem p223 : ¬ ((¬ (gr 4 [(1, 2), (1, 3), (1, 4), (3, 4)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 4 [(1, 2), (1, 3), (1, 4), (3, 4)] (by decide)))) :=
  by
  have t : ¬ (gr 4 [(1, 2), (1, 3), (1, 4), (3, 4)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 4 [(1, 2), (1, 3), (1, 4), (3, 4)] (by decide)) := ⟨[2, 1, 4, 3, 1], 2, 1, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p224 : (gr 5 [(1, 2), (1, 3), (2, 4), (3, 4), (4, 5)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 1, 2, 4] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 1, 2, 3] : List ℕ).getD v 0) (by decide +kernel)
theorem p225 : ¬ ((gr 7 [(1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (6, 7)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 7 [(1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (6, 7)] (by decide)).Eulersch := eulertour_nein _ 5 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 7 [(1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (6, 7)] (by decide)) := ⟨[6, 7, 4, 6, 5, 3, 4, 1, 7, 2, 3, 1, 2, 5], 6, 5, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p226 : (gr 6 [(1, 2), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 2, 1, 2, 1] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 2, 1, 2, 1] : List ℕ).getD v 0) (by decide +kernel)
theorem p227 : ¬ ((¬ (gr 6 [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 6 [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)))) :=
  by
  have t : ¬ (gr 6 [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 2 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 6 [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)) := ⟨[6, 5, 4, 6, 3, 5, 2, 4, 1, 3, 2], 6, 2, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p228 : ¬ (gr 6 [(1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (5, 6)] (by decide)).Bipartit :=
  bipartit_nein _ [1, 2, 4, 1] 1 ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
theorem p229 : (gr 5 [(1, 2), (1, 3), (1, 4), (3, 5)] (by decide)).Bipartit :=
  bipartit_ja (fun v => decide (v ∈ ({2, 3, 4} : Finset ℕ))) (by decide +kernel)
theorem p230 : (gr 7 [(1, 2), (1, 3), (2, 4), (2, 5), (2, 6), (3, 7)] (by decide)).Baum :=
  baum_ja _ (zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 1, 2, 2, 2, 3] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 1, 2, 2, 2, 2] : List ℕ).getD v 0) (by decide +kernel)) (by decide +kernel)
theorem p231 : (gr 8 [(1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)] (by decide)).E.card = 16 :=
  by decide +kernel
theorem p232 : ∃ A B C : Finset ℕ, (A).card = 12 ∧ (B).card = 11 ∧ (C).card = 12 ∧ (A ∩ B).card = 5 ∧ (A ∩ C).card = 5 ∧ (B ∩ C).card = 5 ∧ (A ∩ B ∩ C).card = 2 ∧ (A ∪ B ∪ C).card = 22 :=
  ⟨({0, 1, 2, 3, 11, 12, 13, 14, 15, 16, 20, 21} : Finset ℕ), ({4, 5, 6, 11, 12, 13, 17, 18, 19, 20, 21} : Finset ℕ), ({7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21} : Finset ℕ), by decide +kernel⟩
theorem p233 : ∃ A B C : Finset ℕ, (A).card = 7 ∧ (B).card = 11 ∧ (C).card = 10 ∧ (A ∩ B).card = 4 ∧ (A ∩ C).card = 2 ∧ (B ∩ C).card = 3 ∧ (A ∩ B ∩ C).card = 1 ∧ (A ∪ B ∪ C).card = 20 :=
  ⟨({0, 1, 13, 14, 15, 16, 19} : Finset ℕ), ({2, 3, 4, 5, 6, 13, 14, 15, 17, 18, 19} : Finset ℕ), ({7, 8, 9, 10, 11, 12, 16, 17, 18, 19} : Finset ℕ), by decide +kernel⟩
theorem p234 : ∃ A B C : Finset ℕ, (A).card = 12 ∧ (B).card = 10 ∧ (C).card = 11 ∧ (A ∩ B).card = 5 ∧ (A ∩ C).card = 5 ∧ (B ∩ C).card = 5 ∧ (A ∩ B ∩ C).card = 3 ∧ (A ∪ B ∪ C).card = 21 :=
  ⟨({0, 1, 2, 3, 4, 12, 13, 14, 15, 18, 19, 20} : Finset ℕ), ({5, 6, 7, 12, 13, 16, 17, 18, 19, 20} : Finset ℕ), ({8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20} : Finset ℕ), by decide +kernel⟩
theorem p235 : ∀ A B C : Finset ℕ, (A).card = 9 → (B).card = 13 → (C).card = 9 → (A ∩ B ∩ C).card = 1 → (A ∪ B ∪ C).card = 20 → (A ∩ B).card = (A ∩ C).card → (A ∩ B).card = (B ∩ C).card → (A ∩ B).card = 4 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p236 : ∀ A B C : Finset ℕ, (A).card = 12 → (B).card = 9 → (C).card = 9 → (A ∩ B).card = 3 → (A ∩ C).card = 4 → (B ∩ C).card = 2 → (A ∪ B ∪ C).card = 22 → (A ∩ B ∩ C).card = 1 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p237 : ¬ (((7) : ℝ) ∈ Set.Icc ((1) : ℝ) ((6) : ℝ)) :=
  by norm_num [Set.mem_Icc]
theorem p238 : ({3, 4, 8, 9} : Finset ℕ) ∩ ({1, 6} : Finset ℕ) = ∅ :=
  by decide +kernel
theorem p239 : ({3, 4, 7} : Finset ℕ) ∩ ({2, 8, 9} : Finset ℕ) = ∅ :=
  by decide +kernel
theorem p240 : Fintype.card (Fin 7 → Fin 2) = 128 :=
  by simp
theorem p241 : (1, 1) ∈ ({(1, 1), (1, 2), (2, 1), (2, 2)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p242 : ({(2, 4), (4, 2)} : Finset (ℕ × ℕ)) ⊆ ({(2, 2), (2, 4), (4, 2), (4, 4)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(2, 2), (2, 4), (4, 2), (4, 4)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(2, 2), (2, 4), (4, 2), (4, 4)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(2, 2), (2, 4), (4, 2), (4, 4)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(2, 2), (2, 4), (4, 2), (4, 4)} : Finset (ℕ × ℕ)).powerset, ({(2, 4), (4, 2)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(2, 2), (2, 4), (4, 2), (4, 4)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p243 : ∀ x : ℝ, 6 * x + (-2) = -8 ↔ x = -1 :=
  by intro x; constructor <;> intro h <;> linarith
theorem p244 : ∀ t : ℝ, (fun x : ℝ => (x - (5)) / 2) (2 * t + (5)) = t :=
  by intro t; ring
theorem p245 : ¬ (∀ t : ℝ, (fun x : ℝ => 5 * x - (4)) (5 * t + (4)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p246 : ∀ x : ℝ, 6 * x + (-3) = -15 ↔ x = -2 :=
  by intro x; constructor <;> intro h <;> linarith
theorem p247 : ∀ f : Fin 3 → Fin 2, ∃ c, 2 ≤ (Finset.univ.filter (fun x => f x = c)).card :=
  fun f => by
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := 1) f (by simp)
  exact ⟨c, hc⟩
theorem p248 : ∀ n ∈ Finset.Icc 3 40, 2 ^ n > 2 * n + 1 :=
  by decide +kernel
theorem p249 : ∀ n ∈ Finset.Icc 4 40, 2 ^ n ≥ n ^ 2 :=
  by decide +kernel
theorem p250 : ¬ ((([[0, 1, 0, 0], [1, 0, 0, 1], [0, 0, 0, 1], [0, 1, 1, 0]] : List (List ℕ)).getD 0 []).getD 3 0 = 1) :=
  by decide +kernel
theorem p251 : (([[0, 1, 0], [1, 0, 0], [0, 0, 0]] : List (List ℕ)).getD 1 []).sum = 1 :=
  by decide +kernel
theorem p252 : (((Finset.Icc 1 6) ×ˢ (Finset.Icc 1 6)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 2), (1, 5), (2, 3), (2, 6), (3, 4), (3, 5), (4, 6)} : Finset (ℕ × ℕ)))).card = 8 :=
  by decide +kernel
theorem p253 : ∃ f : Fin 5 → Fin 3, ∀ e ∈ ([(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p254 : ∃ f : Fin 4 → Fin 3, ∀ e ∈ ([(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p255 : ∃ f : Fin 5 → Fin 3, ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (2, 3), (3, 4)] : List (Fin 5 × Fin 5)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p256 : ∃ f : Fin 5 → Fin 5, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 2), (0, 4), (1, 4), (2, 0), (2, 3), (2, 4), (3, 2), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3)] : List (Fin 5 × Fin 5))) = decide ((f u, f v) ∈ ([(0, 1), (0, 3), (1, 0), (1, 3), (1, 4), (2, 3), (3, 0), (3, 1), (3, 2), (3, 4), (4, 1), (4, 3)] : List (Fin 5 × Fin 5))) :=
  ⟨![0, 2, 1, 4, 3], by decide +kernel⟩
theorem p257 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.oder (.impl (.neg (.var 1)) (.und (.var 1) (.var 0))) (.neg (.var 1))) : Formel (Fin 2))) = [true, true, true, true] :=
  by decide +kernel
theorem p258 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.impl (.var 1) (.var 0)) : Formel (Fin 2))) = [true, false, true, true] :=
  by decide +kernel
theorem p259 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.und (.var 0) (.var 1)) (.var 1)) : Formel (Fin 2))) = [false, false, false, true] :=
  by decide +kernel
theorem p260 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.var 1) (.oder (.var 0) (.var 0))) : Formel (Fin 2))) = [false, false, false, true] :=
  by decide +kernel
theorem p261 : ∀ c : Fin 3, ((c ≠ 2 → c ≠ 0) ∧ (c ≠ 0 → c = 2)) ↔ c = 2 :=
  by decide +kernel
theorem p262 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c = 1) ∧ (c ≠ 2 → c ≠ 1)) ↔ c = 2) :=
  by decide +kernel
theorem p263 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c ≠ 0) ∧ (c ≠ 2 → c ≠ 1)) ↔ c = 0) :=
  by decide +kernel
theorem p264 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c = 0) ∧ (c ≠ 1 → c ≠ 0)) ↔ c = 1) :=
  by decide +kernel
theorem p265 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c = 1) ∧ (c ≠ 1 → c ≠ 2)) ↔ c = 2) :=
  by decide +kernel
theorem p266 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c = 1) ∧ (c ≠ 2 → c ≠ 0)) ↔ c = 2) :=
  by decide +kernel
theorem p267 : ∀ B : Fin 2 → Bool, wert B ((.und (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) = wert B ((.und (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p268 : ∀ B : Fin 3 → Bool, wert B ((.oder (.oder (.var 0) (.var 1)) (.und (.var 0) (.var 2))) : Formel (Fin 3)) = wert B ((.oder (.oder (.var 0) (.var 1)) (.und (.var 0) (.var 2))) : Formel (Fin 3)) :=
  by decide +kernel
theorem p269 : ((Finset.Icc 1 20).filter (fun x => (¬ (4 ∣ x)))).card = 15 :=
  by decide +kernel
theorem p270 : ((Finset.Icc 1 24).filter (fun x => (5 ∣ x))).card = 4 :=
  by decide +kernel
theorem p271 : ((Finset.Icc 1 20).filter (fun x => (¬ (5 ∣ x)))).card = 16 :=
  by decide +kernel
theorem p272 : (Finset.powersetCard 3 (Finset.range 8)).card = 56 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p273 : ((Finset.Icc 1 24).filter (fun x => 3 ∣ x ∨ 2 ∣ x)).card = 16 :=
  by decide +kernel
theorem p274 : ((Finset.Icc 1 15).image (fun x => (Finset.Icc 1 15).filter (fun y => y % 4 = x % 4))).card = 4 :=
  by decide +kernel
theorem p275 : ((Finset.Icc 1 10).image (fun x => (Finset.Icc 1 10).filter (fun y => y % 2 = x % 2))).card = 2 :=
  by decide +kernel
theorem p276 : ((Finset.Icc 1 8 ×ˢ Finset.Icc 1 8).filter (fun p => (p.1 < p.2))).card = 28 :=
  by decide +kernel
theorem p277 : Function.Injective (fun x : ℤ => x + 1) :=
  fun a b h => by simp only at h; omega
theorem p278 : ∀ a b c d : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → (a - b = c - d) → (c - d = a - b) :=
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
theorem p279 : ∀ a b c d e f : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ e → 1 ≤ f → (a ≤ c ∧ b ≤ d) → (c ≤ e ∧ d ≤ f) → (a ≤ e ∧ b ≤ f) :=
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
theorem p280 : klasse (kongruent 5) 6 = {y | ∃ i : ℤ, y = 1 + 5 * i} :=
  klasse_liste (by decide +kernel)
theorem p281 : {x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ x = 3 * y} = {x : ℕ | 1 ≤ x ∧ 3 ∣ x} :=
  by
  ext x; constructor
  · rintro ⟨h, y, _, rfl⟩; exact ⟨h, Dvd.intro _ rfl⟩
  · rintro ⟨h, y, rfl⟩; exact ⟨h, y, by omega, rfl⟩
theorem p282 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ 1 < x ∧ z = 2 * x + 1} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 6, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p283 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 3, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p284 : ¬ (Aequivalent ((.neg (.und (.var 0) (.impl (.var 0) (.var 0)))) : Formel (Fin 2)) ((.neg (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p285 : 2 ^ 9 > 9 ^ 2 :=
  by decide
theorem p286 : 2 ^ 23 > 23 ^ 2 :=
  by decide
theorem p287 : 2 ^ 37 > 37 ^ 2 :=
  by decide
theorem p288 : 2 ^ 51 > 51 ^ 2 :=
  by decide
theorem p289 : 2 ^ 65 > 65 ^ 2 :=
  by decide
theorem p290 : 2 ^ 79 > 79 ^ 2 :=
  by decide
theorem p291 : 2 ^ 93 > 93 ^ 2 :=
  by decide
theorem p292 : ¬ ∀ n : ℤ, 1 ≤ n → (12 : ℤ) ∣ n ^ 3 + 2 * n :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p293 : ¬ ∀ n : ℤ, 1 ≤ n → (12 : ℤ) ∣ n * (n + 1) * (n + 2) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p294 : ¬ Sicher 2 3 4 :=
  sicher_nicht (fun x => ⟨x.1 % 2, Nat.mod_lt _ (by decide)⟩) (by decide +kernel)
theorem p295 : ¬ Sicher 4 3 8 :=
  sicher_nicht (fun x => ⟨x.1 % 4, Nat.mod_lt _ (by decide)⟩) (by decide +kernel)
theorem p296 : rekursion 2 2 (0) 3 = 16 :=
  by decide +kernel
theorem p297 : rekursion 1 2 (1) 2 = 7 :=
  by decide +kernel
theorem p298 : rekursion 3 2 (3) 2 = 21 :=
  by decide +kernel
theorem p299 : rekursion 2 1 (3) 3 = 11 :=
  by decide +kernel
theorem p300 : fibAb 1 3 3 = 7 :=
  by decide +kernel
theorem p301 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 5, ∀ y ∈ Finset.Ico (0 : ℤ) 5, ∀ z ∈ Finset.Ico (0 : ℤ) 5, (fun a b : ℤ => (2 * a + b) % 5) ((fun a b : ℤ => (2 * a + b) % 5) x y) z = (fun a b : ℤ => (2 * a + b) % 5) x ((fun a b : ℤ => (2 * a + b) % 5) y z)) :=
  by decide +kernel
theorem p302 : ∀ x ∈ Finset.Ico (0 : ℤ) 3, ∀ y ∈ Finset.Ico (0 : ℤ) 3, ∀ z ∈ Finset.Ico (0 : ℤ) 3, (fun a b : ℤ => (a + b) % 3) ((fun a b : ℤ => (a + b) % 3) x y) z = (fun a b : ℤ => (a + b) % 3) x ((fun a b : ℤ => (a + b) % 3) y z) :=
  by decide +kernel
theorem p303 : 1 ∈ Finset.Ico (0 : ℤ) 4 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 4, (∀ x ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => (a + b + 3) % 4) x y = x ∧ (fun a b : ℤ => (a + b + 3) % 4) y x = x) ↔ y = 1 :=
  by decide +kernel
theorem p304 : 2 ∈ Finset.Ico (0 : ℤ) 7 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 7, (∀ x ∈ Finset.Ico (0 : ℤ) 7, (fun a b : ℤ => (a + b + 5) % 7) x y = x ∧ (fun a b : ℤ => (a + b + 5) % 7) y x = x) ↔ y = 2 :=
  by decide +kernel
theorem p305 : 4 ∈ Finset.Ico (0 : ℤ) 7 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 7, (∀ x ∈ Finset.Ico (0 : ℤ) 7, (fun a b : ℤ => (a + b + 3) % 7) x y = x ∧ (fun a b : ℤ => (a + b + 3) % 7) y x = x) ↔ y = 4 :=
  by decide +kernel
theorem p306 : IstGruppe (Zn 11) (addMod 11) :=
  (zn_add_gruppe 11 (by decide)).toIstGruppe
theorem p307 : ¬ (IstKoerper (Zn 15) (addMod 15) (mulMod 15) 0) :=
  fun h => absurd ((zp_koerper_iff 15 (by decide)).1 h) (by norm_num)
theorem p308 : 3 ^ 2 % 10 = 9 :=
  by decide +kernel
theorem p309 : 3 ^ 2 % 11 = 9 :=
  by decide +kernel
theorem p310 : ∀ v ∈ (gr 7 [(1, 2), (1, 7), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)] (by decide)).V, (gr 7 [(1, 2), (1, 7), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)] (by decide)).grad v = 2 :=
  by decide +kernel
theorem p311 : 11 ∈ ZnSternFin 13 ∧ ∀ y ∈ ZnSternFin 13, (mulMod 13 6 y = 1) ↔ y = 11 :=
  by decide +kernel
theorem p312 : 9 ∈ ZnSternFin 13 ∧ ∀ y ∈ ZnSternFin 13, (mulMod 13 3 y = 1) ↔ y = 9 :=
  by decide +kernel
theorem p313 : ∀ n ≥ 1, summe (fun i => i) n = (n + 1) * n / 2 :=
  gauss_summe'
theorem p314 : Aequivalent ((.impl (.und (.var 0) (.var 1)) (.neg (.var 2))) : Formel (Fin 3)) ((.impl (.und (.var 0) (.var 1)) (.neg (.var 2))) : Formel (Fin 3)) :=
  by decide +kernel
theorem p315 : ¬ (Aequivalent ((.impl (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p316 : ¬ (Aequivalent ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.impl (.var 1) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p317 : ¬ (Aequivalent ((.oder (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.und (.var 1) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p318 : Aequivalent ((.oder (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.oder (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p319 : ¬ (Aequivalent ((.und (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) ((.oder (.var 0) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p320 : Aequivalent ((.und (.var 0) (.var 1)) : Formel (Fin 2)) ((.und (.var 0) (.var 1)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p321 : ¬ (Aequivalent ((.und (.neg (.var 1)) (.var 0)) : Formel (Fin 2)) ((.und (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p322 : ¬ (Aequivalent ((.impl (.oder (.var 2) (.var 0)) (.neg (.var 1))) : Formel (Fin 3)) ((.impl (.und (.neg (.var 1)) (.var 2)) (.var 0)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p323 : ¬ (Aequivalent ((.oder (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.aequiv (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut alle : Array Name := #[]
  for i in [0:324] do
    let n := Name.mkSimple s!"p{i}"
    unless env.contains n do throwError "Satz {n} fehlt"
    for a in (← Lean.collectAxioms n) do
      unless alle.contains a do alle := alle.push a
  logInfo m!"Sätze p0 bis p323 vorhanden. Verwendete AXIOME {alle.toList}"
