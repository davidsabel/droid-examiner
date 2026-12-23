import PruefVorspann
set_option maxRecDepth 100000
set_option linter.all false
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel DiskreteStrukturen.Relationen DiskreteStrukturen.Beweise
open DiskreteStrukturen.Algebra DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph Pruef
theorem p0 : wert ![true, false] ((.oder (.und (.neg (.var 0)) (.neg (.var 0))) (.und (.neg (.var 0)) (.var 1))) : Formel (Fin 2)) = false :=
  by decide +kernel
theorem p1 : wert ![true, false] ((.impl (.und (.var 0) (.var 1)) (.aequiv (.var 1) (.var 1))) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p2 : ∀ B : Fin 2 → Bool, wert B ((.aequiv (.oder (.var 0) (.neg (.var 1))) (.var 1)) : Formel (Fin 2)) = true ↔ B ∈ ({![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p3 : ∀ B : Fin 2 → Bool, wert B ((.aequiv (.impl (.neg (.var 1)) (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) = false ↔ B ∈ ({![false, false], ![false, true], ![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p4 : wert ![false, true] ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p5 : (∃ x ∈ ({5, 7, 8, 9} : Finset ℕ), (2 ∣ x)) :=
  by decide +kernel
theorem p6 : ¬ ((∀ x ∈ ({1, 4, 5, 7} : Finset ℕ), (x < 2))) :=
  by decide +kernel
theorem p7 : modelle ((.oder (.var 2) (.oder (.neg (.var 0)) (.var 1))) : Formel (Fin 3)) = 7 :=
  by decide +kernel
theorem p8 : wert ![true, false] ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) = false :=
  by decide +kernel
theorem p9 : ¬ (Aequivalent ((.neg (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.und (.impl (.var 1) (.neg (.var 1))) (.oder (.var 1) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p10 : ¬ (Aequivalent ((.neg (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.neg (.oder (.var 0) (.neg (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p11 : ¬ (Aequivalent ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.und (.und (.var 0) (.var 0)) (.aequiv (.var 0) (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p12 : ¬ (Aequivalent ((.oder (.var 0) (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.var 1) : Formel (Fin 2))) :=
  by decide +kernel
theorem p13 : ¬ (Vollstaendig ∅ {jNicht} {jAequiv}) :=
  nicht_voll_nicht_aequiv
theorem p14 : nurNegOder ((.neg (.oder (.neg (.var 0)) (.neg (.var 1)))) : Formel (Fin 2)) :=
  by simp [nurNegOder]
theorem p15 : ¬ (Tautologie ((.und (.und (.und (.neg (.var 1)) (.var 0)) (.und (.var 1) (.neg (.var 1)))) (.neg (.neg (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p16 : ¬ (¬ Erfuellbar ((.und (.neg (.var 0)) (.und (.oder (.var 1) (.var 1)) (.impl (.var 0) (.neg (.var 1))))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p17 : ¬ (Erfuellbar ((.neg (.und (.aequiv (.neg (.var 0)) (.var 0)) (.neg (.var 1)))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.neg (.und (.aequiv (.neg (.var 0)) (.var 0)) (.neg (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p18 : Tautologie ((.oder (.und (.var 0) (.oder (.neg (.var 0)) (.neg (.var 1)))) (.oder (.var 1) (.aequiv (.var 0) (.var 1)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p19 : ¬ Erfuellbar ((.neg (.oder (.oder (.var 1) (.var 0)) (.neg (.var 1)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p20 : (∀ x ∈ ({1, 2, 3, 4} : Finset ℕ), (∃ y ∈ ({1, 2, 3, 4} : Finset ℕ), (2 ∣ (x + y)))) :=
  by decide +kernel
theorem p21 : ¬ ∀ P Q : Fin 2 → Bool, ((∀ x, (P x = true) ∧ (Q x = true)) ↔ ((∀ x, (P x = true)) ∨ (∀ x, (Q x = true)))) :=
  by decide +kernel
theorem p22 : ¬ ∀ P Q : Fin 2 → Bool, ((∃ x, (P x = true) ∧ (Q x = true)) ↔ ((∃ x, (P x = true)) ∧ (∃ x, (Q x = true)))) :=
  by decide +kernel
theorem p23 : ¬ ∀ P : Fin 2 → Fin 2 → Bool, ((¬ (∀ x, ∀ y, (P x y = true))) ↔ (∀ x, ∃ y, ¬ (P x y = true))) :=
  by decide +kernel
theorem p24 : ((Finset.Icc 1 20).filter (fun x => (2 ∣ x))).card = 10 :=
  by decide +kernel
theorem p25 : ({1} : Finset ℕ) ⊆ ({1, 2, 3, 7} : Finset ℕ) :=
  by decide +kernel
theorem p26 : (∅ : Finset (ℕ ⊕ Finset (ℕ ⊕ Finset ℕ))).powerset.card = 1 :=
  by first | decide +kernel | simp [Finset.pair_comm]
theorem p27 : ({4, 5} : Finset ℕ) ∩ ({5, 9} : Finset ℕ) = ({5} : Finset ℕ) :=
  by decide +kernel
theorem p28 : ({1, 5, 6, 8, 9} : Finset ℕ) ∩ ({3, 5, 6, 8} : Finset ℕ) = ({5, 6, 8} : Finset ℕ) :=
  by decide +kernel
theorem p29 : ({1, 2, 5, 7, 8} : Finset ℕ) ∪ ({1, 4, 6, 8, 9} : Finset ℕ) = ({1, 2, 4, 5, 6, 7, 8, 9} : Finset ℕ) :=
  by decide +kernel
theorem p30 : ¬ (({3, 5, 7, 9} : Finset ℕ) \ ({5, 6, 7, 8, 9} : Finset ℕ) = ({3, 5, 6, 7, 8, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p31 : ¬ (({4, 7, 8} : Finset ℕ) \ ({1, 2, 4, 5, 9} : Finset ℕ) = ({1, 2, 4, 5, 7, 8, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p32 : ¬ (({1, 3, 7, 9} : Finset ℕ) ∪ ({1, 2, 4, 7, 9} : Finset ℕ) = ({3} : Finset ℕ)) :=
  by decide +kernel
theorem p33 : 5 ∈ ({5, 6, 7, 8, 9} : Finset ℕ) :=
  by decide +kernel
theorem p34 : ({1, 2, 4, 7, 9} : Finset ℕ) ∩ ({2, 5, 6, 9} : Finset ℕ) = ({2, 9} : Finset ℕ) :=
  by decide +kernel
theorem p35 : (((Finset.Icc 1 10) \ ({1, 4, 7, 8} : Finset ℕ)) ∩ ({1, 2, 6, 7} : Finset ℕ)).card = 2 :=
  by decide +kernel
theorem p36 : ((({1, 2, 3, 8, 9} : Finset ℕ) ∩ ({2, 3, 5, 8, 9} : Finset ℕ)) ∪ ({1, 2, 4, 6, 7, 8} : Finset ℕ)).card = 8 :=
  by decide +kernel
theorem p37 : ¬ ∀ A B C U : Finset ℕ, A ∪ B = A ∪ C → B = C :=
  fun h => absurd (h ({0} : Finset ℕ) (∅ : Finset ℕ) ({0} : Finset ℕ) {0, 1, 2, 3, 4}) (by decide)
theorem p38 : ∀ (α : Type) (A B : Set α) (x : α), (A = B ↔ (∀ y, y ∈ A ↔ y ∈ B)) :=
  fun α A B x => by first | exact Iff.rfl | exact Set.ext_iff
theorem p39 : (({2, 3, 6, 8} : Finset ℕ) ×ˢ ({1, 3, 7} : Finset ℕ)).card = 12 :=
  by decide +kernel
theorem p40 : (({4, 9} : Finset ℕ) ×ˢ ({1, 9} : Finset ℕ)).card = 4 :=
  by decide +kernel
theorem p41 : (2, 198) ∈ ({2, 4} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ) :=
  by decide +kernel
theorem p42 : ¬ ((199, 2) ∈ ({2, 4} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p43 : ¬ ((3, 199) ∈ ({3, 4} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ)) :=
  by decide +kernel
theorem p44 : ¬ ((1, 198) ∈ ({4, 5} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ)) :=
  by decide +kernel
theorem p45 : ¬ ((1, 199) ∈ ({4, 5} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p46 : ∀ A B : Finset ℕ, A.card = 1 → B.card = 2 → Disjoint A B → (A ∪ B).powerset.card = 8 :=
  by
  intro A B ha hb hd
  have h := Finset.card_union_of_disjoint hd
  rw [Finset.card_powerset, h, ha, hb]; norm_num
theorem p47 : ∃ A B : Finset ℕ, A.card = 2 ∧ B.card = 2 ∧ (A ∩ B).card = 2 :=
  ⟨Finset.range 2, Finset.Ico 0 2, by decide +kernel⟩
theorem p48 : ∀ A B : Finset ℕ, A.card = 2 → B.card = 1 → (A ∩ B).card = 1 → (A ∪ B).powerset.card = 4 :=
  by intro A B ha hb hc; have h := sieb A B ha hb hc; rw [Finset.card_powerset, h]; norm_num
theorem p49 : ¬ (((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 0)) ∪ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({3, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p50 : ((((Finset.range 8).filter (fun m => m.testBit 2)) \ ((Finset.range 8).filter (fun m => m.testBit 0))) \ ((Finset.range 8).filter (fun m => m.testBit 1))) = ({4} : Finset ℕ) :=
  by decide +kernel
theorem p51 : ¬ ((((Finset.range 8).filter (fun m => m.testBit 1)) \ ((Finset.range 8).filter (fun m => m.testBit 0))) = ({0, 1, 2, 4, 5, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p52 : (((Finset.range 8).filter (fun m => m.testBit 1)) \ (((Finset.range 8).filter (fun m => m.testBit 2)) ∩ ((Finset.range 8).filter (fun m => m.testBit 0)))) = ({2, 3, 6} : Finset ℕ) :=
  by decide +kernel
theorem p53 : ¬ (((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 2))) = ({3} : Finset ℕ)) :=
  by decide +kernel
theorem p54 : (((Finset.range 8).filter (fun m => m.testBit 2)) ∪ ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 0)))) = ({0, 2, 4, 5, 6, 7} : Finset ℕ) :=
  by decide +kernel
theorem p55 : ({1, 2, 3, 4, 5} : Finset ℕ).powerset.card = 32 :=
  (Finset.card_powerset _).trans (by decide +kernel)
theorem p56 : (Finset.powersetCard 7 (Finset.range 9)).card = 36 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p57 : ∀ A B : Finset ℕ, A.card = 10 → B.card = 11 → (A ∩ B).card = 4 → (A ∪ B).card = 17 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p58 : ∀ A B : Finset ℕ, A.card = 8 → B.card = 12 → (A ∩ B).card = 4 → (A ∪ B).card = 16 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p59 : (Finset.powersetCard 2 (Finset.range 3)).card = 3 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p60 : ¬ (∀ s ∈ ([1, -1] : List ℤ), (-1 : ℤ) ^ (({0, 1, 2} : Finset (Fin 3)).card + 1) = s) :=
  by decide +kernel
theorem p61 : ∃ A B : Finset ℕ, A.card = 4 ∧ B.card = 9 ∧ (A ∩ B).card = 2 :=
  ⟨Finset.range 4, Finset.Ico 2 11, by decide +kernel⟩
theorem p62 : ∃ A B : Finset ℕ, A.card = 9 ∧ B.card = 6 ∧ (A ∩ B).card = 2 :=
  ⟨Finset.range 9, Finset.Ico 7 13, by decide +kernel⟩
theorem p63 : ∃ A B : Finset ℕ, A.card = 8 ∧ B.card = 11 ∧ (A ∩ B).card = 2 :=
  ⟨Finset.range 8, Finset.Ico 6 17, by decide +kernel⟩
theorem p64 : ((Finset.Icc 1 15).filter (fun x => 2 ∣ x ∨ 3 ∣ x)).card = 10 :=
  by decide +kernel
theorem p65 : transitiv (({(0, 0), (1, 1)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) :=
  (transitiv_coe _).2 (by decide +kernel)
theorem p66 : ((Finset.Icc 1 15).image (fun x => (Finset.Icc 1 15).filter (fun y => y % 2 = x % 2))).card = 2 :=
  by decide +kernel
theorem p67 : ((Finset.Icc 1 5 ×ˢ Finset.Icc 1 5).filter (fun p => (p.1 ∣ p.2))).card = 10 :=
  by decide +kernel
theorem p68 : ¬ (injektiv (![0, 2, 1, 0] : Fin 4 → Fin 3)) :=
  by decide +kernel
theorem p69 : ¬ (bijektiv (![0, 0, 0] : Fin 3 → Fin 4)) :=
  by decide +kernel
theorem p70 : ¬ (abzaehlbar (Set ℚ)) :=
  ueberabzaehlbare_mengen.2.2.2.2
theorem p71 : ¬ (komp (({(1000, 2), (1001, 3), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (1, 1006), (2, 1003), (2, 1005), (3, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1005), (1001, 1004), (1001, 1005), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p72 : ¬ (komp (({(1001, 4), (1002, 1), (1002, 2), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1004), (1, 1006), (2, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1001, 1004), (1002, 1004), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p73 : ¬ (komp (({(1000, 3), (1002, 2), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (0, 1005), (0, 1006), (3, 1005), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1002, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p74 : ¬ (komp (({(1000, 1), (1000, 2), (1001, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (1, 1005), (2, 1005), (3, 1003), (4, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1001, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p75 : ¬ (komp (({(1000, 1), (1000, 2), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (0, 1006), (1, 1003), (2, 1006), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p76 : ¬ (komp (({(1001, 1), (1001, 4), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (1, 1006), (3, 1004), (4, 1006), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1001, 1006), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p77 : (1000, 1003) ∈ komp (({(1000, 1), (1000, 3), (1001, 1), (1002, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1006), (3, 1003), (4, 1006), (5, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p78 : (komp (({(1000, 3), (1001, 2), (1001, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 1003), (2, 1004), (2, 1006), (3, 1006), (4, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 4 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p79 : (komp (({(1001, 4), (1002, 2), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (0, 1006), (2, 1004), (2, 1005), (4, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 3 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p80 : ¬ (((4 : ℤ) * (3 : ℤ) = (4 : ℤ) * (6 : ℤ))) :=
  by decide +kernel
theorem p81 : (({(4 : ℤ), (6 : ℤ)} : Finset ℤ) = {(6 : ℤ), (4 : ℤ)}) :=
  by decide +kernel
theorem p82 : ¬ (((4 : ℤ) * (5 : ℤ) = (4 : ℤ) * (7 : ℤ))) :=
  by decide +kernel
theorem p83 : ¬ (((3 : ℤ) + 2 * (6 : ℤ) = (2 : ℤ) + 2 * (7 : ℤ))) :=
  by decide +kernel
theorem p84 : ¬ ((({(3 : ℤ), (4 : ℤ)} : Finset ℤ) = {(3 : ℤ), (3 : ℤ)})) :=
  by decide +kernel
theorem p85 : ¬ (((5 : ℤ) + (5 : ℤ) = (4 : ℤ) + (5 : ℤ))) :=
  by decide +kernel
theorem p86 : ¬ (umkehr (({(1, 2), (1, 3), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (1, 3), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p87 : ¬ (umkehr (({(1, 4), (2, 3), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (2, 3), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p88 : umkehr (({(2, 1), (3, 1), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (1, 3), (2, 4), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p89 : ¬ (umkehr (({(1007, 1008), (1009, 1016), (1011, 1015)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1007, 1008), (1009, 1016), (1011, 1015)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p90 : ¬ (umkehr (({(2, 4), (3, 1), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p91 : ¬ ((1, 3) ∈ umkehr (({(1, 3), (1, 4), (2, 5), (5, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p92 : (4, 3) ∈ umkehr (({(2, 4), (2, 5), (3, 4), (5, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p93 : ¬ (komp (({(2, 2), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p94 : ¬ (komp (({(3, 3), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(3, 3), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(3, 3), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p95 : ¬ (komp (({(2, 2), (3, 1), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (3, 1), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (3, 1), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p96 : ¬ (komp (({(1, 3), (2, 2), (2, 3), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 3), (2, 2), (2, 3), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (2, 2), (2, 3), (3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p97 : ¬ (komp (({(1, 1), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (4, 3), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p98 : komp (({(1, 2), (1, 3), (3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 2), (1, 3), (3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p99 : (1001, 3) ∈ ({(1000, 1), (1000, 3), (1001, 3), (1001, 4)} : Finset (ℕ × ℕ)) ∧ (3, 1003) ∈ ({(1, 1003), (1, 1006), (3, 1003), (4, 1006)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p100 : ¬ ((1000, 2) ∈ ({(1000, 1), (1000, 4), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (2, 1006) ∈ ({(1, 1006), (2, 1003), (4, 1004), (5, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p101 : ¬ ((1000, 2) ∈ ({(1000, 1), (1000, 4), (1001, 3), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (2, 1003) ∈ ({(1, 1004), (4, 1003), (4, 1004), (5, 1005), (5, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p102 : (1002, 2) ∈ ({(1001, 2), (1001, 3), (1002, 2)} : Finset (ℕ × ℕ)) ∧ (2, 1006) ∈ ({(0, 1005), (2, 1006), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p103 : (1002, 1) ∈ ({(1002, 1), (1002, 2), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (1, 1004) ∈ ({(0, 1004), (0, 1005), (1, 1004), (3, 1003), (5, 1003)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p104 : ¬ ((-17 : ℤ) % 2 = 2) :=
  by decide +kernel
theorem p105 : ¬ ((-4 : ℤ) % 8 = 7) :=
  by decide +kernel
theorem p106 : (-20 : ℤ) % 2 = 0 :=
  by decide +kernel
theorem p107 : ¬ ((-16 : ℤ) % 5 = 0) :=
  by decide +kernel
theorem p108 : ¬ ((-8 : ℤ) % 5 = -3) :=
  by decide +kernel
theorem p109 : ¬ ((54 : ℤ) % 8 = 2) :=
  by decide +kernel
theorem p110 : klasse (kongruent 6) (-6) = klasse (kongruent 6) (12) :=
  (klassen_gleich _ _ _).2 (by decide +kernel)
theorem p111 : ¬ (klasse (kongruent 4) 5 = {y | ∃ i : ℤ, y = 2 + 4 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p112 : ¬ (klasse (kongruent 5) 7 = {y | ∃ i : ℤ, 1 ≤ i ∧ y = 2 * i}) :=
  klasse_vielfache_nicht (by decide) (by decide)
theorem p113 : klasse (kongruent 6) 6 = {y | ∃ i : ℤ, y = 0 + 6 * i} :=
  klasse_liste (by decide +kernel)
theorem p114 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(1, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(1, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ)))))).card = 3) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(1, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(1, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(1, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(1, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(1, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(1, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p115 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(1, 2), (1, 5), (2, 5), (3, 4)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(1, 2), (1, 5), (2, 5), (3, 4)} : Finset (ℕ × ℕ)))))).card = 3) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(1, 2), (1, 5), (2, 5), (3, 4)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(1, 2), (1, 5), (2, 5), (3, 4)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(1, 2), (1, 5), (2, 5), (3, 4)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(1, 2), (1, 5), (2, 5), (3, 4)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(1, 2), (1, 5), (2, 5), (3, 4)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(1, 2), (1, 5), (2, 5), (3, 4)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p116 : ¬ (surjektiv (![1, 1, 0, 1] : Fin 4 → Fin 4)) :=
  by decide +kernel
theorem p117 : ¬ ({x : ℕ | 1 ≤ x ∧ x < 7} = {x : ℕ | 1 ≤ x ∧ 7 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 7, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p118 : ¬ ({x : ℕ | 1 ≤ x ∧ x % 2 = 0} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 2, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p119 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 4, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p120 : ¬ (Aequivalent ((.impl (.var 0) (.neg (.var 0))) : Formel (Fin 2)) ((.var 0) : Formel (Fin 2))) :=
  by decide +kernel
theorem p121 : Aequivalent ((.oder (.und (.var 0) (.var 1)) (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.var 0) : Formel (Fin 2)) :=
  by decide +kernel
theorem p122 : (fun k : ℕ => k + 7) 15 = 22 :=
  by decide +kernel
theorem p123 : ¬ (Aequivalent (.neg (.impl (.var 0) (.var 1)) : Formel (Fin 2)) (.impl (.neg (.var 1)) (.neg (.var 0)))) :=
  by decide +kernel
theorem p124 : Nat.Prime (11 ^ 2 + 11 + 41) :=
  by norm_num
theorem p125 : Nat.Prime (25 ^ 2 + 25 + 41) :=
  by norm_num
theorem p126 : Nat.Prime (39 ^ 2 + 39 + 41) :=
  by norm_num
theorem p127 : Nat.Prime (53 ^ 2 + 53 + 41) :=
  by norm_num
theorem p128 : Nat.Prime (67 ^ 2 + 67 + 41) :=
  by norm_num
theorem p129 : ¬ Nat.Prime (81 ^ 2 + 81 + 41) :=
  by intro h; have := h.eq_one_or_self_of_dvd 41 (by norm_num); norm_num at this
theorem p130 : Nat.Prime (95 ^ 2 + 95 + 41) :=
  by norm_num
theorem p131 : ¬ (Nat.factorial 9 < 3 ^ 9) :=
  by decide
theorem p132 : ¬ (Nat.factorial 23 < 3 ^ 23) :=
  by decide
theorem p133 : ¬ (Nat.factorial 37 < 3 ^ 37) :=
  by decide
theorem p134 : ¬ (Nat.factorial 51 < 3 ^ 51) :=
  by decide
theorem p135 : ¬ (Nat.factorial 65 < 3 ^ 65) :=
  by decide
theorem p136 : ¬ (Nat.factorial 79 < 3 ^ 79) :=
  by decide
theorem p137 : ¬ (Nat.factorial 93 < 3 ^ 93) :=
  by decide
theorem p138 : (6 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p139 : (20 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p140 : (34 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p141 : (48 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p142 : (62 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p143 : (76 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p144 : (90 ^ 2 + 1) % 2 = 1 :=
  by decide
theorem p145 : ¬ Nat.Prime (2 ^ 3 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p146 : ¬ Nat.Prime (2 ^ 17 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p147 : ¬ Nat.Prime (2 ^ 31 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p148 : ¬ Nat.Prime (2 ^ 45 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p149 : ¬ Nat.Prime (2 ^ 59 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p150 : ¬ Nat.Prime (2 ^ 73 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p151 : ¬ Nat.Prime (2 ^ 87 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); norm_num at this
theorem p152 : Nat.Prime (0 ^ 2 - 0 + 11) :=
  by norm_num
theorem p153 : Nat.Prime (14 ^ 2 - 14 + 11) :=
  by norm_num
theorem p154 : ¬ Nat.Prime (28 ^ 2 - 28 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 13 (by norm_num); norm_num at this
theorem p155 : Nat.Prime (42 ^ 2 - 42 + 11) :=
  by norm_num
theorem p156 : ¬ Nat.Prime (56 ^ 2 - 56 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p157 : ¬ Nat.Prime (70 ^ 2 - 70 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 47 (by norm_num); norm_num at this
theorem p158 : Nat.Prime (84 ^ 2 - 84 + 11) :=
  by norm_num
theorem p159 : ¬ Nat.Prime (98 ^ 2 - 98 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 31 (by norm_num); norm_num at this
theorem p160 : (euklidZeile 312 264 2).2 = 24 :=
  by decide +kernel
theorem p161 : (euklidZeile 78 66 1).1 % (euklidZeile 78 66 1).2 = 6 :=
  by decide +kernel
theorem p162 : Nat.gcd 232 192 = 8 :=
  by decide +kernel
theorem p163 : Nat.gcd 168 120 = 24 :=
  by decide +kernel
theorem p164 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (3 : ℕ) = y} = (({1, 2} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p165 : {y : ℤ | ∃ n : ℤ, n ^ 3 % (4 : ℕ) = y} = (({0, 1, 3} : Finset ℤ) : Set ℤ) :=
  reste_gleich (by decide) (by decide +kernel)
theorem p166 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (4 : ℕ) = y} = (({1} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p167 : {y : ℤ | ∃ n : ℤ, n ^ 3 % (5 : ℕ) = y} = (({0, 1, 2, 3, 4} : Finset ℤ) : Set ℤ) :=
  reste_gleich (by decide) (by decide +kernel)
theorem p168 : ∀ n : ℤ, (3 : ℤ) ∣ n ^ 3 + 2 * n :=
  fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by
  push_cast
  generalize (n : ZMod 3) = x
  revert x; decide)
theorem p169 : ¬ SicherNachbarn 4 4 :=
  fun h => absurd (h ((Finset.range 4).image (fun i => 2 * i + 1)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem p170 : ¬ Sicher 2 2 2 :=
  sicher_nicht (fun x => ⟨x.1 % 2, Nat.mod_lt _ (by decide)⟩) (by decide +kernel)
theorem p171 : ¬ (∀ n ≥ 1, summe (fun i => 2 * i) n = (n * (n + 1) / 2) ^ 2) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p172 : ∀ n ≥ 1, (1 + summe (fun i => 2 ^ i) n) = 2 ^ (n + 1) - 1 :=
  fun n _ => by
  have h : ∀ m, 1 + summe (fun i => 2 ^ i) m = 2 ^ (m + 1) - 1 := by
    intro m; induction m with
    | zero => rfl
    | succ k ih =>
      show 1 + (summe (fun i => 2 ^ i) k + 2 ^ (k + 1)) = 2 ^ (k + 1 + 1) - 1
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [← add_assoc, ih, pow_succ 2 (k + 1)]; omega
  exact h n
theorem p173 : rekursion 3 2 (-1) 3 = 17 :=
  by decide +kernel
theorem p174 : rekursion 0 1 (0) 2 = 0 :=
  by decide +kernel
theorem p175 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 3, ∀ y ∈ Finset.Ico (0 : ℤ) 3, ∀ z ∈ Finset.Ico (0 : ℤ) 3, (fun a b : ℤ => (2 * a + b) % 3) ((fun a b : ℤ => (2 * a + b) % 3) x y) z = (fun a b : ℤ => (2 * a + b) % 3) x ((fun a b : ℤ => (2 * a + b) % 3) y z)) :=
  by decide +kernel
theorem p176 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 5, ∀ y ∈ Finset.Ico (0 : ℤ) 5, (fun a b : ℤ => (a - b) % 5) x y = (fun a b : ℤ => (a - b) % 5) y x) :=
  by decide +kernel
theorem p177 : 1 ∈ Finset.Ico (0 : ℤ) 9 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 9, (∀ x ∈ Finset.Ico (0 : ℤ) 9, (fun a b : ℤ => (a * b) % 9) x y = x ∧ (fun a b : ℤ => (a * b) % 9) y x = x) ↔ y = 1 :=
  by decide +kernel
theorem p178 : 4 ∈ Finset.Ico 1 13 ∧ ∀ y ∈ Finset.Ico 1 13, (mulMod 13 10 y = 1 ∧ mulMod 13 y 10 = 1) ↔ y = 4 :=
  by decide +kernel
theorem p179 : OrdnungAdd 14 3 14 :=
  by decide +kernel
theorem p180 : IstGruppe (Zn 3) (addMod 3) :=
  (zn_add_gruppe 3 (by decide)).toIstGruppe
theorem p181 : ¬ (IstKoerper (Zn 16) (addMod 16) (mulMod 16) 0) :=
  fun h => absurd ((zp_koerper_iff 16 (by decide)).1 h) (by norm_num)
theorem p182 : 0 ∈ Finset.range 11 ∧ ∀ y ∈ Finset.range 11, ((7 * y + 10) % 11 = 10) ↔ y = 0 :=
  by decide +kernel
theorem p183 : Nat.gcd 100 30 = 10 :=
  by decide +kernel
theorem p184 : Nat.gcd 70 100 = 10 :=
  by decide +kernel
theorem p185 : 2 ^ 3 % 7 = 1 :=
  by decide +kernel
theorem p186 : ¬ (IstGruppe ({-1, 0, 1} : Set ℤ) (· + ·)) :=
  fun h => absurd ((gruppe_iff _ _).1 h).1 (fun h => absurd (h 1 (by simp) 1 (by simp)) (by norm_num))
theorem p187 : ¬ HatInverse (Set.univ : Set ℚ) (· * ·) :=
  fun ⟨e, _, hn, hi⟩ => by
  have he := (hn 1 trivial).1
  obtain ⟨y, hy, h1, h2⟩ := hi 0 trivial
  try simp only at he h1
  simp only [mul_one, zero_mul] at he h1; rw [he] at h1; exact zero_ne_one h1
theorem p188 : ¬ HatInverse (Set.univ : Set (Set ℕ)) (· ∩ ·) :=
  fun ⟨e, _, hn, hi⟩ => by
  have he := (hn Set.univ trivial).1
  obtain ⟨y, hy, h1, h2⟩ := hi ∅ trivial
  try simp only at he h1
  simp only [Set.inter_univ, Set.empty_inter] at he h1
  rw [he] at h1
  have h3 : (1 : ℕ) ∈ (Set.univ : Set ℕ) := trivial
  rw [← h1] at h3; exact h3
theorem p189 : IstGruppe (Set.univ : Set ℤ) (fun a b => a + b + (-2)) :=
  stern_gruppe (-2)
theorem p190 : ∀ x : ℤ, (0 + x + (5) = -5 ∧ x + (0) + (5) = -5) ↔ x = -10 :=
  fun x => by omega
theorem p191 : (-1 : ℝ) + ((1 : ℝ) / 1) = 0 ∧ (2 : ℝ) * ((1 : ℝ) / 2) = 1 :=
  by norm_num
theorem p192 : ¬ ((4 : ℝ) + ((4 : ℝ) / 5) + 4 * ((4 : ℝ) / 5) = 0) :=
  by norm_num
theorem p193 : ¬ ((-1 : ℝ) + ((1 : ℝ) / 1) = 0 ∧ (5 : ℝ) * ((-5 : ℝ) / 1) = 1) :=
  by norm_num
theorem p194 : ¬ ((∀ x, (fun x y => (![![2, 0, 1], ![0, 1, 2], ![1, 2, 0]] : Fin 3 → Fin 3 → Fin 3) x y) 0 x = x ∧ (fun x y => (![![2, 0, 1], ![0, 1, 2], ![1, 2, 0]] : Fin 3 → Fin 3 → Fin 3) x y) x 0 = x)) :=
  by decide +kernel
theorem p195 : ¬ ((fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 1 2 = 0 ∧ (fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 2 1 = 0) :=
  by decide +kernel
theorem p196 : (fun x y => (![![2, 0, 3, 1], ![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 3, 0, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 0 3 = 1 ∧ (fun x y => (![![2, 0, 3, 1], ![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 3, 0, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 3 0 = 1 :=
  by decide +kernel
theorem p197 : ¬ ((∀ x, (fun x y => (![![1, 0, 3, 2], ![0, 1, 2, 3], ![3, 2, 0, 1], ![2, 3, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) 3 x = x ∧ (fun x y => (![![1, 0, 3, 2], ![0, 1, 2, 3], ![3, 2, 0, 1], ![2, 3, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) x 3 = x)) :=
  by decide +kernel
theorem p198 : ¬ (IstGruppe ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) (fun x y => (![![2, 0, 1], ![0, 1, 2], ![1, 2, 2]] : Fin 3 → Fin 3 → Fin 3) x y)) :=
  gruppe_nein (by decide +kernel)
theorem p199 : 2 ∈ ({2, 3} : Finset ℕ) :=
  by decide +kernel
theorem p200 : 3 ∈ ({3, 4} : Finset ℕ) :=
  by decide +kernel
theorem p201 : (gr 5 [(1, 3), (1, 4), (1, 5), (2, 4), (4, 5)] (by decide)).grad 2 = 1 :=
  by decide +kernel
theorem p202 : (gr 4 [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)] (by decide)).grad 4 = 2 :=
  by decide +kernel
theorem p203 : ¬ ((.inr ({{1, 2}, {1, 3}, {1, 5}, {2, 3}, {3, 4}, {3, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 2), (1, 3), (1, 5), (2, 3), (3, 4), (3, 5)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p204 : (.inl ({(1, 2), (2, 3), (3, 1), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 2), (2, 3), (3, 1), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p205 : (.inr ({{1, 2}, {1, 3}, {2, 4}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 3}, {2, 4}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p206 : ¬ ((.inl ({(1, 4), (3, 2), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 4), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p207 : (.inr ({{1, 2}, {1, 3}, {2, 3}, {3, 4}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 3}, {2, 3}, {3, 4}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p208 : (.inr ({{1, 3}, {1, 4}, {2, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 3}, {1, 4}, {2, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p209 : (gr 4 [(1, 2), (1, 4), (2, 4), (3, 4)] (by decide)).E = ({{1, 2}, {1, 4}, {2, 4}, {3, 4}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p210 : ¬ ((gr 5 [(1, 3), (1, 5), (2, 4), (3, 4), (3, 5), (4, 5)] (by decide)).E = ({{1, 3}, {1, 4}, {1, 5}, {2, 4}, {3, 4}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p211 : ¬ ((gr 4 [(1, 3), (2, 4), (3, 4)] (by decide)).E = ({{1, 2}, {1, 3}, {2, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p212 : ¬ ((gr 4 [(1, 4), (2, 3), (2, 4), (3, 4)] (by decide)).E = ({{1, 3}, {1, 4}, {2, 3}, {2, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p213 : (gr 4 [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)] (by decide)).E = ({{1, 2}, {1, 3}, {2, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p214 : ¬ (({1, 6} : Finset ℕ) ∈ (gr 6 [(1, 4), (2, 4), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).E) :=
  by decide +kernel
theorem p215 : (K 5).E.card = 10 :=
  (K_kanten 5 (by decide)).trans (by decide +kernel)
theorem p216 : (gr 5 [(1, 2), (1, 5), (2, 3), (3, 4), (4, 5)] (by decide)).E.card = 5 :=
  by decide +kernel
theorem p217 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([2, 2, 1, 1] : List ℕ) : Multiset ℕ) → G.E.card = 3 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([2, 2, 1, 1] : List ℕ).sum = 6 := by decide
  omega
theorem p218 : (gr 4 [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)] (by decide)).V.val.map (gr 4 [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)] (by decide)).grad = (([3, 3, 2, 2] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p219 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([3, 2, 2, 2, 1] : List ℕ) : Multiset ℕ) → G.E.card = 5 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([3, 2, 2, 2, 1] : List ℕ).sum = 10 := by decide
  omega
theorem p220 : ¬ (ZnSternFin 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p221 : 5 ∈ ZnSternFin 11 ∧ ∀ y ∈ ZnSternFin 11, (mulMod 11 9 y = 1) ↔ y = 5 :=
  by decide +kernel
theorem p222 : ((({5, 6, 7, 8} : Finset ℕ) ×ˢ ({5, 6, 7, 8} : Finset ℕ)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 = 1)).card = 5 :=
  by decide +kernel
theorem p223 : ¬ ((gr 4 [(1, 2), (1, 3), (1, 4), (3, 4)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 4 [(1, 2), (1, 3), (1, 4), (3, 4)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 4 [(1, 2), (1, 3), (1, 4), (3, 4)] (by decide)) := ⟨[2, 1, 4, 3, 1], 2, 1, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p224 : ¬ ((¬ (gr 7 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (5, 7), (6, 7)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 7 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (5, 7), (6, 7)] (by decide)))) :=
  by
  have t : ¬ (gr 7 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (5, 7), (6, 7)] (by decide)).Eulersch := eulertour_nein _ 3 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 7 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (5, 7), (6, 7)] (by decide)) := ⟨[6, 7, 3, 6, 4, 2, 7, 5, 3, 2, 5, 1, 3], 6, 3, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p225 : (HatOffenenEulerweg (gr 7 [(1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (6, 7)] (by decide)) ∧ ¬ (gr 7 [(1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (6, 7)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 7 [(1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (6, 7)] (by decide)).Eulersch := eulertour_nein _ 5 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 7 [(1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (6, 7)] (by decide)) := ⟨[6, 7, 4, 6, 5, 3, 4, 1, 7, 2, 3, 1, 2, 5], 6, 5, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p226 : ¬ ((gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : ¬ HatOffenenEulerweg (gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)] (by decide)) := offen_nein_drei _ 1 3 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  tauto
theorem p227 : ¬ ((gr 6 [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 6 [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 2 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 6 [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)) := ⟨[6, 5, 4, 6, 3, 5, 2, 4, 1, 3, 2], 6, 2, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p228 : ¬ (gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 5), (3, 5), (4, 5)] (by decide)).Bipartit :=
  bipartit_nein _ [1, 2, 3, 1] 1 ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
theorem p229 : (gr 4 [(1, 2), (2, 4), (3, 4)] (by decide)).Bipartit :=
  bipartit_ja (fun v => decide (v ∈ ({2, 3} : Finset ℕ))) (by decide +kernel)
theorem p230 : ∃ G : Graph ℕ, G.Baum ∧ G.V.card = 6 :=
  ⟨wegGraph 6, baum_ja _ (zusammen_ja _ 1 (by decide +kernel) (fun v => v - 1) (fun v => v) (by decide +kernel)) (by decide +kernel), by decide +kernel⟩
theorem p231 : (gr 5 [(1, 2), (1, 3), (1, 4), (1, 5)] (by decide)).E.card = 4 :=
  by decide +kernel
theorem p232 : ∀ A B C : Finset ℕ, (A).card = 12 → (B).card = 11 → (C).card = 12 → (A ∩ B).card = 5 → (A ∩ C).card = 5 → (B ∩ C).card = 5 → (A ∩ B ∩ C).card = 2 → (A ∪ B ∪ C).card = 22 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p233 : ∀ A B C : Finset ℕ, (A).card = 7 → (B).card = 11 → (C).card = 10 → (A ∩ B).card = 4 → (A ∩ C).card = 2 → (B ∩ C).card = 3 → (A ∩ B ∩ C).card = 1 → (A ∪ B ∪ C).card = 20 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p234 : ∀ A B C : Finset ℕ, (A).card = 12 → (B).card = 10 → (C).card = 11 → (A ∩ B ∩ C).card = 3 → (A ∪ B ∪ C).card = 21 → (A ∩ B).card = (A ∩ C).card → (A ∩ B).card = (B ∩ C).card → (A ∩ B).card = 5 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p235 : ∀ A B : Finset ℕ, (A).card = 13 → (B).card = 9 → (A ∪ B).card = 17 → (A ∩ B).card = 5 :=
  by
  intro A B h0 h1 h2
  have h := Finset.card_union_add_card_inter A B
  push_cast at *
  omega
theorem p236 : ∃ A B C : Finset ℕ, (A).card = 8 ∧ (B).card = 12 ∧ (C).card = 8 ∧ (A ∩ B).card = 5 ∧ (A ∩ C).card = 5 ∧ (B ∩ C).card = 5 ∧ (A ∩ B ∩ C).card = 3 ∧ (A ∪ B ∪ C).card = 16 :=
  ⟨({0, 7, 8, 9, 10, 13, 14, 15} : Finset ℕ), ({1, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14, 15} : Finset ℕ), ({6, 9, 10, 11, 12, 13, 14, 15} : Finset ℕ), by decide +kernel⟩
theorem p237 : ((2) : ℝ) ∈ Set.Ico ((2) : ℝ) ((7) : ℝ) :=
  by norm_num [Set.mem_Ico]
theorem p238 : ({1, 5} : Finset ℕ) ∩ ({4, 7} : Finset ℕ) = ∅ :=
  by decide +kernel
theorem p239 : ({1, 4, 6} : Finset ℕ) ∩ ({5, 8} : Finset ℕ) = ∅ :=
  by decide +kernel
theorem p240 : Fintype.card (Fin 4 × Fin 4) = 16 :=
  by simp
theorem p241 : ({(1, 2), (2, 1)} : Finset (ℕ × ℕ)) ⊆ ({(1, 1), (1, 2), (2, 1), (2, 2)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(1, 1), (1, 2), (2, 1), (2, 2)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(1, 1), (1, 2), (2, 1), (2, 2)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(1, 1), (1, 2), (2, 1), (2, 2)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(1, 1), (1, 2), (2, 1), (2, 2)} : Finset (ℕ × ℕ)).powerset, ({(1, 2), (2, 1)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(1, 1), (1, 2), (2, 1), (2, 2)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p242 : ¬ ((1, 2) ∈ ({(1, 1), (1, 3), (3, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p243 : ({(2, 1), (2, 4), (3, 1), (3, 4), (4, 1)} : Finset (ℕ × ℕ)).card = 5 :=
  by decide +kernel
theorem p244 : ∀ x : ℝ, 3 * x + (-5) = -2 ↔ x = 1 :=
  by intro x; constructor <;> intro h <;> linarith
theorem p245 : ¬ (∀ t : ℝ, (fun x : ℝ => (x + (1)) / 5) (5 * t + (1)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p246 : ∀ x : ℝ, 3 * x + (-1) = -10 ↔ x = -3 :=
  by intro x; constructor <;> intro h <;> linarith
theorem p247 : ∃ f : Fin 6 → Fin 6, ∀ c, (Finset.univ.filter (fun x => f x = c)).card < 2 :=
  ⟨fun i => ⟨i.1 % 6, Nat.mod_lt _ (by decide +kernel)⟩, by decide +kernel⟩
theorem p248 : ∀ f : Fin 5 → Fin 2, ∃ c, 3 ≤ (Finset.univ.filter (fun x => f x = c)).card :=
  fun f => by
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := 2) f (by simp)
  exact ⟨c, hc⟩
theorem p249 : ¬ ((fun n : ℕ => n ^ 2 ≥ n + 2) 1) :=
  by decide +kernel
theorem p250 : (([[0, 0, 1, 1], [0, 0, 1, 0], [1, 1, 0, 0], [1, 0, 0, 0]] : List (List ℕ)).map List.sum).sum = 2 * 3 :=
  by decide +kernel
theorem p251 : (([[0, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0]] : List (List ℕ)).getD 0 []).sum = 3 :=
  by decide +kernel
theorem p252 : (((Finset.Icc 1 5) ×ˢ (Finset.Icc 1 5)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 3), (2, 5), (3, 4), (3, 5), (4, 5)} : Finset (ℕ × ℕ)))).card = 5 :=
  by decide +kernel
theorem p253 : ¬ (∃ f : Fin 6 → Fin 2, ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 5), (1, 3), (2, 3), (3, 5), (4, 5)] : List (Fin 6 × Fin 6)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p254 : ¬ (∃ f : Fin 4 → Fin 2, ∀ e ∈ ([(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p255 : ¬ (∃ f : Fin 5 → Fin 3, ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] : List (Fin 5 × Fin 5)), f e.1 ≠ f e.2) :=
  by decide +kernel
theorem p256 : ¬ (∃ f : Fin 5 → Fin 5, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 1), (0, 3), (0, 4), (1, 0), (1, 3), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (4, 0), (4, 2)] : List (Fin 5 × Fin 5))) = decide ((f u, f v) ∈ ([(0, 2), (0, 4), (1, 2), (1, 4), (2, 0), (2, 1), (2, 4), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3)] : List (Fin 5 × Fin 5)))) :=
  by decide +kernel
theorem p257 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.impl (.neg (.var 1)) (.und (.var 1) (.var 0))) : Formel (Fin 2))) = [false, true, false, true] :=
  by decide +kernel
theorem p258 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.und (.oder (.var 0) (.var 0)) (.oder (.var 0) (.var 0))) (.var 1)) : Formel (Fin 2))) = [false, false, false, true] :=
  by decide +kernel
theorem p259 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.neg (.und (.aequiv (.var 0) (.neg (.var 1))) (.var 0))) : Formel (Fin 2))) = [true, true, false, true] :=
  by decide +kernel
theorem p260 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.oder (.neg (.var 0)) (.oder (.var 1) (.aequiv (.var 1) (.var 1)))) : Formel (Fin 2))) = [true, true, true, true] :=
  by decide +kernel
theorem p261 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c ≠ 1) ∧ (c ≠ 1 → c ≠ 2)) ↔ c = 1) :=
  by decide +kernel
theorem p262 : ∀ c : Fin 3, ((c ≠ 0 → c = 1) ∧ (c ≠ 2 → c ≠ 1)) ↔ c = 0 :=
  by decide +kernel
theorem p263 : ∀ c : Fin 3, ((c ≠ 1 → c ≠ 0) ∧ (c ≠ 2 → c ≠ 1)) ↔ c = 2 :=
  by decide +kernel
theorem p264 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c ≠ 1) ∧ (c ≠ 0 → c ≠ 2)) ↔ c = 1) :=
  by decide +kernel
theorem p265 : ∀ c : Fin 3, ((c ≠ 2 → c = 1) ∧ (c ≠ 1 → c ≠ 2)) ↔ c = 1 :=
  by decide +kernel
theorem p266 : ∀ c : Fin 3, ((c ≠ 0 → c = 1) ∧ (c ≠ 2 → c ≠ 0)) ↔ c = 1 :=
  by decide +kernel
theorem p267 : ∀ B : Fin 2 → Bool, wert B ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) = wert B ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p268 : ∀ B : Fin 3 → Bool, wert B ((.und (.oder (.var 0) (.var 1)) (.und (.var 0) (.var 2))) : Formel (Fin 3)) = wert B ((.und (.oder (.var 0) (.var 1)) (.und (.var 0) (.var 2))) : Formel (Fin 3)) :=
  by decide +kernel
theorem p269 : ((Finset.Icc 1 20).filter (fun x => ((4 ∣ x) ∧ (2 ∣ x)))).card = 5 :=
  by decide +kernel
theorem p270 : ((Finset.Icc 1 24).filter (fun x => ((4 ∣ x) ∧ (2 ∣ x)))).card = 6 :=
  by decide +kernel
theorem p271 : ((Finset.Icc 1 30).filter (fun x => ((3 ∣ x) ∧ (2 ∣ x)))).card = 5 :=
  by decide +kernel
theorem p272 : (Finset.powersetCard 5 (Finset.range 9)).card = 126 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p273 : ((Finset.Icc 1 15).filter (fun x => 5 ∣ x ∨ 2 ∣ x)).card = 9 :=
  by decide +kernel
theorem p274 : ((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => y % 4 = x % 4))).card = 4 :=
  by decide +kernel
theorem p275 : ((Finset.Icc 1 13).image (fun x => (Finset.Icc 1 13).filter (fun y => y % 5 = x % 5))).card = 5 :=
  by decide +kernel
theorem p276 : ((Finset.Icc 1 7 ×ˢ Finset.Icc 1 7).filter (fun p => (p.1 < p.2))).card = 21 :=
  by decide +kernel
theorem p277 : ¬ (Function.Surjective (fun x : ℤ => 2 * x)) :=
  fun h => by obtain ⟨x, hx⟩ := h 1; simp only at hx; omega
theorem p278 : ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → (a - b = a - b) :=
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
theorem p279 : ∀ a b c d e f : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ e → 1 ≤ f → (a - b = c - d) → (c - d = e - f) → (a - b = e - f) :=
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
theorem p280 : ¬ (klasse (kongruent 5) 6 = {y | ∃ i : ℤ, y = 2 + 5 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p281 : ¬ (klasse (kongruent 6) 8 = {y | ∃ i : ℤ, y = 1 + 6 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p282 : ¬ ({x : ℕ | 1 ≤ x ∧ x % 2 = 0} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 9, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p283 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ 1 < x ∧ z = 2 * x + 1} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 3, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p284 : ¬ (Aequivalent ((.neg (.und (.var 0) (.impl (.var 0) (.var 0)))) : Formel (Fin 2)) ((.var 0) : Formel (Fin 2))) :=
  by decide +kernel
theorem p285 : 2 ^ 8 > 8 ^ 2 :=
  by decide
theorem p286 : 2 ^ 22 > 22 ^ 2 :=
  by decide
theorem p287 : 2 ^ 36 > 36 ^ 2 :=
  by decide
theorem p288 : 2 ^ 50 > 50 ^ 2 :=
  by decide
theorem p289 : 2 ^ 64 > 64 ^ 2 :=
  by decide
theorem p290 : 2 ^ 78 > 78 ^ 2 :=
  by decide
theorem p291 : 2 ^ 92 > 92 ^ 2 :=
  by decide
theorem p292 : ¬ ∀ n : ℤ, 1 ≤ n → (8 : ℤ) ∣ n ^ 3 - n :=
  fun h => absurd (h 2 (by decide)) (by decide)
theorem p293 : ¬ ∀ n : ℤ, 1 ≤ n → (3 : ℤ) ∣ n * (n + 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p294 : Sicher 2 3 5 :=
  sicher_genug (by decide) (by decide)
theorem p295 : Sicher 4 3 9 :=
  sicher_genug (by decide) (by decide)
theorem p296 : rekursion 3 2 (1) 3 = 31 :=
  by decide +kernel
theorem p297 : rekursion 0 2 (-1) 2 = -3 :=
  by decide +kernel
theorem p298 : rekursion 2 1 (3) 2 = 8 :=
  by decide +kernel
theorem p299 : rekursion 1 2 (1) 3 = 15 :=
  by decide +kernel
theorem p300 : fibAb 2 3 4 = 13 :=
  by decide +kernel
theorem p301 : ∀ x ∈ Finset.Ico (0 : ℤ) 4, ∀ y ∈ Finset.Ico (0 : ℤ) 4, ∀ z ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => (a + b + 1) % 4) ((fun a b : ℤ => (a + b + 1) % 4) x y) z = (fun a b : ℤ => (a + b + 1) % 4) x ((fun a b : ℤ => (a + b + 1) % 4) y z) :=
  by decide +kernel
theorem p302 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 6, ∀ y ∈ Finset.Ico (0 : ℤ) 6, ∀ z ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (2 * a + b) % 6) ((fun a b : ℤ => (2 * a + b) % 6) x y) z = (fun a b : ℤ => (2 * a + b) % 6) x ((fun a b : ℤ => (2 * a + b) % 6) y z)) :=
  by decide +kernel
theorem p303 : 3 ∈ Finset.Ico (0 : ℤ) 5 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 5, (∀ x ∈ Finset.Ico (0 : ℤ) 5, (fun a b : ℤ => (a + b + 2) % 5) x y = x ∧ (fun a b : ℤ => (a + b + 2) % 5) y x = x) ↔ y = 3 :=
  by decide +kernel
theorem p304 : 4 ∈ Finset.Ico (0 : ℤ) 5 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 5, (∀ x ∈ Finset.Ico (0 : ℤ) 5, (fun a b : ℤ => (a + b + 1) % 5) x y = x ∧ (fun a b : ℤ => (a + b + 1) % 5) y x = x) ↔ y = 4 :=
  by decide +kernel
theorem p305 : 2 ∈ Finset.Ico (0 : ℤ) 5 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 5, (∀ x ∈ Finset.Ico (0 : ℤ) 5, (fun a b : ℤ => (a + b + 3) % 5) x y = x ∧ (fun a b : ℤ => (a + b + 3) % 5) y x = x) ↔ y = 2 :=
  by decide +kernel
theorem p306 : IstGruppe (Zn 8) (addMod 8) :=
  (zn_add_gruppe 8 (by decide)).toIstGruppe
theorem p307 : IstKoerper (Zn 2) (addMod 2) (mulMod 2) 0 :=
  (zp_koerper_iff 2 (by decide)).2 (by norm_num)
theorem p308 : 3 ^ 3 % 10 = 7 :=
  by decide +kernel
theorem p309 : 3 ^ 3 % 5 = 2 :=
  by decide +kernel
theorem p310 : (gr 8 [(1, 2), (1, 8), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)] (by decide)).Bipartit :=
  bipartit_ja (fun v => decide (v ∈ ({2, 8, 4, 6} : Finset ℕ))) (by decide +kernel)
theorem p311 : ¬ (ZnSternFin 14 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Finset ℕ)) :=
  by decide +kernel
theorem p312 : 5 ∈ ZnSternFin 7 ∧ ∀ y ∈ ZnSternFin 7, (mulMod 7 3 y = 1) ↔ y = 5 :=
  by decide +kernel
theorem p313 : ((({3, 4, 5, 6, 7} : Finset ℕ) ×ˢ ({3, 4, 5, 6, 7} : Finset ℕ)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 = 1)).card = 8 :=
  by decide +kernel
theorem p314 : ¬ (Aequivalent ((.impl (.und (.var 0) (.var 1)) (.neg (.var 2))) : Formel (Fin 3)) ((.impl (.oder (.var 0) (.var 1)) (.neg (.var 2))) : Formel (Fin 3))) :=
  by decide +kernel
theorem p315 : Aequivalent ((.impl (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.impl (.var 1) (.neg (.var 0))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p316 : ¬ (Aequivalent ((.impl (.und (.var 1) (.var 2)) (.var 0)) : Formel (Fin 3)) ((.impl (.var 0) (.und (.var 1) (.var 2))) : Formel (Fin 3))) :=
  by decide +kernel
theorem p317 : ¬ (Aequivalent ((.oder (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.oder (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p318 : ¬ (Aequivalent ((.oder (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.oder (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p319 : ¬ (Aequivalent ((.und (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) ((.aequiv (.neg (.var 1)) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p320 : ¬ (Aequivalent ((.oder (.var 1) (.var 0)) : Formel (Fin 2)) ((.impl (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p321 : Aequivalent ((.impl (.var 0) (.neg (.var 1))) : Formel (Fin 2)) ((.impl (.var 0) (.neg (.var 1))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p322 : ¬ (Aequivalent ((.aequiv (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2)) ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p323 : ¬ (Aequivalent ((.oder (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.und (.neg (.var 1)) (.var 0)) : Formel (Fin 2))) :=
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
