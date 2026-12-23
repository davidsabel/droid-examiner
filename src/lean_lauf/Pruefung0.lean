import PruefVorspann
set_option maxRecDepth 100000
set_option linter.all false
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel DiskreteStrukturen.Relationen DiskreteStrukturen.Beweise
open DiskreteStrukturen.Algebra DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph Pruef
theorem p0 : wert ![false, true] ((.oder (.oder (.var 0) (.neg (.var 1))) (.aequiv (.neg (.var 1)) (.neg (.var 0)))) : Formel (Fin 2)) = false :=
  by decide +kernel
theorem p1 : wert ![false, false] ((.oder (.oder (.var 0) (.neg (.var 0))) (.neg (.var 1))) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p2 : ∀ B : Fin 2 → Bool, wert B ((.aequiv (.oder (.var 1) (.var 1)) (.aequiv (.var 0) (.var 0))) : Formel (Fin 2)) = false ↔ B ∈ ({![false, false], ![true, false]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p3 : ∀ B : Fin 2 → Bool, wert B ((.und (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) = false ↔ B ∈ ({![false, false], ![true, false], ![true, true]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p4 : wert ![true, true] ((.und (.var 0) (.var 1)) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p5 : ¬ ((∀ x ∈ ({1, 2, 3, 7, 8} : Finset ℕ), (¬ (2 ∣ x)))) :=
  by decide +kernel
theorem p6 : (∀ x ∈ ({1, 2, 3, 4, 7} : Finset ℕ), (x ≠ 6)) :=
  by decide +kernel
theorem p7 : modelle ((.und (.aequiv (.var 2) (.var 1)) (.impl (.var 2) (.neg (.var 0)))) : Formel (Fin 3)) = 3 :=
  by decide +kernel
theorem p8 : modelle ((.oder (.aequiv (.var 1) (.var 2)) (.aequiv (.var 0) (.neg (.var 1)))) : Formel (Fin 3)) = 6 :=
  by decide +kernel
theorem p9 : ¬ (Aequivalent ((.neg (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.neg (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p10 : ¬ (Aequivalent ((.neg (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.impl (.oder (.var 0) (.neg (.var 0))) (.aequiv (.var 1) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p11 : ¬ (Aequivalent ((.neg (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.impl (.und (.var 1) (.var 0)) (.aequiv (.neg (.var 1)) (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p12 : Aequivalent ((.impl (.und (.var 0) (.var 1)) (.var 2)) : Formel (Fin 3)) ((.impl (.var 0) (.impl (.var 1) (.var 2))) : Formel (Fin 3)) :=
  by decide +kernel
theorem p13 : ¬ (Vollstaendig ∅ ∅ {jUnd, jOder, jImpl}) :=
  nicht_voll_wahr (by simp) (by simp) (by simp [jNicht, jUnd, jOder, jImpl, jAequiv, jNand, jNor, semNeg, semUnd, semOder, semImpl, semAequiv])
theorem p14 : ¬ (Aequivalent ((.und (.var 0) (.var 1)) : Formel (Fin 2)) ((.neg (.oder (.neg (.var 0)) (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p15 : ¬ (¬ Erfuellbar ((.impl (.und (.var 0) (.und (.var 0) (.var 1))) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p16 : Erfuellbar ((.und (.neg (.var 0)) (.und (.oder (.var 1) (.var 1)) (.impl (.var 0) (.neg (.var 1))))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.und (.neg (.var 0)) (.und (.oder (.var 1) (.var 1)) (.impl (.var 0) (.neg (.var 1))))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p17 : Tautologie ((.neg (.und (.aequiv (.neg (.var 0)) (.var 0)) (.neg (.var 1)))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p18 : ¬ (¬ Erfuellbar ((.oder (.und (.var 1) (.aequiv (.neg (.var 1)) (.var 0))) (.aequiv (.neg (.var 1)) (.neg (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p19 : ¬ (Erfuellbar ((.neg (.oder (.oder (.var 1) (.var 0)) (.neg (.var 1)))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.neg (.oder (.oder (.var 1) (.var 0)) (.neg (.var 1)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p20 : (∀ x ∈ ({1, 2, 3, 4, 5} : Finset ℕ), (∃ y ∈ ({1, 2, 3, 4, 5} : Finset ℕ), (2 ∣ (x + y)))) :=
  by decide +kernel
theorem p21 : ¬ ∀ P Q : Fin 2 → Bool, ((∀ x, (P x = true) ∧ (Q x = true)) ↔ ((∃ x, (P x = true)) ∨ (∃ x, (Q x = true)))) :=
  by decide +kernel
theorem p22 : ¬ ∀ P Q : Fin 2 → Bool, ((∃ x, (P x = true) ∨ (Q x = true)) ↔ ((∀ x, (P x = true)) ∨ (∀ x, (Q x = true)))) :=
  by decide +kernel
theorem p23 : ¬ ∀ P : Fin 2 → Fin 2 → Bool, ((¬ (∃ x, ∃ y, (P x y = true))) ↔ (∃ x, ∀ y, ¬ (P x y = true))) :=
  by decide +kernel
theorem p24 : ((Finset.Icc 1 30).filter (fun x => ((4 ∣ x) ∧ (2 ∣ x)))).card = 7 :=
  by decide +kernel
theorem p25 : ¬ ((.inr (∅ : Finset ℕ) : ℕ ⊕ Finset ℕ) ∈ ({.inl 2, .inl 3} : Finset (ℕ ⊕ Finset ℕ))) :=
  by decide +kernel
theorem p26 : ({.inr ({.inl 1, .inl 2} : Finset (ℕ ⊕ Finset ℕ)), .inr ({.inl 2, .inl 1} : Finset (ℕ ⊕ Finset ℕ))} : Finset (ℕ ⊕ Finset (ℕ ⊕ Finset ℕ))).card = 1 :=
  by first | decide +kernel | simp [Finset.pair_comm]
theorem p27 : ¬ (({4, 5} : Finset ℕ) ∩ ({5, 9} : Finset ℕ) = ({4} : Finset ℕ)) :=
  by decide +kernel
theorem p28 : ¬ (({1, 5, 6, 8, 9} : Finset ℕ) ∩ ({3, 5, 6, 8} : Finset ℕ) = ({1, 3, 5, 6, 8, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p29 : ¬ (({1, 2, 5, 7, 8} : Finset ℕ) ∪ ({1, 4, 6, 8, 9} : Finset ℕ) = ({4, 6, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p30 : ({3, 5, 7, 9} : Finset ℕ) \ ({5, 6, 7, 8, 9} : Finset ℕ) = ({3} : Finset ℕ) :=
  by decide +kernel
theorem p31 : ¬ (({4, 7, 8} : Finset ℕ) \ ({1, 2, 4, 5, 9} : Finset ℕ) = ({4} : Finset ℕ)) :=
  by decide +kernel
theorem p32 : ¬ (({1, 3, 7, 9} : Finset ℕ) ∪ ({1, 2, 4, 7, 9} : Finset ℕ) = ({2, 4} : Finset ℕ)) :=
  by decide +kernel
theorem p33 : ({5, 6, 7} : Finset ℕ) ∪ ({5, 6, 8, 9} : Finset ℕ) = ({5, 6, 7, 8, 9} : Finset ℕ) :=
  by decide +kernel
theorem p34 : 4 ∈ ({4, 8} : Finset ℕ) :=
  by decide +kernel
theorem p35 : 3 ∈ ({3, 6, 8} : Finset ℕ) :=
  by decide +kernel
theorem p36 : (((Finset.Icc 1 10) \ ({2, 4, 6, 8, 9} : Finset ℕ)) ∩ ({1, 4, 5, 6, 7, 9} : Finset ℕ)).card = 3 :=
  by decide +kernel
theorem p37 : ¬ ∀ A B C U : Finset ℕ, (U \ (A ∪ B)) = (U \ (A)) ∪ (U \ (B)) :=
  fun h => absurd (h (∅ : Finset ℕ) ({0} : Finset ℕ) (∅ : Finset ℕ) {0, 1, 2, 3, 4}) (by decide)
theorem p38 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (A = B ↔ (x ∈ A ∨ x ∈ B)) :=
  by decide +kernel
theorem p39 : (({5, 7} : Finset ℕ) ×ˢ ({4, 6, 7} : Finset ℕ) ×ˢ ({4, 6, 7} : Finset ℕ)).card = 18 :=
  by decide +kernel
theorem p40 : (({3, 4, 5, 9} : Finset ℕ) ×ˢ ({1, 4, 5} : Finset ℕ)).card = 12 :=
  by decide +kernel
theorem p41 : ¬ ((6, 198) ∈ ({2, 4} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ)) :=
  by decide +kernel
theorem p42 : (2, 199) ∈ ({2, 4} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ) :=
  by decide +kernel
theorem p43 : ¬ ((1, 197) ∈ ({3, 4} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ)) :=
  by decide +kernel
theorem p44 : (1, 198) ∈ ({1, 2} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ) :=
  by decide +kernel
theorem p45 : ¬ ((4, 197) ∈ ({4, 5} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p46 : (1, 197) ∈ ({1, 4} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ) :=
  by decide +kernel
theorem p47 : ∀ A B : Finset ℕ, A.card = 2 → B.card = 2 → (A ∩ B).card = 2 → (A ∪ B).powerset.card = 4 :=
  by intro A B ha hb hc; have h := sieb A B ha hb hc; rw [Finset.card_powerset, h]; norm_num
theorem p48 : ∃ A B : Finset ℕ, A.card = 3 ∧ B.card = 2 ∧ (A ∩ B).card = 1 :=
  ⟨Finset.range 3, Finset.Ico 2 4, by decide +kernel⟩
theorem p49 : ¬ (((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 1))) = ({0, 1, 3, 4, 5, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p50 : ¬ (((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 2))) = ({4} : Finset ℕ)) :=
  by decide +kernel
theorem p51 : ¬ (((Finset.range 4) \ (((Finset.range 4).filter (fun m => m.testBit 1)) \ ((Finset.range 4).filter (fun m => m.testBit 0)))) = ({1, 2, 3} : Finset ℕ)) :=
  by decide +kernel
theorem p52 : ¬ ((((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 0))) \ (((Finset.range 8).filter (fun m => m.testBit 1)) ∩ ((Finset.range 8).filter (fun m => m.testBit 2)))) = ({2, 3, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p53 : ¬ (((Finset.range 4) \ ((Finset.range 4).filter (fun m => m.testBit 0))) = ({0} : Finset ℕ)) :=
  by decide +kernel
theorem p54 : (((Finset.range 8).filter (fun m => m.testBit 2)) \ ((Finset.range 8).filter (fun m => m.testBit 1))) = ({4, 5} : Finset ℕ) :=
  by decide +kernel
theorem p55 : ({1} : Finset ℕ).powerset.card = 2 :=
  (Finset.card_powerset _).trans (by decide +kernel)
theorem p56 : (Finset.powersetCard 4 (Finset.range 6)).card = 15 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p57 : ∃ A B : Finset ℕ, A.card = 4 ∧ B.card = 8 ∧ (A ∩ B).card = 3 :=
  ⟨Finset.range 4, Finset.Ico 1 9, by decide +kernel⟩
theorem p58 : ∃ A B : Finset ℕ, A.card = 10 ∧ B.card = 10 ∧ (A ∩ B).card = 2 :=
  ⟨Finset.range 10, Finset.Ico 8 18, by decide +kernel⟩
theorem p59 : ∃ A B : Finset ℕ, A.card = 10 ∧ B.card = 6 ∧ (A ∩ B).card = 2 :=
  ⟨Finset.range 10, Finset.Ico 8 14, by decide +kernel⟩
theorem p60 : ¬ (∀ s ∈ ([1, -1] : List ℤ), (-1 : ℤ) ^ (({1, 3} : Finset (Fin 5)).card + 1) = s) :=
  by decide +kernel
theorem p61 : ∀ A B : Finset ℕ, A.card = 4 → B.card = 9 → (A ∩ B).card = 2 → (A ∪ B).card = 11 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p62 : ∀ A B : Finset ℕ, A.card = 9 → B.card = 6 → (A ∩ B).card = 2 → (A ∪ B).card = 13 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p63 : ∀ A B : Finset ℕ, A.card = 8 → B.card = 11 → (A ∩ B).card = 2 → (A ∪ B).card = 17 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p64 : ((Finset.Icc 1 20).filter (fun x => 5 ∣ x ∨ 3 ∣ x)).card = 9 :=
  by decide +kernel
theorem p65 : reflexiv (({(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) :=
  (reflexiv_coe _).2 (by decide +kernel)
theorem p66 : ((Finset.Icc 1 11).image (fun x => (Finset.Icc 1 11).filter (fun y => y % 5 = x % 5))).card = 5 :=
  by decide +kernel
theorem p67 : ((Finset.Icc 1 4 ×ˢ Finset.Icc 1 4).filter (fun p => (p.1 < p.2))).card = 6 :=
  by decide +kernel
theorem p68 : ¬ (injektiv (![2, 0, 2, 0] : Fin 4 → Fin 3)) :=
  by decide +kernel
theorem p69 : ¬ (injektiv (![3, 2, 1, 1] : Fin 4 → Fin 4)) :=
  by decide +kernel
theorem p70 : ¬ (abzaehlbar (Set ℤ)) :=
  ueberabzaehlbare_mengen.2.2.2.1
theorem p71 : komp (({(1000, 2), (1001, 3), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (1, 1006), (2, 1003), (2, 1005), (3, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1005), (1001, 1004), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p72 : komp (({(1000, 1), (1000, 4), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (1, 1006), (4, 1003), (4, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1006), (1002, 1003), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p73 : ¬ (komp (({(1000, 3), (1002, 2), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (0, 1005), (0, 1006), (3, 1005), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1005), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p74 : ¬ (komp (({(1000, 2), (1001, 2), (1002, 1), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1006), (2, 1003), (5, 1003), (5, 1004), (5, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1006), (1001, 1006), (1002, 1003), (1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p75 : ¬ (komp (({(1000, 1), (1000, 2), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (0, 1006), (1, 1003), (2, 1006), (5, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1005), (1000, 1006), (1002, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p76 : ¬ (komp (({(1000, 2), (1001, 1), (1001, 4), (1002, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (1, 1006), (3, 1004), (5, 1003), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1004), (1000, 1006), (1001, 1003), (1001, 1004), (1001, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p77 : ¬ ((1001, 1004) ∈ komp (({(1000, 1), (1002, 1), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (3, 1005), (5, 1003), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p78 : (komp (({(1000, 4), (1001, 1), (1002, 3), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1005), (3, 1005), (4, 1003), (4, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 5 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p79 : (komp (({(1000, 1), (1001, 4), (1002, 1), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (0, 1004), (0, 1006), (1, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 2 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p80 : ¬ (((4 : ℤ) * (3 : ℤ) = (4 : ℤ) * (1 : ℤ))) :=
  by decide +kernel
theorem p81 : ((5 : ℤ) * (4 : ℤ) = (4 : ℤ) * (5 : ℤ)) :=
  by decide +kernel
theorem p82 : ¬ (((4 : ℤ) * (5 : ℤ) = (2 : ℤ) * (4 : ℤ))) :=
  by decide +kernel
theorem p83 : ¬ (((3 : ℤ) + 2 * (6 : ℤ) = (5 : ℤ) + 2 * (7 : ℤ))) :=
  by decide +kernel
theorem p84 : (({(3 : ℤ), (4 : ℤ)} : Finset ℤ) = {(4 : ℤ), (3 : ℤ)}) :=
  by decide +kernel
theorem p85 : ((5 : ℤ) + (5 : ℤ) = (4 : ℤ) + (6 : ℤ)) :=
  by decide +kernel
theorem p86 : ¬ (umkehr (({(1, 2), (1, 3), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (1, 3), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p87 : umkehr (({(1, 4), (2, 3), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 4), (2, 4), (3, 2), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p88 : ¬ (umkehr (({(2, 1), (3, 1), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 2), (2, 4), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p89 : ¬ (umkehr (({(1007, 1008), (1009, 1016), (1011, 1015)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1008, 1007), (1015, 1011)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p90 : ¬ (umkehr (({(2, 4), (3, 1), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 4), (3, 1), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p91 : ¬ ((1, 5) ∈ umkehr (({(1, 3), (1, 5), (3, 5), (5, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p92 : (1, 5) ∈ umkehr (({(2, 3), (3, 1), (3, 4), (5, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p93 : ¬ (komp (({(2, 2), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (2, 4), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p94 : ¬ (komp (({(3, 3), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(3, 3), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (3, 1), (3, 3), (3, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p95 : ¬ (komp (({(2, 2), (3, 1), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (3, 1), (3, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p96 : ¬ (komp (({(1, 3), (2, 2), (2, 3), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 3), (2, 2), (2, 3), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (2, 2), (2, 3), (3, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p97 : ¬ (komp (({(1, 1), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (1, 4), (3, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p98 : ¬ (komp (({(1, 2), (1, 3), (3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 2), (1, 3), (3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(3, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p99 : ¬ ((1001, 1) ∈ ({(1000, 1), (1000, 3), (1001, 3), (1001, 4)} : Finset (ℕ × ℕ)) ∧ (1, 1003) ∈ ({(1, 1003), (1, 1006), (3, 1003), (4, 1006)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p100 : (1000, 1) ∈ ({(1000, 1), (1000, 4), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (1, 1006) ∈ ({(1, 1006), (2, 1003), (4, 1004), (5, 1006)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p101 : (1000, 4) ∈ ({(1000, 1), (1000, 4), (1001, 3), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (4, 1003) ∈ ({(1, 1004), (4, 1003), (4, 1004), (5, 1005), (5, 1006)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p102 : ¬ ((1002, 1) ∈ ({(1001, 2), (1001, 3), (1002, 2)} : Finset (ℕ × ℕ)) ∧ (1, 1006) ∈ ({(0, 1005), (2, 1006), (4, 1004), (5, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p103 : ¬ ((1002, 4) ∈ ({(1002, 1), (1002, 2), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (4, 1004) ∈ ({(0, 1004), (0, 1005), (1, 1004), (3, 1003), (5, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p104 : (-17 : ℤ) % 2 = 1 :=
  by decide +kernel
theorem p105 : ¬ ((-4 : ℤ) % 8 = 3) :=
  by decide +kernel
theorem p106 : ¬ ((-16 : ℤ) % 3 = 0) :=
  by decide +kernel
theorem p107 : (-16 : ℤ) % 5 = 4 :=
  by decide +kernel
theorem p108 : ¬ ((-8 : ℤ) % 5 = 6) :=
  by decide +kernel
theorem p109 : ¬ ((54 : ℤ) % 8 = 7) :=
  by decide +kernel
theorem p110 : klasse (kongruent 4) (13) = klasse (kongruent 4) (1) :=
  (klassen_gleich _ _ _).2 (by decide +kernel)
theorem p111 : klasse (kongruent 4) 5 = {y | ∃ i : ℤ, y = 1 + 4 * i} :=
  klasse_liste (by decide +kernel)
theorem p112 : klasse (kongruent 5) 7 = {y | ∃ i : ℤ, y = 2 + 5 * i} :=
  klasse_liste (by decide +kernel)
theorem p113 : ¬ (klasse (kongruent 6) 6 = {y | ∃ i : ℤ, y = 1 + 6 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p114 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(2, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(2, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ)))))).card = 3) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(2, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(2, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(2, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(2, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(2, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(2, 5), (3, 4), (3, 6), (4, 6)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p115 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(1, 3), (1, 4), (3, 4)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(1, 3), (1, 4), (3, 4)} : Finset (ℕ × ℕ)))))).card = 4) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(1, 3), (1, 4), (3, 4)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(1, 3), (1, 4), (3, 4)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(1, 3), (1, 4), (3, 4)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(1, 3), (1, 4), (3, 4)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(1, 3), (1, 4), (3, 4)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(1, 3), (1, 4), (3, 4)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p116 : ¬ (injektiv (![0, 0, 1, 0] : Fin 4 → Fin 4)) :=
  by decide +kernel
theorem p117 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ x < 7 ∧ z = 7 * x} = {x : ℕ | 1 ≤ x ∧ 7 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 49
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 343, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p118 : ¬ ({x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ y = 6 * x} = {x : ℕ | 1 ≤ x ∧ 6 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 6, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p119 : ¬ ({x : ℕ | 1 ≤ x ∧ x % 2 = 0} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 4, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p120 : ¬ (Aequivalent ((.oder (.var 0) (.und (.var 0) (.var 1))) : Formel (Fin 2)) ((.und (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p121 : ¬ (Aequivalent ((.oder (.und (.var 0) (.var 1)) (.und (.var 0) (.neg (.var 1)))) : Formel (Fin 2)) ((.neg (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p122 : (fun k : ℕ => k + 7) 22 = 29 :=
  by decide +kernel
theorem p123 : Aequivalent (.neg (.impl (.var 0) (.var 1)) : Formel (Fin 2)) (.und (.var 0) (.neg (.var 1))) :=
  by decide +kernel
theorem p124 : Nat.Prime (10 ^ 2 + 10 + 41) :=
  by norm_num
theorem p125 : Nat.Prime (24 ^ 2 + 24 + 41) :=
  by norm_num
theorem p126 : Nat.Prime (38 ^ 2 + 38 + 41) :=
  by norm_num
theorem p127 : Nat.Prime (52 ^ 2 + 52 + 41) :=
  by norm_num
theorem p128 : Nat.Prime (66 ^ 2 + 66 + 41) :=
  by norm_num
theorem p129 : Nat.Prime (80 ^ 2 + 80 + 41) :=
  by norm_num
theorem p130 : Nat.Prime (94 ^ 2 + 94 + 41) :=
  by norm_num
theorem p131 : ¬ (Nat.factorial 8 < 3 ^ 8) :=
  by decide
theorem p132 : ¬ (Nat.factorial 22 < 3 ^ 22) :=
  by decide
theorem p133 : ¬ (Nat.factorial 36 < 3 ^ 36) :=
  by decide
theorem p134 : ¬ (Nat.factorial 50 < 3 ^ 50) :=
  by decide
theorem p135 : ¬ (Nat.factorial 64 < 3 ^ 64) :=
  by decide
theorem p136 : ¬ (Nat.factorial 78 < 3 ^ 78) :=
  by decide
theorem p137 : ¬ (Nat.factorial 92 < 3 ^ 92) :=
  by decide
theorem p138 : ¬ ((5 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p139 : ¬ ((19 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p140 : ¬ ((33 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p141 : ¬ ((47 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p142 : ¬ ((61 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p143 : ¬ ((75 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p144 : ¬ ((89 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p145 : Nat.Prime (2 ^ 2 + 1) :=
  by norm_num
theorem p146 : Nat.Prime (2 ^ 16 + 1) :=
  by norm_num
theorem p147 : ¬ Nat.Prime (2 ^ 30 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p148 : ¬ Nat.Prime (2 ^ 44 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p149 : ¬ Nat.Prime (2 ^ 58 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p150 : ¬ Nat.Prime (2 ^ 72 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 97 (by norm_num); norm_num at this
theorem p151 : ¬ Nat.Prime (2 ^ 86 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p152 : 11 ∈ ({11, 12, 15, 20, 22, 23, 25, 27, 28, 32, 33, 34, 36, 37, 38, 41, 43, 44, 45, 47, 49, 50, 51, 54, 55, 56, 58, 60, 64, 65, 66, 67, 70, 71, 72, 73, 75, 77, 78, 80, 83, 87, 88, 89, 90, 91, 92, 93, 96, 98, 99} : Finset ℕ) :=
  by decide +kernel
theorem p153 : Nat.Prime (13 ^ 2 - 13 + 11) :=
  by norm_num
theorem p154 : ¬ Nat.Prime (27 ^ 2 - 27 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 23 (by norm_num); norm_num at this
theorem p155 : ¬ Nat.Prime (41 ^ 2 - 41 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 13 (by norm_num); norm_num at this
theorem p156 : ¬ Nat.Prime (55 ^ 2 - 55 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p157 : Nat.Prime (69 ^ 2 - 69 + 11) :=
  by norm_num
theorem p158 : ¬ Nat.Prime (83 ^ 2 - 83 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p159 : Nat.Prime (97 ^ 2 - 97 + 11) :=
  by norm_num
theorem p160 : (euklidZeile 22 15 1) = (15, 7) ∧ 15 / 7 = 2 ∧ 15 % 7 = 1 :=
  by decide +kernel
theorem p161 : (euklidZeile 126 91 0) = (126, 91) ∧ 126 / 91 = 1 ∧ 126 % 91 = 35 :=
  by decide +kernel
theorem p162 : (euklidZeile 161 28 2) = (21, 7) ∧ 21 / 7 = 3 ∧ 21 % 7 = 0 :=
  by decide +kernel
theorem p163 : Nat.gcd 60 16 = 4 :=
  by decide +kernel
theorem p164 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (3 : ℕ) = y} = (({2} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p165 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (4 : ℕ) = y} = (({0, 1, 2, 3} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p166 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (4 : ℕ) = y} = (({0, 3} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p167 : {y : ℤ | ∃ n : ℤ, n ^ 2 % (5 : ℕ) = y} = (({0, 1, 4} : Finset ℤ) : Set ℤ) :=
  reste_gleich (by decide) (by decide +kernel)
theorem p168 : ∀ n : ℤ, (2 : ℤ) ∣ n ^ 2 + n :=
  fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by
  push_cast
  generalize (n : ZMod 2) = x
  revert x; decide)
theorem p169 : SicherNachbarn 4 5 :=
  nachbarn_genug 4 5 (by decide)
theorem p170 : Sicher 2 2 3 :=
  sicher_genug (by decide) (by decide)
theorem p171 : ¬ (∀ n ≥ 1, summe (fun i => 2 * i) n = 2 ^ n - 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p172 : ¬ (∀ n ≥ 1, (1 + summe (fun i => 2 ^ i) n) = 2 ^ n - 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p173 : rekursion 0 2 (0) 2 = 0 :=
  by decide +kernel
theorem p174 : rekursion 0 1 (2) 2 = 4 :=
  by decide +kernel
theorem p175 : ∀ x ∈ Finset.Ico (0 : ℤ) 6, ∀ y ∈ Finset.Ico (0 : ℤ) 6, ∀ z ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (a + b + 1) % 6) ((fun a b : ℤ => (a + b + 1) % 6) x y) z = (fun a b : ℤ => (a + b + 1) % 6) x ((fun a b : ℤ => (a + b + 1) % 6) y z) :=
  by decide +kernel
theorem p176 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 5, ∀ y ∈ Finset.Ico (0 : ℤ) 5, (fun a b : ℤ => (2 * a + b) % 5) x y = (fun a b : ℤ => (2 * a + b) % 5) y x) :=
  by decide +kernel
theorem p177 : 5 ∈ Finset.Ico (0 : ℤ) 8 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 8, (∀ x ∈ Finset.Ico (0 : ℤ) 8, (fun a b : ℤ => (a + b + 3) % 8) x y = x ∧ (fun a b : ℤ => (a + b + 3) % 8) y x = x) ↔ y = 5 :=
  by decide +kernel
theorem p178 : 6 ∈ Finset.Ico 1 11 ∧ ∀ y ∈ Finset.Ico 1 11, (mulMod 11 2 y = 1 ∧ mulMod 11 y 2 = 1) ↔ y = 6 :=
  by decide +kernel
theorem p179 : OrdnungAdd 9 5 9 :=
  by decide +kernel
theorem p180 : IstGruppe (Zn 6) (addMod 6) :=
  (zn_add_gruppe 6 (by decide)).toIstGruppe
theorem p181 : IstKoerper (Zn 5) (addMod 5) (mulMod 5) 0 :=
  (zp_koerper_iff 5 (by decide)).2 (by norm_num)
theorem p182 : 2 ∈ Finset.range 7 ∧ ∀ y ∈ Finset.range 7, ((2 * y + 3) % 7 = 0) ↔ y = 2 :=
  by decide +kernel
theorem p183 : Nat.gcd 36 135 = 9 :=
  by decide +kernel
theorem p184 : Nat.gcd 140 20 = 20 :=
  by decide +kernel
theorem p185 : 3 ^ 4 % 11 = 4 :=
  by decide +kernel
theorem p186 : ¬ (IstGruppe (Set.univ : Set ℚ) (· * ·)) :=
  fun h => absurd ((gruppe_iff _ _).1 h).2.2 (fun ⟨e, _, hn, hi⟩ => by
  have he := (hn 1 trivial).1
  obtain ⟨y, hy, h1, h2⟩ := hi 0 trivial
  try simp only at he h1
  simp only [mul_one, zero_mul] at he h1; rw [he] at h1; exact zero_ne_one h1)
theorem p187 : HatInverse ({-1, 0, 1} : Set ℤ) (· + ·) :=
  ⟨0, by simp, fun x _ => ⟨zero_add x, add_zero x⟩, fun x hx => ⟨-x, by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *; omega, by simp, by simp⟩⟩
theorem p188 : Assoziativ (Set.univ : Set (Set ℕ)) (· ∩ ·) :=
  fun x _ y _ z _ => Set.inter_assoc x y z
theorem p189 : ∀ e : ℤ, (∀ a : ℤ, a + e + (5) = a ∧ e + a + (5) = a) ↔ e = -5 :=
  fun e => ⟨fun h => by have := (h 0).1; omega, fun h a => by omega⟩
theorem p190 : ∀ x : ℤ, (8 + x + (6) = -6 ∧ x + (8) + (6) = -6) ↔ x = -20 :=
  fun x => by omega
theorem p191 : ¬ ((-1 : ℝ) + ((1 : ℝ) / 1) = 0 ∧ (2 : ℝ) * ((-2 : ℝ) / 1) = 1) :=
  by norm_num
theorem p192 : ¬ ((2 : ℝ) + ((1 : ℝ) / 2) + 2 * ((1 : ℝ) / 2) = 0) :=
  by norm_num
theorem p193 : ¬ ((-1 : ℝ) + ((1 : ℝ) / -1) = 0 ∧ (5 : ℝ) * ((1 : ℝ) / 5) = 1) :=
  by norm_num
theorem p194 : ¬ ((∀ x, (fun x y => (![![1, 3, 0, 2], ![3, 2, 1, 0], ![0, 1, 2, 3], ![2, 0, 3, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 1 x = x ∧ (fun x y => (![![1, 3, 0, 2], ![3, 2, 1, 0], ![0, 1, 2, 3], ![2, 0, 3, 1]] : Fin 4 → Fin 4 → Fin 4) x y) x 1 = x)) :=
  by decide +kernel
theorem p195 : ¬ ((fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 1 0 = 0 ∧ (fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 0 1 = 0) :=
  by decide +kernel
theorem p196 : ¬ ((fun x y => (![![2, 0, 3, 1], ![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 3, 0, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 0 2 = 1 ∧ (fun x y => (![![2, 0, 3, 1], ![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 3, 0, 2]] : Fin 4 → Fin 4 → Fin 4) x y) 2 0 = 1) :=
  by decide +kernel
theorem p197 : ¬ ((fun x y => (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) x y) 1 0 = 0 ∧ (fun x y => (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) x y) 0 1 = 0) :=
  by decide +kernel
theorem p198 : ¬ ((fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 2 1 = 0 ∧ (fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] : Fin 4 → Fin 4 → Fin 4) x y) 1 2 = 0) :=
  by decide +kernel
theorem p199 : (gr 4 [(1, 3), (1, 4), (2, 4)] (by decide)).V.filter (fun v => (gr 4 [(1, 3), (1, 4), (2, 4)] (by decide)).grad v % 2 = 1) = ({2, 3} : Finset ℕ) :=
  by decide +kernel
theorem p200 : (gr 6 [(1, 3), (1, 5), (2, 3), (2, 6), (3, 6), (4, 6), (5, 6)] (by decide)).V.filter (fun v => (gr 6 [(1, 3), (1, 5), (2, 3), (2, 6), (3, 6), (4, 6), (5, 6)] (by decide)).grad v % 2 = 1) = ({3, 4} : Finset ℕ) :=
  by decide +kernel
theorem p201 : (gr 5 [(1, 2), (1, 5), (2, 3), (3, 5), (4, 5)] (by decide)).grad 1 = 2 :=
  by decide +kernel
theorem p202 : (gr 7 [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (3, 5), (4, 5)] (by decide)).grad 6 = 2 :=
  by decide +kernel
theorem p203 : ¬ ((.inr ({{1, 2}, {1, 3}, {1, 5}, {2, 3}, {3, 4}, {3, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 5}, {2, 3}, {2, 4}, {3, 4}, {3, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p204 : ¬ ((.inl ({(1, 2), (2, 3), (3, 1), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(2, 3), (3, 1), (3, 4), (4, 2)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p205 : ¬ ((.inr ({{1, 2}, {1, 3}, {2, 4}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 2), (1, 3), (2, 4), (4, 5)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p206 : ¬ ((.inl ({(1, 4), (3, 2), (3, 4)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 4), (3, 2), (4, 3)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p207 : ¬ ((.inr ({{1, 2}, {1, 3}, {2, 3}, {3, 4}, {4, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 3}, {1, 4}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p208 : ¬ ((.inr ({{1, 3}, {1, 4}, {2, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 3}, {1, 4}, {2, 3}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p209 : ¬ ((gr 4 [(1, 2), (1, 4), (2, 4), (3, 4)] (by decide)).E = ({{1, 4}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p210 : (gr 5 [(1, 3), (1, 5), (2, 4), (3, 4), (3, 5), (4, 5)] (by decide)).E = ({{1, 3}, {1, 5}, {2, 4}, {3, 4}, {3, 5}, {4, 5}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p211 : ¬ ((gr 4 [(1, 2), (1, 4), (3, 4)] (by decide)).E = ({{1, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p212 : (gr 4 [(1, 4), (2, 3), (2, 4), (3, 4)] (by decide)).E = ({{1, 4}, {2, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p213 : ¬ ((gr 4 [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 4}, {2, 3}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p214 : ({3, 4} : Finset ℕ) ∈ (gr 6 [(1, 2), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 6), (3, 4), (3, 6)] (by decide)).E :=
  by decide +kernel
theorem p215 : (K 6).E.card = 15 :=
  (K_kanten 6 (by decide)).trans (by decide +kernel)
theorem p216 : (gr 3 [(1, 2), (1, 3), (2, 3)] (by decide)).Eulersch :=
  ⟨[1, 3, 2, 1], 1, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem p217 : (gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 5), (3, 6)] (by decide)).V.val.map (gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 5), (3, 6)] (by decide)).grad = (([4, 2, 2, 2, 1, 1] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p218 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([3, 3, 2, 2] : List ℕ) : Multiset ℕ) → G.E.card = 5 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([3, 3, 2, 2] : List ℕ).sum = 10 := by decide
  omega
theorem p219 : (gr 5 [(1, 2), (1, 4), (1, 5), (2, 3), (2, 5)] (by decide)).V.val.map (gr 5 [(1, 2), (1, 4), (1, 5), (2, 3), (2, 5)] (by decide)).grad = (([3, 3, 2, 1, 1] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p220 : ZnSternFin 12 = ({1, 5, 7, 11} : Finset ℕ) :=
  by decide +kernel
theorem p221 : 3 ∈ ZnSternFin 7 ∧ ∀ y ∈ ZnSternFin 7, (mulMod 7 5 y = 1) ↔ y = 3 :=
  by decide +kernel
theorem p222 : ((({2, 3, 4, 5} : Finset ℕ) ×ˢ ({2, 3, 4, 5} : Finset ℕ)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 ≠ 1)).card = 1 :=
  by decide +kernel
theorem p223 : (gr 4 [(1, 2), (1, 3), (1, 4), (3, 4)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 1, 1] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 1, 1] : List ℕ).getD v 0) (by decide +kernel)
theorem p224 : ¬ ((gr 7 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (5, 7), (6, 7)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 7 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (5, 7), (6, 7)] (by decide)).Eulersch := eulertour_nein _ 3 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 7 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (5, 7), (6, 7)] (by decide)) := ⟨[6, 7, 3, 6, 4, 2, 7, 5, 3, 2, 5, 1, 3], 6, 3, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p225 : (gr 7 [(1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (6, 7)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 1, 1, 1, 2, 4, 1] : List ℕ).getD v 0) (fun v => ([0, 0, 1, 1, 1, 2, 2, 1] : List ℕ).getD v 0) (by decide +kernel)
theorem p226 : ¬ ((HatOffenenEulerweg (gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)] (by decide)) ∧ ¬ (gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)] (by decide)).Eulersch)) :=
  by
  have t : ¬ (gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : ¬ HatOffenenEulerweg (gr 5 [(1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)] (by decide)) := offen_nein_drei _ 1 3 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  tauto
theorem p227 : (gr 6 [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 3, 1, 1, 3, 3] : List ℕ).getD v 0) (fun v => ([0, 0, 2, 1, 1, 2, 2] : List ℕ).getD v 0) (by decide +kernel)
theorem p228 : ¬ (gr 7 [(1, 2), (1, 4), (1, 5), (1, 7), (2, 7), (3, 5), (4, 7), (5, 6)] (by decide)).Bipartit :=
  bipartit_nein _ [1, 2, 7, 1] 1 ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
theorem p229 : (gr 4 [(1, 4), (2, 3), (2, 4)] (by decide)).Bipartit :=
  bipartit_ja (fun v => decide (v ∈ ({4, 3} : Finset ℕ))) (by decide +kernel)
theorem p230 : ∀ G : Graph ℕ, G.Baum → G.V.card = 6 → G.E.card = 5 :=
  fun G h hn => by have := baum_kanten G h; omega
theorem p231 : (gr 5 [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)] (by decide)).E.card = 6 :=
  by decide +kernel
theorem p232 : ∃ A B C : Finset ℕ, (A).card = 7 ∧ (B).card = 8 ∧ (C).card = 6 ∧ (A ∩ B).card = 5 ∧ (A ∩ C).card = 2 ∧ (B ∩ C).card = 2 ∧ (A ∩ B ∩ C).card = 2 ∧ (A ∪ B ∪ C).card = 14 :=
  ⟨({0, 1, 9, 10, 11, 12, 13} : Finset ℕ), ({2, 3, 4, 9, 10, 11, 12, 13} : Finset ℕ), ({5, 6, 7, 8, 12, 13} : Finset ℕ), by decide +kernel⟩
theorem p233 : ∃ A B C : Finset ℕ, (A).card = 11 ∧ (B).card = 9 ∧ (C).card = 7 ∧ (A ∩ B).card = 3 ∧ (A ∩ C).card = 3 ∧ (B ∩ C).card = 3 ∧ (A ∩ B ∩ C).card = 0 ∧ (A ∪ B ∪ C).card = 18 :=
  ⟨({0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14} : Finset ℕ), ({5, 6, 7, 9, 10, 11, 15, 16, 17} : Finset ℕ), ({8, 12, 13, 14, 15, 16, 17} : Finset ℕ), by decide +kernel⟩
theorem p234 : ∃ A B C : Finset ℕ, (A).card = 11 ∧ (B).card = 11 ∧ (C).card = 11 ∧ (A ∩ B).card = 4 ∧ (A ∩ C).card = 4 ∧ (B ∩ C).card = 4 ∧ (A ∩ B ∩ C).card = 2 ∧ (A ∪ B ∪ C).card = 23 :=
  ⟨({0, 1, 2, 3, 4, 15, 16, 17, 18, 21, 22} : Finset ℕ), ({5, 6, 7, 8, 9, 15, 16, 19, 20, 21, 22} : Finset ℕ), ({10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22} : Finset ℕ), by decide +kernel⟩
theorem p235 : ∃ A B : Finset ℕ, A.card = 8 ∧ B.card = 7 ∧ (A ∩ B).card = 3 :=
  ⟨Finset.range 8, Finset.Ico 5 12, by decide +kernel⟩
theorem p236 : ∀ A B C : Finset ℕ, (A).card = 8 → (B).card = 12 → (C).card = 8 → (A ∩ B ∩ C).card = 3 → (A ∪ B ∪ C).card = 16 → (A ∩ B).card = (A ∩ C).card → (A ∩ B).card = (B ∩ C).card → (A ∩ B).card = 5 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p237 : ((-2) : ℝ) ∈ Set.Ioc ((-3) : ℝ) ((-1) : ℝ) :=
  by norm_num [Set.mem_Ioc]
theorem p238 : ¬ (((-1) : ℝ) ∈ Set.Ico ((0) : ℝ) ((3) : ℝ)) :=
  by norm_num [Set.mem_Ico]
theorem p239 : ¬ (({2, 4, 6, 9} : Finset ℕ) ∩ ({1, 2, 5, 7, 8} : Finset ℕ) = ∅) :=
  by decide +kernel
theorem p240 : Fintype.card (Fin 5 × Fin 4 × Fin 5) = 100 :=
  by simp
theorem p241 : (1, 4) ∈ ({(1, 2), (1, 3), (1, 4), (2, 3), (2, 4)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p242 : ({(1, 3), (3, 1), (4, 2)} : Finset (ℕ × ℕ)) ⊆ ({(1, 1), (1, 3), (3, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(1, 1), (1, 3), (3, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(1, 1), (1, 3), (3, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(1, 1), (1, 3), (3, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(1, 1), (1, 3), (3, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ)).powerset, ({(1, 3), (3, 1), (4, 2)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(1, 1), (1, 3), (3, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p243 : ({(2, 4), (3, 1), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) ⊆ ({(2, 1), (2, 4), (3, 1), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(2, 1), (2, 4), (3, 1), (3, 4), (4, 1)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(2, 1), (2, 4), (3, 1), (3, 4), (4, 1)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(2, 1), (2, 4), (3, 1), (3, 4), (4, 1)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(2, 1), (2, 4), (3, 1), (3, 4), (4, 1)} : Finset (ℕ × ℕ)).powerset, ({(2, 4), (3, 1), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(2, 1), (2, 4), (3, 1), (3, 4), (4, 1)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p244 : ¬ (∀ t : ℝ, (fun x : ℝ => (x + (-3)) / 2) (2 * t + (-3)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p245 : ¬ (∀ t : ℝ, (fun x : ℝ => 5 * x - (1)) (5 * t + (1)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p246 : ∀ x : ℝ, 4 * x + (-3) = -3 ↔ x = 0 :=
  by intro x; constructor <;> intro h <;> linarith
theorem p247 : ∀ f : Fin 7 → Fin 6, ∃ c, 2 ≤ (Finset.univ.filter (fun x => f x = c)).card :=
  fun f => by
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := 1) f (by simp)
  exact ⟨c, hc⟩
theorem p248 : ∃ f : Fin 17 → Fin 5, ∀ c, (Finset.univ.filter (fun x => f x = c)).card < 5 :=
  ⟨fun i => ⟨i.1 % 5, Nat.mod_lt _ (by decide +kernel)⟩, by decide +kernel⟩
theorem p249 : ∀ n ∈ Finset.Icc 2 40, n ^ 2 ≥ n + 2 :=
  by decide +kernel
theorem p250 : (([[0, 0, 1], [0, 0, 0], [1, 0, 0]] : List (List ℕ)).map List.sum).sum = 2 * 1 :=
  by decide +kernel
theorem p251 : (([[0, 0, 0], [0, 0, 1], [0, 1, 0]] : List (List ℕ)).map List.sum).sum = 2 * 1 :=
  by decide +kernel
theorem p252 : (((Finset.Icc 1 4) ×ˢ (Finset.Icc 1 4)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 3), (1, 4), (2, 4), (3, 4)} : Finset (ℕ × ℕ)))).card = 2 :=
  by decide +kernel
theorem p253 : ∃ f : Fin 6 → Fin 3, ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (0, 5), (1, 3), (2, 3), (3, 5), (4, 5)] : List (Fin 6 × Fin 6)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p254 : ∃ f : Fin 4 → Fin 3, ∀ e ∈ ([(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p255 : ∃ f : Fin 5 → Fin 4, ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] : List (Fin 5 × Fin 5)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p256 : ∃ f : Fin 4 → Fin 4, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2)] : List (Fin 4 × Fin 4))) = decide ((f u, f v) ∈ ([(0, 1), (0, 2), (0, 3), (1, 0), (1, 3), (2, 0), (2, 3), (3, 0), (3, 1), (3, 2)] : List (Fin 4 × Fin 4))) :=
  ⟨![1, 2, 0, 3], by decide +kernel⟩
theorem p257 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.var 1) (.var 0)) : Formel (Fin 2))) = [false, false, false, true] :=
  by decide +kernel
theorem p258 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.oder (.var 0) (.var 0)) (.oder (.var 0) (.var 0))) : Formel (Fin 2))) = [false, false, true, true] :=
  by decide +kernel
theorem p259 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.und (.aequiv (.var 0) (.neg (.var 1))) (.var 0)) : Formel (Fin 2))) = [false, false, true, false] :=
  by decide +kernel
theorem p260 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.oder (.var 1) (.aequiv (.var 1) (.var 1))) : Formel (Fin 2))) = [true, true, true, true] :=
  by decide +kernel
theorem p261 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c ≠ 1) ∧ (c ≠ 1 → c ≠ 2)) ↔ c = 2) :=
  by decide +kernel
theorem p262 : ¬ (∀ c : Fin 3, ((c ≠ 0 → c = 1) ∧ (c ≠ 2 → c ≠ 1)) ↔ c = 1) :=
  by decide +kernel
theorem p263 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c ≠ 0) ∧ (c ≠ 1 → c ≠ 2)) ↔ c = 0) :=
  by decide +kernel
theorem p264 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c ≠ 1) ∧ (c ≠ 0 → c ≠ 2)) ↔ c = 2) :=
  by decide +kernel
theorem p265 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c = 1) ∧ (c ≠ 1 → c ≠ 2)) ↔ c = 0) :=
  by decide +kernel
theorem p266 : ∀ c : Fin 3, ((c ≠ 1 → c = 2) ∧ (c ≠ 2 → c ≠ 1)) ↔ c = 2 :=
  by decide +kernel
theorem p267 : ∀ B : Fin 2 → Bool, wert B ((.und (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) = wert B ((.und (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p268 : ∀ B : Fin 3 → Bool, wert B ((.oder (.und (.neg (.var 0)) (.neg (.var 1))) (.var 2)) : Formel (Fin 3)) = wert B ((.oder (.und (.neg (.var 0)) (.neg (.var 1))) (.var 2)) : Formel (Fin 3)) :=
  by decide +kernel
theorem p269 : ((Finset.Icc 1 20).filter (fun x => (¬ (2 ∣ x)))).card = 10 :=
  by decide +kernel
theorem p270 : ((Finset.Icc 1 36).filter (fun x => (¬ (3 ∣ x)))).card = 24 :=
  by decide +kernel
theorem p271 : ((Finset.Icc 1 24).filter (fun x => (4 ∣ x))).card = 6 :=
  by decide +kernel
theorem p272 : (Finset.powersetCard 2 (Finset.range 9)).card = 36 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p273 : ((Finset.Icc 1 30).filter (fun x => 5 ∣ x ∨ 3 ∣ x)).card = 14 :=
  by decide +kernel
theorem p274 : ((Finset.Icc 1 9).image (fun x => (Finset.Icc 1 9).filter (fun y => y % 2 = x % 2))).card = 2 :=
  by decide +kernel
theorem p275 : ((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => y % 2 = x % 2))).card = 2 :=
  by decide +kernel
theorem p276 : ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter (fun p => (p.1 ≤ p.2))).card = 21 :=
  by decide +kernel
theorem p277 : Function.Surjective (fun x : ℤ => x + 1) :=
  fun y => ⟨y - 1, by simp only; ring⟩
theorem p278 : ¬ (∀ a b c d : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → (a < c) → (c < a)) :=
  fun h => absurd (h 1 1 2 1 (by decide) (by decide) (by decide) (by decide)) (by decide)
theorem p279 : ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → (a ≤ a ∧ b ≤ b) :=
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
theorem p280 : ¬ (klasse (kongruent 5) 6 = {y | ∃ i : ℤ, y = 0 + 5 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p281 : klasse (kongruent 6) 8 = {y | ∃ i : ℤ, y = 2 + 6 * i} :=
  klasse_liste (by decide +kernel)
theorem p282 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | x % 2 = 1}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 9, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p283 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ x < 5 ∧ z = 5 * x} = {x : ℕ | 1 ≤ x ∧ 5 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 25
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 125, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p284 : Aequivalent ((.neg (.und (.var 0) (.impl (.var 0) (.var 0)))) : Formel (Fin 2)) ((.neg (.var 0)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p285 : 2 ^ 7 > 7 ^ 2 :=
  by decide
theorem p286 : 2 ^ 21 > 21 ^ 2 :=
  by decide
theorem p287 : 2 ^ 35 > 35 ^ 2 :=
  by decide
theorem p288 : 2 ^ 49 > 49 ^ 2 :=
  by decide
theorem p289 : 2 ^ 63 > 63 ^ 2 :=
  by decide
theorem p290 : 2 ^ 77 > 77 ^ 2 :=
  by decide
theorem p291 : 2 ^ 91 > 91 ^ 2 :=
  by decide
theorem p292 : ∀ n : ℤ, (3 : ℤ) ∣ n * (n + 1) * (n + 2) :=
  fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by
  push_cast
  generalize (n : ZMod 3) = x
  revert x; decide)
theorem p293 : ¬ ∀ n : ℤ, 1 ≤ n → (12 : ℤ) ∣ n ^ 2 + n :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p294 : ¬ Sicher 5 4 15 :=
  sicher_nicht (fun x => ⟨x.1 % 5, Nat.mod_lt _ (by decide)⟩) (by decide +kernel)
theorem p295 : ¬ SicherNachbarn 7 7 :=
  fun h => absurd (h ((Finset.range 7).image (fun i => 2 * i + 1)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem p296 : rekursion 3 2 (-1) 2 = 9 :=
  by decide +kernel
theorem p297 : rekursion 1 2 (3) 3 = 29 :=
  by decide +kernel
theorem p298 : rekursion 3 1 (-1) 2 = 1 :=
  by decide +kernel
theorem p299 : rekursion 2 2 (1) 2 = 11 :=
  by decide +kernel
theorem p300 : fibAb 2 2 4 = 10 :=
  by decide +kernel
theorem p301 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 4, ∀ y ∈ Finset.Ico (0 : ℤ) 4, (fun a b : ℤ => (a - b) % 4) x y = (fun a b : ℤ => (a - b) % 4) y x) :=
  by decide +kernel
theorem p302 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 6, ∀ y ∈ Finset.Ico (0 : ℤ) 6, ∀ z ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (a - b) % 6) ((fun a b : ℤ => (a - b) % 6) x y) z = (fun a b : ℤ => (a - b) % 6) x ((fun a b : ℤ => (a - b) % 6) y z)) :=
  by decide +kernel
theorem p303 : 3 ∈ Finset.Ico (0 : ℤ) 9 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 9, (∀ x ∈ Finset.Ico (0 : ℤ) 9, (fun a b : ℤ => (a + b + 6) % 9) x y = x ∧ (fun a b : ℤ => (a + b + 6) % 9) y x = x) ↔ y = 3 :=
  by decide +kernel
theorem p304 : 1 ∈ Finset.Ico (0 : ℤ) 9 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 9, (∀ x ∈ Finset.Ico (0 : ℤ) 9, (fun a b : ℤ => (a + b + 8) % 9) x y = x ∧ (fun a b : ℤ => (a + b + 8) % 9) y x = x) ↔ y = 1 :=
  by decide +kernel
theorem p305 : 1 ∈ Finset.Ico (0 : ℤ) 8 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 8, (∀ x ∈ Finset.Ico (0 : ℤ) 8, (fun a b : ℤ => (a + b + 7) % 8) x y = x ∧ (fun a b : ℤ => (a + b + 7) % 8) y x = x) ↔ y = 1 :=
  by decide +kernel
theorem p306 : ¬ (IstGruppe (Zn 15) (mulMod 15)) :=
  zn_mal_nicht (by decide)
theorem p307 : ¬ (IstGruppe (Zn 8 \ {0}) (mulMod 8)) :=
  zn_ohne_null_nicht (a := 2) (b := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem p308 : 2 ^ 4 % 7 = 2 :=
  by decide +kernel
theorem p309 : 4 ^ 2 % 5 = 1 :=
  by decide +kernel
theorem p310 : ∀ v ∈ (gr 3 [(1, 2), (1, 3), (2, 3)] (by decide)).V, (gr 3 [(1, 2), (1, 3), (2, 3)] (by decide)).grad v = 2 :=
  by decide +kernel
theorem p311 : ZnSternFin 14 = ({1, 3, 5, 9, 11, 13} : Finset ℕ) :=
  by decide +kernel
theorem p312 : 3 ∈ ZnSternFin 11 ∧ ∀ y ∈ ZnSternFin 11, (mulMod 11 4 y = 1) ↔ y = 3 :=
  by decide +kernel
theorem p313 : ((({4, 5, 6, 7, 8} : Finset ℕ) ×ˢ ({4, 5, 6, 7, 8} : Finset ℕ)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 ≠ 1)).card = 3 :=
  by decide +kernel
theorem p314 : ¬ (Aequivalent ((.aequiv (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.aequiv (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p315 : ¬ (Aequivalent ((.impl (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.und (.var 1) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p316 : Aequivalent ((.impl (.und (.var 1) (.var 2)) (.var 0)) : Formel (Fin 3)) ((.impl (.und (.var 1) (.var 2)) (.var 0)) : Formel (Fin 3)) :=
  by decide +kernel
theorem p317 : ¬ (Aequivalent ((.und (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2)) ((.und (.var 0) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p318 : ¬ (Aequivalent ((.oder (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.und (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p319 : Aequivalent ((.aequiv (.und (.var 0) (.var 2)) (.neg (.var 1))) : Formel (Fin 3)) ((.aequiv (.und (.var 0) (.var 2)) (.neg (.var 1))) : Formel (Fin 3)) :=
  by decide +kernel
theorem p320 : ¬ (Aequivalent ((.oder (.var 1) (.var 0)) : Formel (Fin 2)) ((.und (.var 1) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p321 : ¬ (Aequivalent ((.impl (.var 0) (.neg (.var 1))) : Formel (Fin 2)) ((.impl (.neg (.var 0)) (.neg (.var 1))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p322 : ¬ (Aequivalent ((.aequiv (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2)) ((.und (.var 1) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p323 : ¬ (Aequivalent ((.oder (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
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
