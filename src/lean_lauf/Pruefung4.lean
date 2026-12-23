import PruefVorspann
set_option maxRecDepth 100000
set_option linter.all false
open DiskreteStrukturen.Logik DiskreteStrukturen.Logik.Formel DiskreteStrukturen.Relationen DiskreteStrukturen.Beweise
open DiskreteStrukturen.Algebra DiskreteStrukturen.Graphen DiskreteStrukturen.Graphen.Graph Pruef
theorem p0 : wert ![true, true] ((.oder (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) = true :=
  by decide +kernel
theorem p1 : wert ![true, false, true] ((.oder (.oder (.var 2) (.var 0)) (.und (.var 1) (.var 1))) : Formel (Fin 3)) = true :=
  by decide +kernel
theorem p2 : (![false, false] : Fin 2 → Bool) ∈ ({![false, false], ![false, true], ![true, false]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p3 : ∀ B : Fin 2 → Bool, wert B ((.und (.impl (.var 0) (.var 0)) (.var 1)) : Formel (Fin 2)) = false ↔ B ∈ ({![false, false], ![true, false]} : Finset (Fin 2 → Bool)) :=
  by decide +kernel
theorem p4 : wert ![false] ((.neg (.var 0)) : Formel (Fin 1)) = true :=
  by decide +kernel
theorem p5 : (∃ x ∈ ({1, 2, 7, 9} : Finset ℕ), (¬ (2 ∣ x))) :=
  by decide +kernel
theorem p6 : Fintype.card (Belegung (Fin 4)) = 16 :=
  (Fintype.card_fun).trans (by decide +kernel)
theorem p7 : modelle ((.und (.und (.neg (.var 0)) (.var 2)) (.und (.neg (.var 0)) (.neg (.var 1)))) : Formel (Fin 3)) = 1 :=
  by decide +kernel
theorem p8 : ¬ (Aequivalent ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.var 1) : Formel (Fin 2))) :=
  by decide +kernel
theorem p9 : ¬ (Aequivalent ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.var 0) : Formel (Fin 2))) :=
  by decide +kernel
theorem p10 : ¬ (Aequivalent ((.neg (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.und (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p11 : ¬ (Aequivalent ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.und (.oder (.neg (.var 1)) (.var 0)) (.oder (.var 0) (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p12 : ¬ (Vollstaendig ∅ ∅ {jUnd, jOder, jAequiv}) :=
  nicht_voll_wahr (by simp) (by simp) (by simp [jNicht, jUnd, jOder, jImpl, jAequiv, jNand, jNor, semNeg, semUnd, semOder, semImpl, semAequiv])
theorem p13 : Vollstaendig ∅ ∅ {jNand} :=
  voll_nand
theorem p14 : ¬ (Aequivalent ((.impl (.var 0) (.var 1)) : Formel (Fin 2)) ((.und (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p15 : ¬ (Tautologie ((.oder (.var 1) (.oder (.und (.neg (.var 1)) (.var 0)) (.und (.var 1) (.var 0)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p16 : ¬ (¬ Erfuellbar ((.aequiv (.und (.impl (.neg (.var 0)) (.var 0)) (.aequiv (.var 1) (.var 1))) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p17 : ¬ (Erfuellbar ((.oder (.oder (.var 1) (.impl (.var 0) (.var 1))) (.und (.var 0) (.impl (.neg (.var 0)) (.neg (.var 1))))) : Formel (Fin 2)) ∧ ¬ Tautologie ((.oder (.oder (.var 1) (.impl (.var 0) (.var 1))) (.und (.var 0) (.impl (.neg (.var 0)) (.neg (.var 1))))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p18 : ¬ (Tautologie ((.und (.und (.neg (.var 0)) (.var 0)) (.oder (.aequiv (.var 1) (.var 1)) (.neg (.var 0)))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p19 : Tautologie ((.impl (.und (.impl (.var 0) (.var 1)) (.impl (.var 1) (.var 2))) (.impl (.var 0) (.var 2))) : Formel (Fin 3)) :=
  by decide +kernel
theorem p20 : ¬ ((∃ x ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ((x * x) = 5))) :=
  by decide +kernel
theorem p21 : ((∃ x ≥ 1, (2 ∣ x)) ∧ (∃ x ≥ 1, (¬ 2 ∣ x))) :=
  ⟨⟨2, by decide, by decide⟩, ⟨1, by decide, by decide⟩⟩
theorem p22 : ¬ ∀ P : Fin 2 → Fin 2 → Bool, ((¬ (∀ x, ∃ y, (P x y = true))) ↔ (∀ x, ∀ y, ¬ (P x y = true))) :=
  by decide +kernel
theorem p23 : ∀ (α : Type) (P : α → α → Prop), ((¬ (∀ x, ∀ y, P x y)) ↔ (∃ x, ∃ y, ¬ P x y)) :=
  fun α P => by simp only [not_forall, not_exists]
theorem p24 : ((Finset.Icc 1 20).filter (fun x => (¬ (3 ∣ x)))).card = 14 :=
  by decide +kernel
theorem p25 : ({1, 4, 6, 9} : Finset ℕ) ⊆ ({1, 4, 6, 9} : Finset ℕ) :=
  by decide +kernel
theorem p26 : (∅ : Finset (ℕ ⊕ Finset (ℕ ⊕ Finset ℕ))).card = 0 :=
  by first | decide +kernel | simp [Finset.pair_comm]
theorem p27 : ¬ (({1, 3, 6, 8, 9} : Finset ℕ) ∪ ({3, 4, 5, 6, 9} : Finset ℕ) = ({4, 5} : Finset ℕ)) :=
  by decide +kernel
theorem p28 : ({1, 2, 4, 7, 8} : Finset ℕ) ∩ ({3, 4, 6, 9} : Finset ℕ) = ({4} : Finset ℕ) :=
  by decide +kernel
theorem p29 : ¬ (({3, 6} : Finset ℕ) ∩ ({1, 3, 4, 7, 8} : Finset ℕ) = ({6} : Finset ℕ)) :=
  by decide +kernel
theorem p30 : ({2, 5, 6, 7, 8} : Finset ℕ) ∪ ({2, 5, 6, 8, 9} : Finset ℕ) = ({2, 5, 6, 7, 8, 9} : Finset ℕ) :=
  by decide +kernel
theorem p31 : ¬ (({4, 7, 9} : Finset ℕ) ∪ ({5, 7, 8} : Finset ℕ) = ({4, 9} : Finset ℕ)) :=
  by decide +kernel
theorem p32 : ({1, 3, 4, 6, 8} : Finset ℕ) ∩ ({1, 2, 7} : Finset ℕ) = ({1} : Finset ℕ) :=
  by decide +kernel
theorem p33 : ({2, 4, 7, 9} : Finset ℕ) \ ({2, 5, 7, 8} : Finset ℕ) = ({4, 9} : Finset ℕ) :=
  by decide +kernel
theorem p34 : 6 ∈ ({6, 7, 9} : Finset ℕ) :=
  by decide +kernel
theorem p35 : ((({2, 3, 4, 6, 8} : Finset ℕ) ∩ ({1, 2, 5, 6, 9} : Finset ℕ)) ∪ ({3, 4, 6, 7, 8} : Finset ℕ)).card = 6 :=
  by decide +kernel
theorem p36 : ((({1, 3, 4, 5, 6, 8} : Finset ℕ) ∪ ({2, 7, 9} : Finset ℕ)) ∩ ({1, 4, 5, 6, 9} : Finset ℕ)).card = 5 :=
  by decide +kernel
theorem p37 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (A ⊆ B ↔ (∀ y, y ∈ A ↔ y ∈ B)) :=
  by decide +kernel
theorem p38 : ¬ ∀ (A B : Finset (Fin 2)) (x : Fin 2), (x ∈ A ∩ B ↔ (∀ y, y ∈ A → y ∈ B)) :=
  by decide +kernel
theorem p39 : (({1, 2, 3} : Finset ℕ) ×ˢ ({4, 6, 7} : Finset ℕ)).card = 9 :=
  by decide +kernel
theorem p40 : (({4, 7, 8} : Finset ℕ) ×ˢ ({5, 6, 8} : Finset ℕ)).card = 9 :=
  by decide +kernel
theorem p41 : ¬ ((1, 200) ∈ ({1, 3} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ)) :=
  by decide +kernel
theorem p42 : ¬ ((1, 198) ∈ ({1, 2} : Finset ℕ) ×ˢ ({199, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p43 : ¬ ((2, 200) ∈ ({3, 4} : Finset ℕ) ×ˢ ({197, 200} : Finset ℕ)) :=
  by decide +kernel
theorem p44 : (5, 198) ∈ ({4, 5} : Finset ℕ) ×ˢ ({197, 198} : Finset ℕ) :=
  by decide +kernel
theorem p45 : ¬ ((6, 199) ∈ ({3, 4} : Finset ℕ) ×ˢ ({198, 199} : Finset ℕ)) :=
  by decide +kernel
theorem p46 : ∃ A B : Finset ℕ, A.card = 2 ∧ B.card = 4 ∧ (A ∩ B).card = 2 :=
  ⟨Finset.range 2, Finset.Ico 0 4, by decide +kernel⟩
theorem p47 : ∃ A B : Finset ℕ, A.card = 2 ∧ B.card = 3 ∧ (A ∩ B).card = 0 :=
  ⟨Finset.range 2, Finset.Ico 2 5, by decide +kernel⟩
theorem p48 : ¬ (((((Finset.range 8).filter (fun m => m.testBit 1)) ∩ ((Finset.range 8).filter (fun m => m.testBit 2))) \ ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 0)))) = ({5, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p49 : ¬ (((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 0)) ∩ ((Finset.range 8).filter (fun m => m.testBit 1)))) = ({3, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p50 : ¬ (((Finset.range 4) \ (((Finset.range 4).filter (fun m => m.testBit 0)) \ ((Finset.range 4).filter (fun m => m.testBit 1)))) = ({1} : Finset ℕ)) :=
  by decide +kernel
theorem p51 : ¬ (((Finset.range 8) \ (((Finset.range 8).filter (fun m => m.testBit 0)) \ ((Finset.range 8).filter (fun m => m.testBit 2)))) = ({0, 1, 2, 4, 5, 6} : Finset ℕ)) :=
  by decide +kernel
theorem p52 : ¬ ((((Finset.range 8).filter (fun m => m.testBit 0)) \ ((Finset.range 8).filter (fun m => m.testBit 2))) = ({3, 7} : Finset ℕ)) :=
  by decide +kernel
theorem p53 : ((((Finset.range 8).filter (fun m => m.testBit 0)) ∩ ((Finset.range 8).filter (fun m => m.testBit 1))) \ ((Finset.range 8).filter (fun m => m.testBit 2))) = ({3} : Finset ℕ) :=
  by decide +kernel
theorem p54 : (((Finset.range 8).filter (fun m => m.testBit 1)) \ ((Finset.range 8) \ ((Finset.range 8).filter (fun m => m.testBit 0)))) = ({3, 7} : Finset ℕ) :=
  by decide +kernel
theorem p55 : (∅ : Finset ℕ).powerset.card = 1 :=
  (Finset.card_powerset _).trans (by decide +kernel)
theorem p56 : ∃ A B : Finset ℕ, A.card = 10 ∧ B.card = 7 ∧ (A ∩ B).card = 5 :=
  ⟨Finset.range 10, Finset.Ico 5 12, by decide +kernel⟩
theorem p57 : ∃ A B : Finset ℕ, A.card = 10 ∧ B.card = 9 ∧ (A ∩ B).card = 3 :=
  ⟨Finset.range 10, Finset.Ico 7 16, by decide +kernel⟩
theorem p58 : ∃ A B : Finset ℕ, A.card = 9 ∧ B.card = 9 ∧ (A ∩ B).card = 3 :=
  ⟨Finset.range 9, Finset.Ico 6 15, by decide +kernel⟩
theorem p59 : ¬ (∀ A B C : Finset ℕ, ((A ∪ B ∪ C).card : ℤ) = A.card + B.card + C.card + (-1) * ((A ∩ B).card + (A ∩ C).card + (B ∩ C).card) + (-1) * (A ∩ B ∩ C).card) :=
  fun h => absurd (h {0} {0} {0}) (by decide)
theorem p60 : ¬ (∀ s ∈ ([0] : List ℤ), (-1 : ℤ) ^ (({0, 1, 2} : Finset (Fin 3)).card + 1) = s) :=
  by decide +kernel
theorem p61 : ∀ A B : Finset ℕ, A.card = 12 → B.card = 11 → (A ∩ B).card = 5 → (A ∪ B).card = 18 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p62 : ∀ A B : Finset ℕ, A.card = 9 → B.card = 9 → (A ∩ B).card = 2 → (A ∪ B).card = 16 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p63 : ∀ A B : Finset ℕ, A.card = 5 → B.card = 7 → (A ∩ B).card = 1 → (A ∪ B).card = 11 :=
  fun A B ha hb hc => (sieb A B ha hb hc).trans (by decide +kernel)
theorem p64 : ((Finset.Icc 1 20).filter (fun x => 2 ∣ x ∨ 5 ∣ x)).card = 12 :=
  by decide +kernel
theorem p65 : ¬ (reflexiv (({(1, 2), (2, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3))) :=
  fun h => absurd ((reflexiv_coe _).1 h) (by decide +kernel)
theorem p66 : ((Finset.Icc 1 11).image (fun x => (Finset.Icc 1 11).filter (fun y => y % 2 = x % 2))).card = 2 :=
  by decide +kernel
theorem p67 : ((Finset.Icc 1 4 ×ˢ Finset.Icc 1 4).filter (fun p => (p.1 ∣ p.2))).card = 8 :=
  by decide +kernel
theorem p68 : ¬ (injektiv (![1, 1, 0, 1] : Fin 4 → Fin 3)) :=
  by decide +kernel
theorem p69 : ¬ (Function.Surjective (fun x : ℤ => x ^ 2)) :=
  fun h => by obtain ⟨x, hx⟩ := h (-1); simp only at hx; nlinarith [sq_nonneg x]
theorem p70 : abzaehlbar ℕ :=
  Or.inr (gleichmaechtig_refl ℕ)
theorem p71 : komp (({(1000, 2), (1000, 3), (1001, 1), (1002, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1006), (3, 1004), (3, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1004), (1000, 1006), (1001, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p72 : ¬ (komp (({(1001, 4), (1002, 1), (1002, 2), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1004), (1, 1006), (2, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1002, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p73 : ¬ (komp (({(1000, 2), (1001, 1), (1001, 3), (1001, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1003), (4, 1006), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1001, 1003), (1001, 1006), (1002, 1003)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p74 : ¬ (komp (({(1000, 1), (1000, 2), (1001, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (1, 1005), (2, 1005), (3, 1003), (4, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1000, 1004), (1000, 1005), (1001, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p75 : ¬ (komp (({(1000, 2), (1001, 1), (1001, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1003), (2, 1004), (2, 1005), (2, 1006), (5, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1000, 1003), (1001, 1004), (1001, 1005), (1001, 1006)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p76 : ¬ (komp (({(1001, 1), (1001, 4), (1002, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1004), (1, 1006), (3, 1004), (4, 1006), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1001, 1003), (1001, 1004), (1001, 1006), (1002, 1004)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p77 : (1002, 1004) ∈ komp (({(1000, 2), (1001, 4), (1002, 2), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1006), (1, 1005), (2, 1004), (5, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [komp_coe, Finset.mem_coe]; decide +kernel
theorem p78 : (komp (({(1000, 2), (1001, 1), (1001, 3), (1002, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(0, 1003), (1, 1005), (2, 1004), (3, 1005)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard = 2 :=
  by rw [komp_coe, Set.ncard_coe_finset]; decide +kernel
theorem p79 : ∀ a b c d e f : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ e → 1 ≤ f → (a * b = c * d) → (c * d = e * f) → (a * b = e * f) :=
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
theorem p80 : ¬ (((4 : ℤ) * (5 : ℤ) = (4 : ℤ) * (3 : ℤ))) :=
  by decide +kernel
theorem p81 : ¬ ((({(4 : ℤ), (6 : ℤ)} : Finset ℤ) = {(5 : ℤ), (3 : ℤ)})) :=
  by decide +kernel
theorem p82 : ¬ (((5 : ℤ) * (2 : ℤ) = (5 : ℤ) * (3 : ℤ))) :=
  by decide +kernel
theorem p83 : ¬ (((4 : ℤ) - (5 : ℤ) = (3 : ℤ) - (6 : ℤ))) :=
  by decide +kernel
theorem p84 : ¬ (((2 : ℤ) + (4 : ℤ) = (5 : ℤ) + (4 : ℤ))) :=
  by decide +kernel
theorem p85 : (max (6 : ℤ) (4 : ℤ) = max (3 : ℤ) (6 : ℤ)) :=
  by decide +kernel
theorem p86 : umkehr (({(1, 2), (3, 1), (3, 2), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (1, 4), (2, 1), (2, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p87 : ¬ (umkehr (({(1007, 1008), (1009, 1010), (1011, 1012)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1010, 1009), (1012, 1011)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p88 : ¬ (umkehr (({(3, 4), (4, 1), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 4), (3, 4), (4, 1), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p89 : umkehr (({(1007, 1008), (1009, 1016), (1011, 1012)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1008, 1007), (1012, 1011), (1016, 1009)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  umkehr_gleich (by decide +kernel)
theorem p90 : ¬ (umkehr (({(1, 3), (2, 3), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 3), (2, 3), (2, 4), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  umkehr_ungleich (by decide +kernel)
theorem p91 : (5, 3) ∈ umkehr (({(2, 3), (3, 1), (3, 5), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p92 : (5, 1) ∈ umkehr (({(1, 5), (2, 1), (4, 2), (5, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  by rw [umkehr_coe, Finset.mem_coe]; decide +kernel
theorem p93 : ¬ (komp (({(2, 2), (2, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(2, 2), (2, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (2, 3), (2, 4), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p94 : ¬ (komp (({(1, 4), (2, 4), (3, 3), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 4), (2, 4), (3, 3), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (2, 1), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p95 : ¬ (komp (({(1, 2), (2, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 2), (2, 1), (3, 3), (4, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(2, 2), (3, 3), (4, 1)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p96 : ¬ (komp (({(3, 3), (3, 4), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(3, 3), (3, 4), (4, 2), (4, 3)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(3, 2), (3, 4), (4, 3), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) :=
  komp_ungleich (by decide +kernel)
theorem p97 : komp (({(1, 1), (1, 3), (2, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (({(1, 1), (1, 3), (2, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (({(1, 1), (1, 3), (2, 4), (4, 4)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
  komp_gleich (by decide +kernel)
theorem p98 : ¬ ((1002, 5) ∈ ({(1000, 4), (1001, 2), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (5, 1004) ∈ ({(1, 1003), (1, 1004), (5, 1003), (5, 1004)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p99 : ¬ ((1000, 2) ∈ ({(1000, 1), (1000, 4), (1002, 1), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (2, 1006) ∈ ({(0, 1004), (1, 1003), (1, 1006), (4, 1005), (5, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p100 : ¬ ((1000, 5) ∈ ({(1000, 2), (1000, 3), (1002, 2)} : Finset (ℕ × ℕ)) ∧ (5, 1006) ∈ ({(1, 1006), (2, 1003), (2, 1006), (4, 1003), (5, 1005)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p101 : ¬ ((1001, 3) ∈ ({(1001, 2), (1001, 4), (1002, 1), (1002, 3)} : Finset (ℕ × ℕ)) ∧ (3, 1005) ∈ ({(0, 1006), (1, 1004), (3, 1006), (4, 1005), (5, 1005)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p102 : ¬ ((1001, 5) ∈ ({(1000, 4), (1001, 1), (1001, 4), (1002, 1)} : Finset (ℕ × ℕ)) ∧ (5, 1003) ∈ ({(0, 1004), (2, 1003), (3, 1004), (3, 1006), (4, 1003)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p103 : (1002, 4) ∈ ({(1001, 2), (1001, 4), (1002, 4)} : Finset (ℕ × ℕ)) ∧ (4, 1006) ∈ ({(1, 1005), (2, 1005), (2, 1006), (4, 1006), (5, 1006)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p104 : ¬ ((39 : ℤ) % 5 = 2) :=
  by decide +kernel
theorem p105 : ¬ ((60 : ℤ) % 8 = 1) :=
  by decide +kernel
theorem p106 : ¬ ((-7 : ℤ) % 8 = 4) :=
  by decide +kernel
theorem p107 : ¬ ((51 : ℤ) % 2 = 3) :=
  by decide +kernel
theorem p108 : ¬ ((-14 : ℤ) % 6 = 3) :=
  by decide +kernel
theorem p109 : ¬ (klasse (kongruent 4) (29) = klasse (kongruent 4) (31)) :=
  fun h => absurd ((klassen_gleich _ _ _).1 h) (by decide +kernel)
theorem p110 : klasse (kongruent 3) (29) = klasse (kongruent 3) (17) :=
  (klassen_gleich _ _ _).2 (by decide +kernel)
theorem p111 : ¬ (klasse (kongruent 6) 7 = {y | ∃ i : ℤ, y = 0 + 6 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p112 : ¬ (klasse (kongruent 3) 5 = {y | ∃ i : ℤ, 1 ≤ i ∧ y = 2 * i}) :=
  klasse_vielfache_nicht (by decide) (by decide)
theorem p113 : ¬ (klasse (kongruent 4) 6 = {y | ∃ i : ℤ, y = 3 + 4 * i}) :=
  klasse_liste_nicht (by decide +kernel)
theorem p114 : (((Finset.Icc 1 6).image (fun x => (Finset.Icc 1 6).filter (fun y => (y = x ∨ (y, x) ∈ ({(1, 2), (3, 4), (3, 5), (4, 5)} : Finset (ℕ × ℕ)) ∨ (x, y) ∈ ({(1, 2), (3, 4), (3, 5), (4, 5)} : Finset (ℕ × ℕ)))))).card = 3) ∧ ∀ x ∈ Finset.Icc 1 6, ∀ y ∈ Finset.Icc 1 6, ∀ z ∈ Finset.Icc 1 6, (x = y ∨ (x, y) ∈ ({(1, 2), (3, 4), (3, 5), (4, 5)} : Finset (ℕ × ℕ)) ∨ (y, x) ∈ ({(1, 2), (3, 4), (3, 5), (4, 5)} : Finset (ℕ × ℕ))) → (y = z ∨ (y, z) ∈ ({(1, 2), (3, 4), (3, 5), (4, 5)} : Finset (ℕ × ℕ)) ∨ (z, y) ∈ ({(1, 2), (3, 4), (3, 5), (4, 5)} : Finset (ℕ × ℕ))) → (x = z ∨ (x, z) ∈ ({(1, 2), (3, 4), (3, 5), (4, 5)} : Finset (ℕ × ℕ)) ∨ (z, x) ∈ ({(1, 2), (3, 4), (3, 5), (4, 5)} : Finset (ℕ × ℕ))) :=
  by decide +kernel
theorem p115 : ¬ (bijektiv (![3, 3, 3, 3] : Fin 4 → Fin 4)) :=
  by decide +kernel
theorem p116 : injektiv (![3, 4, 0, 2] : Fin 4 → Fin 5) :=
  by decide +kernel
theorem p117 : ¬ ({x : ℕ | 1 ≤ x ∧ x < 2} = {x : ℕ | 1 ≤ x ∧ 2 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 2, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p118 : ¬ ({z : ℕ | ∃ x, 1 ≤ x ∧ z = 2 * x} = {x : ℕ | 1 ≤ x ∧ IsSquare x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 9, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p119 : ¬ ({x : ℕ | 1 ≤ x ∧ ∃ y, 1 ≤ y ∧ y = 8 * x} = {x : ℕ | 1 ≤ x ∧ 8 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 8, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p120 : ¬ (Aequivalent ((.impl (.var 0) (.neg (.var 0))) : Formel (Fin 2)) ((.impl (.neg (.var 0)) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p121 : (fun k : ℕ => k + 1) 26 = 27 :=
  by decide +kernel
theorem p122 : (fun k : ℕ => k + 8) 6 = 14 :=
  by decide +kernel
theorem p123 : Nat.Prime (0 ^ 2 + 0 + 41) :=
  by norm_num
theorem p124 : Nat.Prime (14 ^ 2 + 14 + 41) :=
  by norm_num
theorem p125 : Nat.Prime (28 ^ 2 + 28 + 41) :=
  by norm_num
theorem p126 : Nat.Prime (42 ^ 2 + 42 + 41) :=
  by norm_num
theorem p127 : ¬ Nat.Prime (56 ^ 2 + 56 + 41) :=
  by intro h; have := h.eq_one_or_self_of_dvd 53 (by norm_num); norm_num at this
theorem p128 : Nat.Prime (70 ^ 2 + 70 + 41) :=
  by norm_num
theorem p129 : ¬ Nat.Prime (84 ^ 2 + 84 + 41) :=
  by intro h; have := h.eq_one_or_self_of_dvd 43 (by norm_num); norm_num at this
theorem p130 : Nat.Prime (98 ^ 2 + 98 + 41) :=
  by norm_num
theorem p131 : ¬ (Nat.factorial 12 < 3 ^ 12) :=
  by decide
theorem p132 : ¬ (Nat.factorial 26 < 3 ^ 26) :=
  by decide
theorem p133 : ¬ (Nat.factorial 40 < 3 ^ 40) :=
  by decide
theorem p134 : ¬ (Nat.factorial 54 < 3 ^ 54) :=
  by decide
theorem p135 : ¬ (Nat.factorial 68 < 3 ^ 68) :=
  by decide
theorem p136 : ¬ (Nat.factorial 82 < 3 ^ 82) :=
  by decide
theorem p137 : ¬ (Nat.factorial 96 < 3 ^ 96) :=
  by decide
theorem p138 : ¬ ((9 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p139 : ¬ ((23 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p140 : ¬ ((37 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p141 : ¬ ((51 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p142 : ¬ ((65 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p143 : ¬ ((79 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p144 : ¬ ((93 ^ 2 + 1) % 2 = 1) :=
  by decide
theorem p145 : ¬ Nat.Prime (2 ^ 6 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p146 : ¬ Nat.Prime (2 ^ 20 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p147 : ¬ Nat.Prime (2 ^ 34 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p148 : ¬ Nat.Prime (2 ^ 48 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 193 (by norm_num); norm_num at this
theorem p149 : ¬ Nat.Prime (2 ^ 62 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p150 : ¬ Nat.Prime (2 ^ 76 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 17 (by norm_num); norm_num at this
theorem p151 : ¬ Nat.Prime (2 ^ 90 + 1) :=
  by intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); norm_num at this
theorem p152 : Nat.Prime (3 ^ 2 - 3 + 11) :=
  by norm_num
theorem p153 : Nat.Prime (17 ^ 2 - 17 + 11) :=
  by norm_num
theorem p154 : Nat.Prime (31 ^ 2 - 31 + 11) :=
  by norm_num
theorem p155 : ¬ Nat.Prime (45 ^ 2 - 45 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); norm_num at this
theorem p156 : Nat.Prime (59 ^ 2 - 59 + 11) :=
  by norm_num
theorem p157 : ¬ Nat.Prime (73 ^ 2 - 73 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 23 (by norm_num); norm_num at this
theorem p158 : ¬ Nat.Prime (87 ^ 2 - 87 + 11) :=
  by intro h; have := h.eq_one_or_self_of_dvd 59 (by norm_num); norm_num at this
theorem p159 : (euklidZeile 135 20 2) = (15, 5) ∧ 15 / 5 = 3 ∧ 15 % 5 = 0 :=
  by decide +kernel
theorem p160 : (euklidZeile 87 75 1) = (75, 12) ∧ 75 / 12 = 6 ∧ 75 % 12 = 3 :=
  by decide +kernel
theorem p161 : (euklidZeile 50 38 1) = (38, 12) ∧ 38 / 12 = 3 ∧ 38 % 12 = 2 :=
  by decide +kernel
theorem p162 : Nat.gcd 216 88 = 8 :=
  by decide +kernel
theorem p163 : Nat.gcd 175 126 = 7 :=
  by decide +kernel
theorem p164 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (3 : ℕ) = y} = (({0, 1} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p165 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({0, 4, 5, 7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p166 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 2 % (8 : ℕ) = y} = (({1, 3, 5, 7} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p167 : ¬ ({y : ℤ | ∃ n : ℤ, n ^ 3 % (5 : ℕ) = y} = (({0, 1, 3, 4} : Finset ℤ) : Set ℤ)) :=
  reste_ungleich (by decide) (by decide +kernel)
theorem p168 : ¬ ∀ n : ℤ, 1 ≤ n → (9 : ℤ) ∣ n ^ 3 + 2 * n :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p169 : Sicher 2 4 7 :=
  sicher_genug (by decide) (by decide)
theorem p170 : ∀ n ≥ 1, summe (fun i => 2 * i - 1) n = n ^ 2 :=
  summe_ungerade
theorem p171 : ¬ (∀ n ≥ 1, summe (fun i => i) n = 2 ^ (n + 1) - 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p172 : summe (fun i => 2 * i - 1) 5 = 25 :=
  by decide +kernel
theorem p173 : rekursion 3 1 (3) 2 = 9 :=
  by decide +kernel
theorem p174 : fibAb 0 3 3 = 6 :=
  by decide +kernel
theorem p175 : ∀ x ∈ Finset.Ico (0 : ℤ) 5, ∀ y ∈ Finset.Ico (0 : ℤ) 5, (fun a b : ℤ => (a * b) % 5) x y = (fun a b : ℤ => (a * b) % 5) y x :=
  by decide +kernel
theorem p176 : 7 ∈ Finset.Ico (0 : ℤ) 8 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 8, (∀ x ∈ Finset.Ico (0 : ℤ) 8, (fun a b : ℤ => (a + b + 1) % 8) x y = x ∧ (fun a b : ℤ => (a + b + 1) % 8) y x = x) ↔ y = 7 :=
  by decide +kernel
theorem p177 : 7 ∈ Finset.Ico 1 13 ∧ ∀ y ∈ Finset.Ico 1 13, (mulMod 13 2 y = 1 ∧ mulMod 13 y 2 = 1) ↔ y = 7 :=
  by decide +kernel
theorem p178 : 11 ∈ Finset.Ico 1 13 ∧ ∀ y ∈ Finset.Ico 1 13, (mulMod 13 6 y = 1 ∧ mulMod 13 y 6 = 1) ↔ y = 11 :=
  by decide +kernel
theorem p179 : OrdnungAdd 17 15 17 :=
  by decide +kernel
theorem p180 : ¬ (IstGruppe (Zn 14) (mulMod 14)) :=
  zn_mal_nicht (by decide)
theorem p181 : ¬ (IstKoerper (Zn 8) (addMod 8) (mulMod 8) 0) :=
  fun h => absurd ((zp_koerper_iff 8 (by decide)).1 h) (by norm_num)
theorem p182 : 0 ∈ Finset.range 11 ∧ ∀ y ∈ Finset.range 11, ((9 * y + 0) % 11 = 0) ↔ y = 0 :=
  by decide +kernel
theorem p183 : Nat.gcd 18 117 = 9 :=
  by decide +kernel
theorem p184 : Nat.gcd 20 15 = 5 :=
  by decide +kernel
theorem p185 : 3 ^ 4 % 7 = 4 :=
  by decide +kernel
theorem p186 : ¬ (IstGruppe (Set.univ : Set ℕ) (· * ·)) :=
  fun h => absurd ((gruppe_iff _ _).1 h).2.2 (fun ⟨e, _, hn, hi⟩ => by
  have he := (hn 1 trivial).1
  obtain ⟨y, hy, h1, h2⟩ := hi 0 trivial
  try simp only at he h1
  simp only [mul_one, zero_mul] at he h1; omega)
theorem p187 : Abgeschlossen (Set.univ : Set ℚ) (· * ·) :=
  fun _ _ _ _ => trivial
theorem p188 : HatNeutrales (Set.univ : Set ℕ) (· + ·) :=
  ⟨0, trivial, fun x _ => ⟨zero_add x, add_zero x⟩⟩
theorem p189 : ∀ e : ℤ, (∀ a : ℤ, a + e + (-6) = a ∧ e + a + (-6) = a) ↔ e = 6 :=
  fun e => ⟨fun h => by have := (h 0).1; omega, fun h a => by omega⟩
theorem p190 : ∀ x : ℤ, (7 + x + (-5) = 5 ∧ x + (7) + (-5) = 5) ↔ x = 3 :=
  fun x => by omega
theorem p191 : ¬ ((-1 : ℝ) + ((1 : ℝ) / -1) = 0 ∧ (4 : ℝ) * ((1 : ℝ) / 4) = 1) :=
  by norm_num
theorem p192 : ¬ ((4 : ℝ) + ((-4 : ℝ) / 1) + 4 * ((-4 : ℝ) / 1) = 0) :=
  by norm_num
theorem p193 : ¬ ((2 : ℝ) + ((2 : ℝ) / 1) = 0 ∧ (3 : ℝ) * ((1 : ℝ) / 3) = 1) :=
  by norm_num
theorem p194 : (∀ x, (fun x y => (![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → Fin 3) x y) 2 x = x ∧ (fun x y => (![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → Fin 3) x y) x 2 = x) :=
  by decide +kernel
theorem p195 : ¬ ((∀ x, (fun x y => (![![0, 1, 2, 3], ![1, 3, 0, 2], ![2, 0, 3, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) 3 x = x ∧ (fun x y => (![![0, 1, 2, 3], ![1, 3, 0, 2], ![2, 0, 3, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) x 3 = x)) :=
  by decide +kernel
theorem p196 : ¬ ((∀ x, (fun x y => (![![1, 2, 3, 0], ![2, 3, 0, 1], ![3, 0, 1, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) 1 x = x ∧ (fun x y => (![![1, 2, 3, 0], ![2, 3, 0, 1], ![3, 0, 1, 2], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → Fin 4) x y) x 1 = x)) :=
  by decide +kernel
theorem p197 : (∀ x, (fun x y => (![![1, 0, 3, 2], ![0, 1, 2, 3], ![3, 2, 0, 1], ![2, 3, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) 1 x = x ∧ (fun x y => (![![1, 0, 3, 2], ![0, 1, 2, 3], ![3, 2, 0, 1], ![2, 3, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y) x 1 = x) :=
  by decide +kernel
theorem p198 : (gr 7 [(1, 4), (1, 5), (1, 7), (2, 7), (3, 5), (3, 7), (4, 5), (4, 7), (5, 6)] (by decide)).V.filter (fun v => (gr 7 [(1, 4), (1, 5), (1, 7), (2, 7), (3, 5), (3, 7), (4, 5), (4, 7), (5, 6)] (by decide)).grad v % 2 = 1) = ({1, 2, 4, 6} : Finset ℕ) :=
  by decide +kernel
theorem p199 : (gr 7 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (3, 4), (3, 7), (5, 7)] (by decide)).V.filter (fun v => (gr 7 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (3, 4), (3, 7), (5, 7)] (by decide)).grad v % 2 = 1) = ({4, 6} : Finset ℕ) :=
  by decide +kernel
theorem p200 : (gr 5 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)] (by decide)).V.filter (fun v => (gr 5 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)] (by decide)).grad v % 2 = 1) = ({2, 3, 4, 5} : Finset ℕ) :=
  by decide +kernel
theorem p201 : (gr 6 [(1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3, 6), (4, 5)] (by decide)).grad 5 = 2 :=
  by decide +kernel
theorem p202 : (gr 4 [(1, 2), (1, 3), (2, 4), (3, 4)] (by decide)).grad 1 = 2 :=
  by decide +kernel
theorem p203 : ¬ ((.inr ({{1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 5}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {1, 3}, {1, 4}, {2, 5}, {3, 4}, {3, 5}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p204 : ¬ ((.inl ({(1, 4), (2, 4), (3, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 3}, {1, 4}, {2, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p205 : ¬ ((.inl ({(2, 4), (2, 5), (3, 4), (3, 5), (4, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(1, 2), (2, 4), (3, 4), (3, 5), (4, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p206 : (.inl ({(2, 1), (2, 3), (4, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inl ({(2, 1), (2, 3), (4, 1)} : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) :=
  by decide +kernel
theorem p207 : ¬ ((.inr ({{1, 2}, {2, 3}, {3, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ)) = (.inr ({{1, 2}, {2, 3}, {2, 4}} : Finset (Finset ℕ)) : Finset (ℕ × ℕ) ⊕ Finset (Finset ℕ))) :=
  by decide +kernel
theorem p208 : ¬ ((gr 5 [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5)] (by decide)).E = ({{1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {3, 4}, {3, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p209 : ¬ ((gr 4 [(1, 2), (1, 4), (2, 4), (3, 4)] (by decide)).E = ({{1, 2}, {1, 4}, {2, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p210 : ¬ ((gr 5 [(1, 2), (1, 4), (2, 3), (2, 5), (3, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 4}, {2, 3}, {2, 5}, {3, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p211 : (gr 4 [(1, 3), (2, 4), (3, 4)] (by decide)).E = ({{1, 3}, {2, 4}, {3, 4}} : Finset (Finset ℕ)) :=
  by decide +kernel
theorem p212 : ¬ ((gr 4 [(1, 3), (2, 4), (3, 4)] (by decide)).E = ({{1, 4}, {2, 4}, {3, 4}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p213 : ¬ ((gr 5 [(1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 5), (4, 5)] (by decide)).E = ({{1, 2}, {1, 3}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}} : Finset (Finset ℕ))) :=
  by decide +kernel
theorem p214 : ¬ (({5, 6} : Finset ℕ) ∈ (gr 6 [(1, 3), (1, 5), (2, 3), (2, 4), (2, 6), (3, 4), (4, 5), (4, 6)] (by decide)).E) :=
  by decide +kernel
theorem p215 : ∀ v ∈ (K 8).V, (K 8).grad v = 7 :=
  fun v hv => (grad_K 8 v (Finset.mem_range.mp hv)).trans (by decide +kernel)
theorem p216 : (gr 8 [(1, 2), (1, 8), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)] (by decide)).Eulersch :=
  ⟨[1, 8, 7, 6, 5, 4, 3, 2, 1], 1, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem p217 : (gr 7 [(1, 2), (1, 3), (1, 4), (1, 6), (2, 6), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7)] (by decide)).V.val.map (gr 7 [(1, 2), (1, 3), (1, 4), (1, 6), (2, 6), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7)] (by decide)).grad = (([4, 4, 3, 3, 3, 2, 1] : List ℕ) : Multiset ℕ) :=
  by decide +kernel
theorem p218 : ∀ G : Graph ℕ, G.V.val.map G.grad = (([5, 4, 4, 4, 4, 2, 1] : List ℕ) : Multiset ℕ) → G.E.card = 12 :=
  fun G h => by
  have h2 := kanten_aus_graden G _ h
  have h3 : ([5, 4, 4, 4, 4, 2, 1] : List ℕ).sum = 24 := by decide
  omega
theorem p219 : ZnSternFin 15 = ({1, 2, 4, 7, 8, 11, 13, 14} : Finset ℕ) :=
  by decide +kernel
theorem p220 : ZnSternFin 10 = ({1, 3, 7, 9} : Finset ℕ) :=
  by decide +kernel
theorem p221 : 7 ∈ ZnSternFin 9 ∧ ∀ y ∈ ZnSternFin 9, (mulMod 9 4 y = 1) ↔ y = 7 :=
  by decide +kernel
theorem p222 : ((({5, 6, 7, 8, 9} : Finset ℕ) ×ˢ ({5, 6, 7, 8, 9} : Finset ℕ)).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 ≠ 1)).card = 2 :=
  by decide +kernel
theorem p223 : (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 4, 1, 1] : List ℕ).getD v 0) (fun v => ([0, 0, 2, 1, 1] : List ℕ).getD v 0) (by decide +kernel)
theorem p224 : ¬ ((¬ (gr 5 [(1, 2), (1, 3), (2, 4), (3, 4), (4, 5)] (by decide)).Eulersch ∧ ¬ HatOffenenEulerweg (gr 5 [(1, 2), (1, 3), (2, 4), (3, 4), (4, 5)] (by decide)))) :=
  by
  have t : ¬ (gr 5 [(1, 2), (1, 3), (2, 4), (3, 4), (4, 5)] (by decide)).Eulersch := eulertour_nein _ 4 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 5 [(1, 2), (1, 3), (2, 4), (3, 4), (4, 5)] (by decide)) := ⟨[5, 4, 3, 1, 2, 4], 5, 4, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p225 : (gr 4 [(1, 3), (1, 4), (2, 3), (3, 4)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 3, 1, 1] : List ℕ).getD v 0) (fun v => ([0, 0, 2, 1, 1] : List ℕ).getD v 0) (by decide +kernel)
theorem p226 : ¬ ((gr 6 [(1, 2), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6)] (by decide)).Eulersch) :=
  by
  have t : ¬ (gr 6 [(1, 2), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6)] (by decide)).Eulersch := eulertour_nein _ 1 (by decide +kernel)
  have o : HatOffenenEulerweg (gr 6 [(1, 2), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6)] (by decide)) := ⟨[2, 5, 6, 1, 4, 3, 2, 1], 2, 1, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  tauto
theorem p227 : (gr 6 [(1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)] (by decide)).alsSimpleGraph.Connected :=
  zusammen_ja _ 1 (by decide +kernel) (fun v => ([0, 1, 4, 1, 1, 1, 1] : List ℕ).getD v 0) (fun v => ([0, 0, 2, 1, 1, 1, 1] : List ℕ).getD v 0) (by decide +kernel)
theorem p228 : ¬ (gr 4 [(1, 3), (1, 4), (2, 4), (3, 4)] (by decide)).Bipartit :=
  bipartit_nein _ [1, 3, 4, 1] 1 ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
theorem p229 : ¬ (gr 7 [(1, 3), (1, 5), (1, 7), (2, 6), (3, 4), (4, 7), (5, 7), (6, 7)] (by decide)).Baum :=
  baum_nein_anzahl _ (by decide +kernel)
theorem p230 : ¬ (gr 5 [(1, 3), (1, 4), (1, 5), (2, 4), (3, 5)] (by decide)).Baum :=
  baum_nein_anzahl _ (by decide +kernel)
theorem p231 : ∃ A B C : Finset ℕ, (A).card = 14 ∧ (B).card = 7 ∧ (C).card = 10 ∧ (A ∩ B).card = 4 ∧ (A ∩ C).card = 5 ∧ (B ∩ C).card = 1 ∧ (A ∩ B ∩ C).card = 1 ∧ (A ∪ B ∪ C).card = 22 :=
  ⟨({0, 1, 2, 3, 4, 5, 14, 15, 16, 17, 18, 19, 20, 21} : Finset ℕ), ({6, 7, 8, 14, 15, 16, 21} : Finset ℕ), ({9, 10, 11, 12, 13, 17, 18, 19, 20, 21} : Finset ℕ), by decide +kernel⟩
theorem p232 : ∃ A B C : Finset ℕ, (A).card = 7 ∧ (B).card = 9 ∧ (C).card = 6 ∧ (A ∩ B).card = 2 ∧ (A ∩ C).card = 2 ∧ (B ∩ C).card = 2 ∧ (A ∩ B ∩ C).card = 1 ∧ (A ∪ B ∪ C).card = 17 :=
  ⟨({0, 1, 2, 3, 13, 14, 16} : Finset ℕ), ({4, 5, 6, 7, 8, 9, 13, 15, 16} : Finset ℕ), ({10, 11, 12, 14, 15, 16} : Finset ℕ), by decide +kernel⟩
theorem p233 : ∃ A B C : Finset ℕ, (A).card = 5 ∧ (B).card = 7 ∧ (C).card = 9 ∧ (A ∩ B).card = 2 ∧ (A ∩ C).card = 2 ∧ (B ∩ C).card = 2 ∧ (A ∩ B ∩ C).card = 0 ∧ (A ∪ B ∪ C).card = 15 :=
  ⟨({0, 9, 10, 11, 12} : Finset ℕ), ({1, 2, 3, 9, 10, 13, 14} : Finset ℕ), ({4, 5, 6, 7, 8, 11, 12, 13, 14} : Finset ℕ), by decide +kernel⟩
theorem p234 : ∃ A B C : Finset ℕ, (A).card = 10 ∧ (B).card = 14 ∧ (C).card = 11 ∧ (A ∩ B).card = 4 ∧ (A ∩ C).card = 3 ∧ (B ∩ C).card = 7 ∧ (A ∩ B ∩ C).card = 3 ∧ (A ∪ B ∪ C).card = 24 :=
  ⟨({0, 1, 2, 3, 4, 5, 16, 21, 22, 23} : Finset ℕ), ({6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23} : Finset ℕ), ({12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23} : Finset ℕ), by decide +kernel⟩
theorem p235 : ∀ A B : Finset ℕ, (A).card = 8 → (A ∩ B).card = 3 → (A ∪ B).card = 13 → (B).card = 8 :=
  by
  intro A B h0 h1 h2
  have h := Finset.card_union_add_card_inter A B
  push_cast at *
  omega
theorem p236 : ∀ A B C : Finset ℕ, (A).card = 10 → (B).card = 7 → (A ∩ B).card = 5 → (A ∩ C).card = 2 → (B ∩ C).card = 2 → (A ∩ B ∩ C).card = 2 → (A ∪ B ∪ C).card = 16 → (C).card = 6 :=
  by
  intro A B C h0 h1 h2 h3 h4 h5 h6
  have h := DiskreteStrukturen.Mengen.summenformel_drei A B C
  push_cast at *
  omega
theorem p237 : (Finset.Icc (2 : ℤ) (7)).card = 6 :=
  by decide +kernel
theorem p238 : ({6, 8} : Finset ℕ) ∩ ({2, 3, 4, 7} : Finset ℕ) = ∅ :=
  by decide +kernel
theorem p239 : ∀ A B : Finset ℕ, (A \ B) ∩ (B) = ∅ :=
  by intro A B; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty]; tauto
theorem p240 : Fintype.card (Fin 5 → Fin 2) = 32 :=
  by simp
theorem p241 : ({(1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)} : Finset (ℕ × ℕ)).card = 7 :=
  by decide +kernel
theorem p242 : ({(1, 2), (2, 1), (4, 2)} : Finset (ℕ × ℕ)) ⊆ ({(1, 1), (1, 2), (2, 1), (2, 2), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) ∧ (∀ p ∈ ({(1, 1), (1, 2), (2, 1), (2, 2), (4, 1), (4, 2)} : Finset (ℕ × ℕ)), ∀ q ∈ ({(1, 1), (1, 2), (2, 1), (2, 2), (4, 1), (4, 2)} : Finset (ℕ × ℕ)), p.2 = q.1 → (p.1, q.2) ∈ ({(1, 1), (1, 2), (2, 1), (2, 2), (4, 1), (4, 2)} : Finset (ℕ × ℕ))) ∧ ∀ T ∈ ({(1, 1), (1, 2), (2, 1), (2, 2), (4, 1), (4, 2)} : Finset (ℕ × ℕ)).powerset, ({(1, 2), (2, 1), (4, 2)} : Finset (ℕ × ℕ)) ⊆ T → (∀ p ∈ T, ∀ q ∈ T, p.2 = q.1 → (p.1, q.2) ∈ T) → T = ({(1, 1), (1, 2), (2, 1), (2, 2), (4, 1), (4, 2)} : Finset (ℕ × ℕ)) :=
  by decide +kernel
theorem p243 : ¬ (∀ t : ℝ, (fun x : ℝ => (x + (3)) / 4) (4 * t + (3)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p244 : ¬ (∀ t : ℝ, (fun x : ℝ => (x + (5)) / 2) (2 * t + (5)) = t) :=
  fun h => absurd (h 0) (by norm_num)
theorem p245 : ∀ t : ℝ, (fun x : ℝ => (x - (4)) / 5) (5 * t + (4)) = t :=
  by intro t; ring
theorem p246 : ∀ x : ℝ, 4 * x + (-4) = 8 ↔ x = 3 :=
  by intro x; constructor <;> intro h <;> linarith
theorem p247 : ∀ f : Fin 8 → Fin 5, ∃ c, 2 ≤ (Finset.univ.filter (fun x => f x = c)).card :=
  fun f => by
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := 1) f (by simp)
  exact ⟨c, hc⟩
theorem p248 : ∀ n ∈ Finset.Icc 3 40, n ^ 2 ≥ n + 5 :=
  by decide +kernel
theorem p249 : ∀ n ∈ Finset.Icc 3 40, n ^ 2 > 2 * n + 1 :=
  by decide +kernel
theorem p250 : (([[0, 1, 0], [1, 0, 1], [0, 1, 0]] : List (List ℕ)).getD 2 []).sum = 1 :=
  by decide +kernel
theorem p251 : (((Finset.Icc 1 4) ×ˢ (Finset.Icc 1 4)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 3), (2, 3), (2, 4), (3, 4)} : Finset (ℕ × ℕ)))).card = 2 :=
  by decide +kernel
theorem p252 : (((Finset.Icc 1 5) ×ˢ (Finset.Icc 1 5)).filter (fun p => p.1 < p.2 ∧ p ∉ ({(1, 4), (2, 5), (3, 4), (3, 5), (4, 5)} : Finset (ℕ × ℕ)))).card = 5 :=
  by decide +kernel
theorem p253 : ∃ f : Fin 5 → Fin 4, ∀ e ∈ ([(0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] : List (Fin 5 × Fin 5)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p254 : ∃ f : Fin 6 → Fin 4, ∀ e ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5)] : List (Fin 6 × Fin 6)), f e.1 ≠ f e.2 :=
  by decide +kernel
theorem p255 : ¬ (∃ f : Fin 4 → Fin 4, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 1), (0, 2), (0, 3), (1, 0), (1, 3), (2, 0), (3, 0), (3, 1)] : List (Fin 4 × Fin 4))) = decide ((f u, f v) ∈ ([(0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)] : List (Fin 4 × Fin 4)))) :=
  by decide +kernel
theorem p256 : ∃ f : Fin 4 → Fin 4, (∀ u v, f u = f v → u = v) ∧ ∀ u v, decide ((u, v) ∈ ([(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)] : List (Fin 4 × Fin 4))) = decide ((f u, f v) ∈ ([(0, 1), (0, 3), (1, 0), (1, 2), (1, 3), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2)] : List (Fin 4 × Fin 4))) :=
  ⟨![1, 3, 0, 2], by decide +kernel⟩
theorem p257 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.oder (.var 0) (.und (.var 0) (.var 0))) : Formel (Fin 2))) = [false, false, true, true] :=
  by decide +kernel
theorem p258 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.oder (.impl (.var 1) (.impl (.var 1) (.var 0))) (.var 0)) : Formel (Fin 2))) = [true, false, true, true] :=
  by decide +kernel
theorem p259 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.oder (.var 0) (.neg (.var 1))) : Formel (Fin 2))) = [true, false, true, true] :=
  by decide +kernel
theorem p260 : ([![false, false], ![false, true], ![true, false], ![true, true]] : List (Fin 2 → Bool)).map (fun B => wert B ((.aequiv (.neg (.var 1)) (.var 1)) : Formel (Fin 2))) = [false, false, false, false] :=
  by decide +kernel
theorem p261 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c ≠ 0) ∧ (c ≠ 0 → c = 2)) ↔ c = 0) :=
  by decide +kernel
theorem p262 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c ≠ 1) ∧ (c ≠ 1 → c = 0)) ↔ c = 1) :=
  by decide +kernel
theorem p263 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c = 0) ∧ (c ≠ 0 → c ≠ 1)) ↔ c = 1) :=
  by decide +kernel
theorem p264 : ¬ (∀ c : Fin 3, ((c ≠ 2 → c = 0) ∧ (c ≠ 1 → c ≠ 0)) ↔ c = 0) :=
  by decide +kernel
theorem p265 : ¬ (∀ c : Fin 3, ((c ≠ 1 → c ≠ 2) ∧ (c ≠ 2 → c ≠ 0)) ↔ c = 0) :=
  by decide +kernel
theorem p266 : ∀ c : Fin 3, ((c ≠ 0 → c = 2) ∧ (c ≠ 1 → c ≠ 2)) ↔ c = 0 :=
  by decide +kernel
theorem p267 : ∀ B : Fin 2 → Bool, wert B ((.oder (.var 0) (.neg (.var 1))) : Formel (Fin 2)) = wert B ((.oder (.var 0) (.neg (.var 1))) : Formel (Fin 2)) :=
  by decide +kernel
theorem p268 : wert ![true] ((.neg (.var 0)) : Formel (Fin 1)) = false :=
  by decide +kernel
theorem p269 : ((Finset.Icc 1 20).filter (fun x => ((5 ∣ x) ∧ (2 ∣ x)))).card = 2 :=
  by decide +kernel
theorem p270 : ((Finset.Icc 1 24).filter (fun x => ((3 ∣ x) ∧ (2 ∣ x)))).card = 4 :=
  by decide +kernel
theorem p271 : ((Finset.Icc 1 36).filter (fun x => (¬ (5 ∣ x)))).card = 29 :=
  by decide +kernel
theorem p272 : (Finset.powersetCard 3 (Finset.range 7)).card = 35 :=
  (Finset.card_powersetCard _ _).trans (by decide +kernel)
theorem p273 : ((Finset.Icc 1 30).filter (fun x => 2 ∣ x ∨ 3 ∣ x)).card = 20 :=
  by decide +kernel
theorem p274 : ((Finset.Icc 1 11).image (fun x => (Finset.Icc 1 11).filter (fun y => y % 4 = x % 4))).card = 4 :=
  by decide +kernel
theorem p275 : ((Finset.Icc 1 9).image (fun x => (Finset.Icc 1 9).filter (fun y => y % 5 = x % 5))).card = 5 :=
  by decide +kernel
theorem p276 : Function.Injective (fun x : ℕ+ => 2 * x) :=
  fun a b h => mul_left_cancel h
theorem p277 : Function.Injective (fun x : ℤ => -x) :=
  fun a b h => by simp only at h; omega
theorem p278 : ∀ a b c d : ℤ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → (({a, b} : Finset ℤ) = {c, d}) → (({c, d} : Finset ℤ) = {a, b}) :=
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
theorem p279 : ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → (max a b = max a b) :=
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
theorem p280 : ¬ (klasse (kongruent 6) 9 = {y | ∃ i : ℤ, 1 ≤ i ∧ y = 3 * i}) :=
  klasse_vielfache_nicht (by decide) (by decide)
theorem p281 : ¬ ({x : ℕ | 1 ≤ x ∧ x < 3} = {x : ℕ | 1 ≤ x ∧ 3 ∣ x}) :=
  fun h => by
  have h1 := Set.ext_iff.mp h 1
  simp only [Set.mem_setOf_eq] at h1
  first
  | omega
  | exact absurd (h1.mpr ⟨by decide, by decide⟩) (by rintro ⟨y, h⟩; omega)
  | exact absurd (h1.mp ⟨by decide, 3, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p282 : ¬ ({x : ℕ | 1 ≤ x ∧ x % 2 = 0} = {x : ℕ | x % 2 = 1}) :=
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
  | exact absurd (h1.mp ⟨by decide, 7, by decide, by decide⟩) (by decide)
  | exact absurd (h1.mp ⟨by decide, by decide⟩) (by decide +kernel)
  | exact absurd (h1.mpr (by decide)) (by rintro ⟨y, h⟩; omega)
theorem p284 : ¬ (Aequivalent ((.und (.var 0) (.oder (.var 0) (.var 1))) : Formel (Fin 2)) ((.und (.var 0) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p285 : 2 ^ 11 > 11 ^ 2 :=
  by decide
theorem p286 : 2 ^ 25 > 25 ^ 2 :=
  by decide
theorem p287 : 2 ^ 39 > 39 ^ 2 :=
  by decide
theorem p288 : 2 ^ 53 > 53 ^ 2 :=
  by decide
theorem p289 : 2 ^ 67 > 67 ^ 2 :=
  by decide
theorem p290 : 2 ^ 81 > 81 ^ 2 :=
  by decide
theorem p291 : 2 ^ 95 > 95 ^ 2 :=
  by decide
theorem p292 : ¬ ∀ n : ℤ, 1 ≤ n → (6 : ℤ) ∣ n ^ 2 + n :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p293 : ¬ ∀ n : ℤ, 1 ≤ n → (6 : ℤ) ∣ n * (n + 1) :=
  fun h => absurd (h 1 (by decide)) (by decide)
theorem p294 : ¬ Sicher 3 4 9 :=
  sicher_nicht (fun x => ⟨x.1 % 3, Nat.mod_lt _ (by decide)⟩) (by decide +kernel)
theorem p295 : ¬ Sicher 5 2 5 :=
  sicher_nicht (fun x => ⟨x.1 % 5, Nat.mod_lt _ (by decide)⟩) (by decide +kernel)
theorem p296 : rekursion 1 1 (-1) 2 = -1 :=
  by decide +kernel
theorem p297 : rekursion 3 2 (1) 2 = 15 :=
  by decide +kernel
theorem p298 : rekursion 1 2 (3) 2 = 13 :=
  by decide +kernel
theorem p299 : rekursion 2 1 (1) 2 = 4 :=
  by decide +kernel
theorem p300 : fibAb 0 2 4 = 6 :=
  by decide +kernel
theorem p301 : ∀ x ∈ Finset.Ico (0 : ℤ) 3, ∀ y ∈ Finset.Ico (0 : ℤ) 3, (fun a b : ℤ => (a * b) % 3) x y = (fun a b : ℤ => (a * b) % 3) y x :=
  by decide +kernel
theorem p302 : ¬ (∀ x ∈ Finset.Ico (0 : ℤ) 6, ∀ y ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (a - b) % 6) x y = (fun a b : ℤ => (a - b) % 6) y x) :=
  by decide +kernel
theorem p303 : 5 ∈ Finset.Ico (0 : ℤ) 6 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 6, (∀ x ∈ Finset.Ico (0 : ℤ) 6, (fun a b : ℤ => (a + b + 1) % 6) x y = x ∧ (fun a b : ℤ => (a + b + 1) % 6) y x = x) ↔ y = 5 :=
  by decide +kernel
theorem p304 : 8 ∈ Finset.Ico (0 : ℤ) 9 ∧ ∀ y ∈ Finset.Ico (0 : ℤ) 9, (∀ x ∈ Finset.Ico (0 : ℤ) 9, (fun a b : ℤ => (a + b + 1) % 9) x y = x ∧ (fun a b : ℤ => (a + b + 1) % 9) y x = x) ↔ y = 8 :=
  by decide +kernel
theorem p305 : ¬ (IstGruppe (Zn 6 \ {0}) (mulMod 6)) :=
  zn_ohne_null_nicht (a := 2) (b := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem p306 : ¬ (IstGruppe (Zn 5) (mulMod 5)) :=
  zn_mal_nicht (by decide)
theorem p307 : IstKoerper (Zn 19) (addMod 19) (mulMod 19) 0 :=
  (zp_koerper_iff 19 (by decide)).2 (by norm_num)
theorem p308 : 2 ^ 3 % 11 = 8 :=
  by decide +kernel
theorem p309 : Assoziativ (Set.univ : Set ℕ) (· * ·) :=
  fun x _ y _ z _ => mul_assoc x y z
theorem p310 : ∀ v ∈ (gr 4 [(1, 2), (1, 4), (2, 3), (3, 4)] (by decide)).V, (gr 4 [(1, 2), (1, 4), (2, 3), (3, 4)] (by decide)).grad v = 2 :=
  by decide +kernel
theorem p311 : 4 ∈ ZnSternFin 11 ∧ ∀ y ∈ ZnSternFin 11, (mulMod 11 3 y = 1) ↔ y = 4 :=
  by decide +kernel
theorem p312 : 7 ∈ ZnSternFin 13 ∧ ∀ y ∈ ZnSternFin 13, (mulMod 13 2 y = 1) ↔ y = 7 :=
  by decide +kernel
theorem p313 : ¬ ∀ n ≥ 1, n = n + 1 :=
  fun h => by have := h 1 le_rfl; omega
theorem p314 : ¬ (Aequivalent ((.impl (.und (.var 0) (.var 1)) (.neg (.var 2))) : Formel (Fin 3)) ((.impl (.impl (.var 0) (.var 1)) (.neg (.var 2))) : Formel (Fin 3))) :=
  by decide +kernel
theorem p315 : ¬ (Aequivalent ((.impl (.und (.neg (.var 0)) (.neg (.var 2))) (.var 1)) : Formel (Fin 3)) ((.impl (.oder (.neg (.var 0)) (.neg (.var 2))) (.var 1)) : Formel (Fin 3))) :=
  by decide +kernel
theorem p316 : ¬ (Aequivalent ((.impl (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.oder (.neg (.var 0)) (.var 1)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p317 : ¬ (Aequivalent ((.oder (.var 1) (.neg (.var 0))) : Formel (Fin 2)) ((.aequiv (.var 1) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p318 : ¬ (Aequivalent ((.oder (.neg (.var 0)) (.var 1)) : Formel (Fin 2)) ((.und (.neg (.var 1)) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p319 : Aequivalent ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) ((.oder (.var 0) (.var 1)) : Formel (Fin 2)) :=
  by decide +kernel
theorem p320 : ¬ (Aequivalent ((.und (.var 0) (.var 1)) : Formel (Fin 2)) ((.und (.neg (.var 1)) (.var 0)) : Formel (Fin 2))) :=
  by decide +kernel
theorem p321 : ¬ (Aequivalent ((.und (.neg (.var 1)) (.var 0)) : Formel (Fin 2)) ((.impl (.var 1) (.neg (.var 0))) : Formel (Fin 2))) :=
  by decide +kernel
theorem p322 : ¬ (Aequivalent ((.impl (.oder (.var 2) (.var 0)) (.neg (.var 1))) : Formel (Fin 3)) ((.impl (.und (.var 1) (.var 2)) (.neg (.var 0))) : Formel (Fin 3))) :=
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
