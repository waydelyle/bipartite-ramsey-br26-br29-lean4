import Ramsey
import BR29Main
import BR29Lower34
import BR26Lower
import BR26Upper21
import BR26Upper20Square

-- Unified Pure Init/Std Lean 4.36.0 Production Theorems for Bipartite Ramsey Bounds
-- The order-20 implication requires exclusion of the 18 by 13 rectangle.

theorem main_br_2_9_le_37 : BipartiteRamseyLe 9 37 :=
  br_2_9_le_37

theorem main_br_2_9_le_37_fin :
    ∀ c : Fin 37 → Fin 37 → Bool,
      (∃ r s j k : Fin 37, r ≠ s ∧ j ≠ k ∧ c r j = true ∧ c r k = true ∧ c s j = true ∧ c s k = true) ∨
      (∃ rows cols : Fin 9 → Fin 37, Function.Injective rows ∧ Function.Injective cols ∧
        ∀ i j, c (rows i) (cols j) = false) :=
  br_2_9_le_37_fin

theorem main_br_2_9_ge_34 : BipartiteRamseyGe 9 34 :=
  br_2_9_ge_34

theorem main_br_2_9_ge_34_fin :
    ∃ c : Fin 33 → Fin 33 → Bool,
      ¬ (∃ r s : Fin 2 → Fin 33,
          (∀ i j, i ≠ j → r i ≠ r j) ∧
          (∀ i j, i ≠ j → s i ≠ s j) ∧
          ∀ i j, c (r i) (s j) = true) ∧
      ¬ (∃ r s : Fin 9 → Fin 33,
          (∀ i j, i ≠ j → r i ≠ r j) ∧
          (∀ i j, i ≠ j → s i ≠ s j) ∧
          ∀ i j, c (r i) (s j) = false) :=
  br_2_9_ge_34_fin

theorem main_br_2_6_le_21 : BipartiteRamseyLe 6 21 :=
  br_2_6_le_21

theorem main_br_2_6_le_21_fin :
    ∀ c : Fin 21 → Fin 21 → Bool,
      (∃ r s j k : Fin 21, r ≠ s ∧ j ≠ k ∧ c r j = true ∧ c r k = true ∧ c s j = true ∧ c s k = true) ∨
      (∃ rows cols : Fin 6 → Fin 21, Function.Injective rows ∧ Function.Injective cols ∧
        ∀ i j, c (rows i) (cols j) = false) :=
  BR29Bridge.fin_of_le br_2_6_le_21

theorem main_br_2_6_ge_19 : BipartiteRamseyGe 6 19 :=
  br_2_6_ge_19

theorem main_br_2_6_le_20_of_rect1813
    (h1813 : ∀ M, ¬ IsValidMatrix 18 13 4 6 M) : BipartiteRamseyLe 6 20 :=
  br_2_6_le_20_of_rect1813 h1813

theorem main_br_2_6_le_20_of_rect1813_fin
    (h1813 : ∀ M, ¬ IsValidMatrix 18 13 4 6 M) :
    ∀ c : Fin 20 → Fin 20 → Bool,
      (∃ r s j k : Fin 20, r ≠ s ∧ j ≠ k ∧ c r j = true ∧ c r k = true ∧ c s j = true ∧ c s k = true) ∨
      (∃ rows cols : Fin 6 → Fin 20, Function.Injective rows ∧ Function.Injective cols ∧
        ∀ i j, c (rows i) (cols j) = false) :=
  BR29Bridge.fin_of_le (br_2_6_le_20_of_rect1813 h1813)

#print axioms main_br_2_9_le_37
#print axioms main_br_2_9_le_37_fin
#print axioms main_br_2_9_ge_34
#print axioms main_br_2_9_ge_34_fin
#print axioms main_br_2_6_le_21
#print axioms main_br_2_6_le_21_fin
#print axioms main_br_2_6_ge_19
#print axioms main_br_2_6_le_20_of_rect1813
#print axioms main_br_2_6_le_20_of_rect1813_fin
