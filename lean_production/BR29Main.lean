import Ramsey
import BR29Terminal

-- Pure Lean 4.36.0 Formalization of BR(2, 9) <= 37
-- Pure Init/Std formalization verified via kernel reduction.

theorem br_2_9_le_37 : BipartiteRamseyLe 9 37 :=
  BR29Terminal.br_2_9_le_37

namespace BR29Bridge

def pad {n : Nat} (c : Fin n → Fin n → Bool) : Matrix := fun r s =>
  if hr : r < n then
    if hs : s < n then c ⟨r, hr⟩ ⟨s, hs⟩ else false
  else false

theorem pad_eq {n : Nat} (c : Fin n → Fin n → Bool) (r s : Fin n) :
    pad c r.val s.val = c r s := by
  simp [pad, r.isLt, s.isLt]

theorem enumerate {n t : Nat} {s : List Nat} (h : Selection n t s) :
    ∃ f : Fin t → Fin n, Function.Injective f ∧ ∀ i, (f i).val ∈ s := by
  have lt (i : Fin t) : i.val < s.length := h.2.1.symm ▸ i.isLt
  have mem (i : Fin t) := List.getElem_mem (l := s) (lt i)
  refine ⟨fun i => ⟨s[i.val]'(lt i), List.mem_range.mp (h.2.2 (mem i))⟩, ?_, mem⟩
  intro i j eq
  have e : s[i.val]'(lt i) = s[j.val]'(lt j) := congrArg Fin.val eq
  have pw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp h.1)
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with a | a | a
  · exact False.elim (pw _ _ (lt i) (lt j) a e)
  · exact a
  · exact False.elim (pw _ _ (lt j) (lt i) a e.symm)

theorem fin_of_le {t N : Nat} (h : BipartiteRamseyLe t N) :
    ∀ c : Fin N → Fin N → Bool,
      (∃ r s j k : Fin N, r ≠ s ∧ j ≠ k ∧
        c r j = true ∧ c r k = true ∧ c s j = true ∧ c s k = true) ∨
      (∃ rows cols : Fin t → Fin N, Function.Injective rows ∧ Function.Injective cols ∧
        ∀ i j, c (rows i) (cols j) = false) := by
  intro c
  apply Classical.byContradiction
  intro hneither
  apply h.2 (pad c)
  constructor
  · rintro ⟨R, C, hR, hC, hred⟩
    obtain ⟨r, ir, mr⟩ := enumerate hR
    obtain ⟨j, ij, mj⟩ := enumerate hC
    have hne : (0 : Fin 2) ≠ 1 := by decide
    apply hneither
    left
    refine ⟨r 0, r 1, j 0, j 1, fun e => hne (ir e), fun e => hne (ij e), ?_, ?_, ?_, ?_⟩
    · rw [← pad_eq c]; exact hred _ (mr 0) _ (mj 0)
    · rw [← pad_eq c]; exact hred _ (mr 0) _ (mj 1)
    · rw [← pad_eq c]; exact hred _ (mr 1) _ (mj 0)
    · rw [← pad_eq c]; exact hred _ (mr 1) _ (mj 1)
  · rintro ⟨R, C, hR, hC, hblue⟩
    obtain ⟨rows, irows, mrows⟩ := enumerate hR
    obtain ⟨cols, icols, mcols⟩ := enumerate hC
    apply hneither
    right
    refine ⟨rows, cols, irows, icols, fun i j => ?_⟩
    rw [← pad_eq c]
    exact hblue _ (mrows i) _ (mcols j)

end BR29Bridge

theorem br_2_9_le_37_fin :
    ∀ c : Fin 37 → Fin 37 → Bool,
      (∃ r s j k : Fin 37, r ≠ s ∧ j ≠ k ∧ c r j = true ∧ c r k = true ∧ c s j = true ∧ c s k = true) ∨
      (∃ rows cols : Fin 9 → Fin 37, Function.Injective rows ∧ Function.Injective cols ∧
        ∀ i j, c (rows i) (cols j) = false) :=
  BR29Bridge.fin_of_le br_2_9_le_37

#check @br_2_9_le_37
#check @br_2_9_le_37_fin
#print axioms br_2_9_le_37
#print axioms br_2_9_le_37_fin
