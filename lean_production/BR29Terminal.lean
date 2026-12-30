import Ramsey
import Counting
import FlowDual
import BR29Cert
set_option maxHeartbeats 1000000

namespace BR29Terminal

open FlowDual

theorem min_deg_six (hUnsat3632 : Bound 36 32 8 9 10000)
    {M : Matrix} {R C : L} (u : R.length = 37) (v : C.length = 37) (h : Good M R C 9 9) :
    ∀ x ∈ R, 6 ≤ deg M C x := by
  intro x hx
  by_cases hlt : deg M C x < 6
  · exfalso
    have hsplit := splitCols M C x
    rw [v] at hsplit
    let R' := R.erase x
    let B := blueCols M C x
    let C' := B.take 32
    have hR' : R'.length = 36 := by rw [List.length_erase_of_mem hx, u]
    have hB : 32 ≤ B.length := by change 32 ≤ (blueCols M C x).length; omega
    have hC' : C'.length = 32 := by rw [List.length_take, Nat.min_eq_left hB]
    have hdrop : Good M R' B 8 9 := h.drop (by decide) hx
    have hres : Good M R' C' 8 9 := hdrop.restrict (List.Sublist.refl _) (List.take_sublist 32 B)
    have hlo : 10000 ≤ E M R' C' := hUnsat3632 M R' C' hR' hC' hres
    have hhi : E M R' C' ≤ R'.length * C'.length := E_le_mul M R' C'
    rw [hR', hC'] at hhi
    omega
  · omega

theorem max_deg_seven {M : Matrix} {R C : L} (u : R.length = 37)
    (h : Good M R C 9 9) (hcol : ∀ y ∈ C, 6 ≤ deg (tr M) R y) :
    ∀ x ∈ R, deg M C x ≤ 7 := by
  intro x hx
  have hlo : deg M C x * 6 ≤ lost M R C x :=
    Nat.le_trans (Nat.le_max_right _ _) (lost_ge_mul_opp hx hcol)
  have hhi : lost M R C x ≤ deg M C x + (R.length - 1) := h.lostCap hx
  rw [u] at hhi
  omega

theorem sum_six_seven {S : L} {f : Nat → Nat} (h : ∀ x ∈ S, 6 ≤ f x ∧ f x ≤ 7) :
    tot S f = 6 * S.length + (S.filter (fun x => decide (f x = 7))).length := by
  have heq : tot S f = tot S (fun x => 6 + if decide (f x = 7) then 1 else 0) := by
    apply tot_congr
    intro x hx
    obtain ⟨h6, h7⟩ := h x hx
    by_cases hfx : f x = 7
    · simp [hfx]
    · simp [hfx]; omega
  rw [heq, tot_add, tot_const, tot_ones, Nat.mul_comm]

theorem sum_sq_six_seven {S : L} {f : Nat → Nat} (h : ∀ x ∈ S, 6 ≤ f x ∧ f x ≤ 7) :
    tot S (fun x => f x * f x) =
      36 * S.length + 13 * (S.filter (fun x => decide (f x = 7))).length := by
  have heq : tot S (fun x => f x * f x) =
      tot S (fun x => 36 + 13 * if decide (f x = 7) then 1 else 0) := by
    apply tot_congr
    intro x hx
    obtain ⟨h6, h7⟩ := h x hx
    by_cases hfx : f x = 7
    · simp [hfx]
    · have hfx6 : f x = 6 := by omega
      simp [hfx6]
  rw [heq, tot_add, tot_const, tot_mul, tot_ones, Nat.mul_comm S.length 36]

theorem terminalGap (k : Nat) (hk : k ≤ 17) :
    37 * (24 + k) + (19 - k) * k + 2 ≤ 36 * 37 + 13 * k := by
  have all : (List.range 18).all (fun i =>
    decide (37 * (24 + i) + (19 - i) * i + 2 ≤ 36 * 37 + 13 * i)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all k (List.mem_range.mpr (by omega)))

theorem br_2_9_le_37_of_premises
    (hCap37 : Cap 37 37 239)
    (hUnsat3632 : Bound 36 32 8 9 10000)
    (hLb3631 : Bound 36 31 8 9 198) :
    BipartiteRamseyLe 9 37 := by
  refine ⟨by decide, ?_⟩
  intro M hvalid
  let R := List.range 37
  let C := List.range 37
  have u : R.length = 37 := List.length_range
  have v : C.length = 37 := List.length_range
  have hg : Good M R C 9 9 := good_of_valid hvalid
  have hRmin : ∀ x ∈ R, 6 ≤ deg M C x := min_deg_six hUnsat3632 u v hg
  have hCmin : ∀ y ∈ C, 6 ≤ deg (tr M) R y := min_deg_six hUnsat3632 v u hg.flip
  have hRmax : ∀ x ∈ R, deg M C x ≤ 7 := max_deg_seven u hg hCmin
  have hCmax : ∀ y ∈ C, deg (tr M) R y ≤ 7 := max_deg_seven v hg.flip hRmin
  have hRband : ∀ x ∈ R, 6 ≤ deg M C x ∧ deg M C x ≤ 7 := fun x hx => ⟨hRmin x hx, hRmax x hx⟩
  have hCband : ∀ y ∈ C, 6 ≤ deg (tr M) R y ∧ deg (tr M) R y ≤ 7 := fun y hy => ⟨hCmin y hy, hCmax y hy⟩
  let k := (R.filter (fun x => decide (deg M C x = 7))).length
  let kC := (C.filter (fun y => decide (deg (tr M) R y = 7))).length
  have hER : E M R C = 222 + k := by
    have hsum := sum_six_seven hRband
    rw [u] at hsum
    exact hsum
  have hEC : E (tr M) C R = 222 + kC := by
    have hsum := sum_six_seven hCband
    rw [v] at hsum
    exact hsum
  have hkEq : kC = k := by
    have := Etr M R C
    omega
  have hEcap : E M R C ≤ 239 := hCap37 9 9 M R C u v hg
  have hkLe : k ≤ 17 := by omega
  have hRowLost : ∀ x ∈ R,
      lost M R C x ≤ (24 + k) + (19 - k) * (if decide (deg M C x = 7) then 1 else 0) := by
    intro x hx
    obtain ⟨h6, h7⟩ := hRband x hx
    by_cases hdx : deg M C x = 7
    · simp only [hdx, decide_true, ↓reduceIte, Nat.mul_one]
      have hlc := hg.lostCap hx
      rw [u, hdx] at hlc
      omega
    · have hdx6 : deg M C x = 6 := by omega
      simp only [hdx, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
      have hR' : (R.erase x).length = 36 := by rw [List.length_erase_of_mem hx, u]
      have hB' : (blueCols M C x).length = 31 := by
        have := splitCols M C x
        rw [v, hdx6] at this
        omega
      have hres : 198 ≤ E M (R.erase x) (blueCols M C x) :=
        hLb3631 M (R.erase x) (blueCols M C x) hR' hB' (hg.drop (by decide) hx)
      have hsp := residualSplit (M := M) (C := C) hx
      omega
  have hLostUpper : tot R (lost M R C) ≤ 37 * (24 + k) + (19 - k) * k := by
    have hle := tot_le hRowLost
    rw [tot_add, tot_const, tot_mul, tot_ones, u] at hle
    exact hle
  have hLostExact : tot R (lost M R C) = 36 * 37 + 13 * k := by
    rw [mass, sum_sq_six_seven hCband, v]
    change 36 * 37 + 13 * kC = 36 * 37 + 13 * k
    rw [hkEq]
  have hGap := terminalGap k hkLe
  omega

theorem br_2_9_le_37 : BipartiteRamseyLe 9 37 :=
  br_2_9_le_37_of_premises
    BR29Cert.cap_37_37_le_239
    BR29Cert.bound_36_32_8_9_unsat
    BR29Cert.bound_36_31_8_9_ge_198

end BR29Terminal
