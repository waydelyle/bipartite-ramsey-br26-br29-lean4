import Ramsey
import Counting
import FlowDual
import BR29Cert

open FlowDual BR29Tables BR29Cert
namespace BR26
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
private theorem readBound (m n a b w : Nat) (h : getLbFn lbFn m n a b = w) :
    Bound m n a b w := h ▸ lbs_valid m n a b
theorem r20_18 : Bound 20 18 5 6 10000 := readBound _ _ _ _ _ (by decide +kernel)
theorem r19_14 : Bound 19 14 4 6 10000 := readBound _ _ _ _ _ (by decide +kernel)
theorem r20_17 : Bound 20 17 5 6 83 := readBound _ _ _ _ _ (by decide +kernel)

theorem r19_18 : Bound 19 18 5 6 10000 := readBound _ _ _ _ _ (by decide +kernel)
abbrev F := Fin 4
def tup (a b c d : F) (i : F) : F := if i = 0 then a else if i = 1 then b else if i = 2 then c else d
def good (p : F → F) := ∀ i, p i ≠ i ∧ ∀ j, p i = p j → i = j
def cross (p q : F → F) := ∃ i j, i ≠ j ∧ p i = q j ∧ p j = q i
instance (p : F → F) : Decidable (good p) := by unfold good; infer_instance
instance (p q : F → F) : Decidable (cross p q) := by unfold cross; infer_instance
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
-- Both orders use no matrix search in the square endgame, with a kernel-checked finite derangement lemma.
private theorem derangements :
    ∀ a b c d : F, let p := tup a b c d
    good p → ¬ cross id p →
    ∀ u v w x : F, let q := tup u v w x
    good q → (∀ i, p i ≠ q i) → cross id q ∨ cross p q := by decide +kernel

private theorem expand (p : F → F) : tup (p 0) (p 1) (p 2) (p 3) = p := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
  rcases h with rfl|rfl|rfl|rfl <;> rfl

-- With one matching normalized to the identity, the A4 argument reduces
-- to two pointwise distinct derangements. A cross is a shared unordered pair.
theorem sharedPair (p q : F → F) (hp : good p) (hq : good q) (ne : ∀ i, p i ≠ q i) :
    cross id p ∨ cross id q ∨ cross p q := by
  by_cases h : cross id p
  · exact .inl h
  have t := derangements (p 0) (p 1) (p 2) (p 3)
  rw [expand] at t
  have u := t hp h (q 0) (q 1) (q 2) (q 3)
  rw [expand] at u
  exact .inr (u hq ne)

variable {M : Matrix} {R C S T U V A B : L} {i j k n : Nat}

theorem pick (h : 0 < R.length) : ∃ x, x ∈ R := List.length_pos_iff_exists_mem.mp h

theorem pick2 (d : R.Nodup) (h : 2 ≤ R.length) : ∃ x ∈ R, ∃ y ∈ R, x ≠ y := by
  obtain ⟨x,hx⟩ := pick (show 0 < R.length by omega)
  obtain ⟨y,hy⟩ := pick (show 0 < (R.erase x).length by rw [List.length_erase_of_mem hx]; omega)
  exact ⟨x,hx,y,List.erase_subset hy, (d.mem_erase_iff.mp hy).1.symm⟩

theorem one (d : R.Nodup) (h : ∀ x ∈ R, ∀ y ∈ R, x = y) : R.length ≤ 1 := by
  apply Classical.byContradiction
  intro hh
  obtain ⟨x,hx,y,hy,ne⟩ := pick2 d (by omega)
  exact ne (h x hx y hy)

theorem upper {f : Nat → Nat} (h : ∀ x ∈ R, f x ≤ n) : tot R f ≤ R.length * n :=
  by rw [← tot_const]; exact tot_le h

theorem lower {f : Nat → Nat} (h : ∀ x ∈ R, n ≤ f x) : R.length * n ≤ tot R f := by
  rw [← tot_const]
  exact tot_le h

theorem uniform {f : Nat → Nat} (h : ∀ x ∈ R, f x = n) : tot R f = R.length * n :=
  (tot_congr (g := fun _ => n) h).trans (tot_const _ _)

theorem tight {f : Nat → Nat} (h : ∀ x ∈ R, f x ≤ n) (e : R.length * n ≤ tot R f)
    (hi : i ∈ R) : f i = n := by
  have u := upper (R := R.erase i) (f := f) (n := n) fun x hx => h x (List.erase_subset hx)
  rw [List.length_erase_of_mem hi, Nat.sub_mul, Nat.one_mul] at u
  have := h i hi
  rw [tot_erase hi] at e
  have p := Nat.mul_le_mul_right n (show 1 ≤ R.length from List.length_pos_iff_exists_mem.mpr ⟨i,hi⟩)
  rw [Nat.one_mul] at p
  omega

theorem fsum (R : L) (p : Nat → Bool) (f : Nat → Nat) :
    tot R f = tot (R.filter p) f + tot (R.filter fun x => !p x) f := by
  simpa [tot] using ((List.filter_append_perm p R).map f).sum_nat.symm

theorem subdeg (d : A.Nodup) (s : A ⊆ C) : deg M A i ≤ deg M C i := by
  unfold deg
  apply (d.sublist List.filter_sublist).length_le_of_subset
  intro j hj
  exact List.mem_filter.mpr ⟨s (List.mem_filter.mp hj).1,(List.mem_filter.mp hj).2⟩

theorem dpos (hi : j ∈ C) (h : M i j = true) : 0 < deg M C i :=
  List.length_pos_iff_exists_mem.mpr ⟨j,List.mem_filter.mpr ⟨hi,h⟩⟩

theorem hit (h : 0 < deg M C i) : ∃ j ∈ C, M i j = true := by
  obtain ⟨j,hj⟩ := pick h
  exact ⟨j,List.mem_filter.mp hj⟩

theorem unique (_d : C.Nodup) (h : deg M C i ≤ 1)
    (u : j ∈ C) (v : k ∈ C) (x : M i j = true) (y : M i k = true) : j = k := by
  by_cases e : j = k
  · exact e
  have q : [j,k] ⊆ C.filter (M i) := by simp [u,v,x,y]
  have := (show [j,k].Nodup by simp [e]).length_le_of_subset q
  simp [deg] at h
  simp at this
  omega

theorem avoid (d : C.Nodup) (hc : C.length = 4) (x y : Nat) :
    ∃ D : L, D.Nodup ∧ D.length = 2 ∧ D ⊆ C ∧ ∀ z ∈ D, z ≠ x ∧ z ≠ y := by
  let A := (C.erase x).erase y
  have la : 2 ≤ A.length := by
    have l (s : L) (i : Nat) : s.length ≤ (s.erase i).length + 1 := by
      by_cases e : i ∈ s
      · rw [List.length_erase_of_mem e]; omega
      · rw [List.erase_of_not_mem e]; omega
    have := l C x
    have := l (C.erase x) y
    unfold A
    omega
  refine ⟨A.take 2, ((d.erase x).erase y).sublist (List.take_sublist ..),
    by rw [List.length_take,Nat.min_eq_left la], ?_, ?_⟩
  · exact (List.take_subset ..).trans (List.erase_subset.trans List.erase_subset)
  · intro z hz
    have m := (d.erase x).mem_erase_iff.mp (List.take_subset 2 A hz)
    exact ⟨(d.mem_erase_iff.mp m.2).1,m.1⟩


def lows (M : Matrix) (R C : L) := R.filter fun i => decide (deg M C i ≤ 4)
def highs (M : Matrix) (R C : L) := R.filter fun i => !(decide (deg M C i ≤ 4))
@[simp] theorem lowmem : i ∈ lows M R C ↔ i ∈ R ∧ deg M C i ≤ 4 := by simp [lows]
@[simp] theorem highmem : i ∈ highs M R C ↔ i ∈ R ∧ 4 < deg M C i := by simp [highs]
theorem parts (M R C) : (lows M R C).length + (highs M R C).length = R.length :=
  by simpa [lows, highs] using (List.filter_append_perm (fun i => decide (deg M C i ≤ 4)) R).length_eq
theorem lsplit (M R C i) :
    deg M (lows (tr M) C R) i + deg M (highs (tr M) C R) i = deg M C i := by
  have h := fsum C (fun j => decide (deg (tr M) R j ≤ 4)) (fun j => if M i j then 1 else 0)
  simp only [tot_ones] at h
  exact h.symm

def Impossible (m n a b : Nat) := ∀ (M : Matrix) (R C : L),
  R.length = m → C.length = n → Good M R C a b → False
theorem impossibleOfBound {m a b} (h : Bound m n a b 10000) (lt : m*n < 10000) :
    Impossible m n a b := by
  intro M R C r c g
  have u := E_le_mul M R C
  rw [r,c] at u
  exact Nat.not_le_of_gt lt (Nat.le_trans (h _ _ _ r c g) u)

theorem fewer {a b m} (g : Good M R C a b) (r : R.length = m)
    (h : Impossible m n a b) : C.length < n := by
  apply Classical.byContradiction
  intro z
  exact h M R (C.take n) r (by rw [List.length_take,Nat.min_eq_left (by omega)])
    (g.restrict (.refl _) (List.take_sublist ..))

structure Sq (M : Matrix) (R C : L) (n : Nat) : Prop where
  g : Good M R C 6 6
  r : R.length = n
  c : C.length = n
  small : Impossible (n-1) 18 5 6
  pair : Impossible (n-2) (n-7) 4 6
  size : n = 20 ∨ n = 21

namespace Sq
variable (s : Sq M R C n)
include s
theorem flip : Sq (tr M) C R n := ⟨s.g.flip,s.c,s.r,s.small,s.pair,s.size⟩
theorem mindeg (hi : i ∈ R) : n - 17 ≤ deg M C i := by
  have := fewer (s.g.drop (by decide) hi) (by rw [List.length_erase_of_mem hi,s.r]) s.small
  have := splitCols M C i
  have := s.c
  omega

theorem union8 (hi : i ∈ R) (hk : k ∈ R) (ne : i ≠ k) :
    8 ≤ deg M C i + deg M (blueCols M C i) k := by
  have m := (List.mem_erase_of_ne ne.symm).mpr hk
  have u := fewer ((s.g.drop (by decide) hi).drop (by decide) m)
    (by rw [List.length_erase_of_mem m,List.length_erase_of_mem hi,s.r]; omega) s.pair
  have := splitCols M C i
  have := splitCols M (blueCols M C i) k
  have := s.c
  have := s.size
  omega

theorem common (hi : i ∈ R) (hk : k ∈ R) (ne : i ≠ k)
    (hj : j ∈ C) (a : M i j = true) (b : M k j = true) : 9 ≤ deg M C i + deg M C k := by
  have z := fsum C (M i) (fun j => if M k j then 1 else 0)
  simp only [tot_ones] at z
  have p := dpos (List.mem_filter.mpr ⟨hj,a⟩) b
  have := s.union8 hi hk ne
  unfold deg blueCols at *
  omega

theorem lowCap (hi : i ∈ R) : deg M (lows (tr M) C R) i ≤ 1 := by
  apply one ((s.g.cols.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx y hy
  obtain ⟨hx,ax⟩ := List.mem_filter.mp hx
  obtain ⟨hy,ay⟩ := List.mem_filter.mp hy
  obtain ⟨hx,dx⟩ := lowmem.mp hx
  obtain ⟨hy,dy⟩ := lowmem.mp hy
  apply Classical.byContradiction
  intro ne
  have := s.flip.common hx hy ne hi ax ay
  omega

theorem loss (_hi : i ∈ R) : 5 * deg M C i ≤ lost M R C i + (22-n)*deg M (lows (tr M) C R) i := by
  let p := fun j => decide (deg (tr M) R j ≤ 4)
  let A := C.filter (M i)
  have q : (A.filter p).length = deg M (lows (tr M) C R) i := by
    simp [A,p,deg,lows,List.filter_filter,Bool.and_comm]
  have w := lower (R := A.filter p) (f := deg (tr M) R) (n := n-17)
    fun j hj => s.flip.mindeg (List.mem_filter.mp (List.mem_filter.mp hj).1).1
  have v := lower (R := A.filter fun j => !p j) (f := deg (tr M) R) (n := 5)
    fun j hj => by change 4 < _; simpa [p] using (List.mem_filter.mp hj).2
  have e : (A.filter p).length + (A.filter fun j => !p j).length = deg M C i := by
    simpa [deg,A] using (List.filter_append_perm p A).length_eq
  change _ ≤ tot A _ + _
  rw [fsum A p,← q]
  rcases s.size with h|h <;> subst n <;> omega

theorem maxdeg (hi : i ∈ R) : deg M C i ≤ 5 := by
  have := s.lowCap hi
  have u := s.g.lostCap hi
  rw [s.r] at u
  have v := s.loss hi
  rcases s.size with h|h <;> subst n <;> omega

theorem four (hi : i ∈ R) : 4 ≤ deg M C i := by
  have := s.size
  have := s.mindeg hi
  obtain ⟨j,hj,a⟩ := hit (show 0 < deg M C i by omega)
  have p := s.flip.mindeg hj
  obtain ⟨x,hx,y,hy,ne⟩ := pick2 (s.g.rows.sublist (List.filter_sublist (p := tr M j)))
    (show 2 ≤ deg (tr M) R j by omega)
  obtain ⟨x',b⟩ := List.mem_filter.mp hx
  obtain ⟨y',c⟩ := List.mem_filter.mp hy
  have := s.maxdeg x'
  have := s.maxdeg y'
  by_cases t : i = x
  · have := s.common hi y' (t.symm ▸ ne) hj a c
    omega
  · have := s.common hi x' t hj a b
    omega

theorem count : E M R C + (lows M R C).length = 5*n := by
  have u := uniform (R := lows M R C) (f := deg M C) (n := 4) fun i hi => by
    obtain ⟨hi,d⟩ := lowmem.mp hi
    exact Nat.le_antisymm d (s.four hi)
  have v := uniform (R := highs M R C) (f := deg M C) (n := 5) fun i hi => by
    obtain ⟨hi,d⟩ := highmem.mp hi
    exact Nat.le_antisymm (s.maxdeg hi) d
  have w : E M R C = tot (lows M R C) (deg M C) + tot (highs M R C) (deg M C) :=
    fsum R _ _
  have := parts M R C
  have := s.r
  omega

theorem balanced : (lows M R C).length = (lows (tr M) C R).length := by
  have := s.count
  have := s.flip.count
  have := Etr M R C
  omega
end Sq


def P (M : Matrix) (R C : L) (i : Nat) := deg M C i = 5 ∧ deg M (lows (tr M) C R) i = 0
def perfect (M : Matrix) (R C : L) := (highs M R C).filter fun i =>
  !(decide (0 < deg M (lows (tr M) C R) i))
def poor (M : Matrix) (R C : L) := (highs M R C).filter fun i =>
  decide (0 < deg M (lows (tr M) C R) i)

namespace Sq
variable (s : Sq M R C 21)
include s
theorem deficit (hi : i ∈ lows M R C) :
    (lows M R C).length + 1 ≤ 3 + deg M (lows (tr M) C R) i := by
  obtain ⟨hi,d⟩ := lowmem.mp hi
  have := s.four hi
  have := s.loss hi
  have e := splitCols M C i
  rw [s.c] at e
  have := r20_17 _ _ _ (by rw [List.length_erase_of_mem hi,s.r]) (by omega)
    (s.g.drop (by decide) hi)
  have := residualSplit (M := M) (C := C) hi
  have := s.count
  omega

theorem few : (lows M R C).length ≤ 3 := by
  by_cases h : 0 < (lows M R C).length
  · obtain ⟨i,hi⟩ := pick h
    have := s.deficit hi
    have := s.lowCap (lowmem.mp hi).1
    omega
  · omega

theorem poorBound : (poor M R C).length ≤ 9 := by
  let H := highs M R C
  let D := lows (tr M) C R
  have l : (poor M R C).length ≤ E M H D := by
    unfold poor E
    rw [← tot_ones]
    apply tot_le
    intro x _
    simp [D]
    split <;> omega
  rw [← Etr] at l
  have b := upper (R := D) (f := deg (tr M) H) (n := if D.length = 3 then 3 else 4)
    fun j hj => by
      have u := s.flip.deficit hj
      have v := (lowmem.mp hj).2
      have w := lsplit (tr M) C R j
      change D.length + 1 ≤ 3 + deg (tr M) (lows M R C) j at u
      change deg (tr M) (lows M R C) j + deg (tr M) H j = _ at w
      split <;> omega
  have f : D.length ≤ 3 := s.flip.few
  unfold E at l
  split at b <;> omega

theorem perfectBound : 9 ≤ (perfect M R C).length := by
  have u : (poor M R C).length + (perfect M R C).length = (highs M R C).length := by
    unfold poor perfect
    simpa using (List.filter_append_perm (fun i => decide (0 < deg M (lows (tr M) C R) i))
      (highs M R C)).length_eq
  have := s.poorBound
  have := s.few
  have := parts M R C
  have := s.r
  omega

theorem perfectMem (hi : i ∈ perfect M R C) : i ∈ R ∧ P M R C i := by
  obtain ⟨hi,z⟩ := List.mem_filter.mp hi
  obtain ⟨hi,d⟩ := highmem.mp hi
  simp at z
  exact ⟨hi,Nat.le_antisymm (s.maxdeg hi) d,z⟩

theorem neighbor (hi : P M R C i) (hj : j ∈ C) (a : M i j = true) :
    deg (tr M) R j = 5 := by
  have := s.flip.maxdeg hj
  by_cases d : deg (tr M) R j ≤ 4
  · have e := dpos (lowmem.mpr ⟨hj,d⟩) a
    have := hi.2
    omega
  · omega

theorem center : ∃ i ∈ R, ∃ j ∈ C, P M R C i ∧ P (tr M) C R j ∧ M i j = true := by
  apply Classical.byContradiction
  intro z
  let A := perfect M R C
  let B := poor (tr M) C R
  have e : E M A B = A.length * 5 := by
    apply uniform
    intro i hi
    obtain ⟨hi,pi⟩ := s.perfectMem hi
    have sub : C.filter (M i) ⊆ B.filter (M i) := by
      intro j hj
      obtain ⟨hj,a⟩ := List.mem_filter.mp hj
      have d := s.neighbor pi hj a
      have p : 0 < deg (tr M) (lows M R C) j := by
        apply Classical.byContradiction
        intro h
        exact z ⟨i,hi,j,hj,pi,⟨d,by change deg (tr M) (lows M R C) j = 0; omega⟩,a⟩
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨highmem.mpr ⟨hj,by omega⟩,decide_eq_true p⟩,a⟩
    have l : deg M C i ≤ deg M B i := (s.g.cols.sublist List.filter_sublist).length_le_of_subset sub
    have u : deg M B i ≤ deg M C i := subdeg
      ((s.g.cols.sublist List.filter_sublist).sublist List.filter_sublist)
      (List.filter_sublist.subset.trans List.filter_sublist.subset)
    have := pi.1
    omega
  have t := upper (R := B) (f := deg (tr M) A) (n := 4) fun j hj => by
    obtain ⟨hj,p⟩ := List.mem_filter.mp hj
    have d := s.flip.maxdeg (highmem.mp hj).1
    have v : 0 < deg (tr M) (lows M R C) j := of_decide_eq_true p
    have w := lsplit (tr M) C R j
    have u : deg (tr M) A j ≤ deg (tr M) (highs M R C) j :=
      subdeg ((s.g.rows.sublist List.filter_sublist).sublist List.filter_sublist) List.filter_sublist.subset
    change deg (tr M) (lows M R C) j + deg (tr M) (highs M R C) j = _ at w
    omega
  change E (tr M) B A ≤ _ at t
  rw [Etr,e] at t
  have : 9 ≤ A.length := s.perfectBound
  have : B.length ≤ 9 := s.flip.poorBound
  omega
end Sq


abbrev grp (M : Matrix) (V : L) (i : Nat) := V.filter (M i)

-- Row spokes S partition the core columns V. The core rows are U.
structure Side (M : Matrix) (R C S U V : L) (n : Nat) : Prop where
  g : Good M R C 6 6
  sd : S.Nodup
  ud : U.Nodup
  vd : V.Nodup
  sr : S ⊆ R
  ur : U ⊆ R
  vc : V ⊆ C
  sep : ∀ i ∈ U, i ∉ S
  size : ∀ i ∈ S, deg M V i = n
  part : ∀ j ∈ V, deg (tr M) S j = 1
  rest : ∀ i ∈ U, deg M V i + 1 = deg M C i

namespace Side
variable (a : Side M R C S U V n)
include a
theorem apart (hi : i ∈ S) (hk : k ∈ S) (ne : i ≠ k)
    (hj : j ∈ grp M V i) : M k j = false := by
  obtain ⟨v,x⟩ := List.mem_filter.mp hj
  cases h : M k j with
  | false => rfl
  | true => exact False.elim (ne (unique a.sd (Nat.le_of_eq (a.part j v)) hi hk x h))

theorem cap (hi : i ∈ U) (hk : k ∈ S) : deg M (grp M V k) i ≤ 1 := by
  apply one ((a.vd.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx y hy
  obtain ⟨hx,h1⟩ := List.mem_filter.mp hx
  obtain ⟨hy,h2⟩ := List.mem_filter.mp hy
  obtain ⟨vx,h3⟩ := List.mem_filter.mp hx
  obtain ⟨vy,h4⟩ := List.mem_filter.mp hy
  exact a.g.red _ (a.ur hi) _ (a.sr hk) (fun e => a.sep i hi (e.symm ▸ hk)) _
    (a.vc vx) _ (a.vc vy) h1 h2 h3 h4

theorem sum (i : Nat) : tot S (fun k => deg M (grp M V k) i) = deg M V i := by
  have eq (k : Nat) : deg M (grp M V k) i = deg M (grp M V i) k := by
    simp [deg,grp,List.filter_filter,Bool.and_comm]
  rw [tot_congr (g := deg M (grp M V i)) (fun k _ => eq k)]
  change E M S _ = _
  rw [← Etr]
  have u := uniform (R := grp M V i) (f := deg (tr M) S) (n := 1)
    fun j hj => a.part _ (List.mem_filter.mp hj).1
  rw [Nat.mul_one] at u
  exact u

theorem full (hi : i ∈ U) (e : S.length ≤ deg M V i) (hk : k ∈ S) :
    deg M (grp M V k) i = 1 := by
  apply tight (f := fun k => deg M (grp M V k) i) (fun _ h => a.cap hi h) _ hk
  rw [a.sum,Nat.mul_one]
  exact e

theorem single (hi : i ∈ U) (hk : k ∈ S) {x y : Nat}
    (hx : x ∈ grp M V k) (hy : y ∈ grp M V k) (u : M i x = true) (v : M i y = true) :
    x = y := unique (a.vd.sublist List.filter_sublist) (a.cap hi hk) hx hy u v

theorem finish {X Y : L} (hx : X.Nodup) (hy : Y.Nodup) (xs : X ⊆ S) (yu : Y ⊆ U) :
    (X ++ Y).Nodup ∧ X ++ Y ⊆ R := by
  refine ⟨List.nodup_append.mpr ⟨hx,hy,?_⟩,?_⟩
  · intro x h y l eq
    subst x
    exact a.sep y (yu l) (xs h)
  · intro x h
    exact (List.mem_append.mp h).elim (fun t => a.sr (xs t)) (fun t => a.ur (yu t))

theorem disjoint {X Y : L} (hi : i ∈ S) (hk : k ∈ S) (ne : i ≠ k)
    (hx : X.Nodup) (hy : Y.Nodup) (xs : X ⊆ grp M V i) (ys : Y ⊆ grp M V k) :
    (X ++ Y).Nodup ∧ X ++ Y ⊆ V := by
  refine ⟨List.nodup_append.mpr ⟨hx,hy,?_⟩,?_⟩
  · intro x h y l eq
    subst x
    have p := a.apart hi hk ne (xs h)
    have q := (List.mem_filter.mp (ys l)).2
    simp [p] at q
  · intro x h
    exact (List.mem_append.mp h).elim (fun t => (List.mem_filter.mp (xs t)).1)
      (fun t => (List.mem_filter.mp (ys t)).1)
end Side

def Full (M : Matrix) (X Y : L) := ∀ x ∈ X, deg M Y x = 1

theorem reverseFull (a : Side M R C S U V n) (b : Side (tr M) C R T V U n)
    (hi : i ∈ S) (hj : j ∈ T)
    (h : Full M (grp (tr M) U j) (grp M V i)) :
    Full (tr M) (grp M V i) (grp (tr M) U j) := by
  intro x hx
  apply tight (fun y hy => b.cap (List.mem_filter.mp hy).1 hj) _ hx
  change _ ≤ E (tr M) _ _
  rw [Etr]
  have e : E M (grp (tr M) U j) (grp M V i) = _ := uniform h
  rw [e]
  exact Nat.le_of_eq (congrArg (· * 1) ((a.size i hi).trans (b.size j hj).symm))

-- A common column in block i matches x with y.
def Link (M : Matrix) (V : L) (i x y : Nat) :=
  ∃ z ∈ grp M V i, M x z = true ∧ M y z = true

theorem linkInj (a : Side M R C S U V n) (b : Side (tr M) C R T V U n)
    (hi : i ∈ S) (hj : j ∈ T) {x y z : Nat} (hx : x ∈ U)
    (hy : y ∈ grp (tr M) U j) (hz : z ∈ grp (tr M) U j)
    (p : Link M V i x y) (q : Link M V i x z) : y = z := by
  obtain ⟨c,hc,u,v⟩ := p
  obtain ⟨d,hd,w,t⟩ := q
  have e := a.single hx hi hc hd u w
  subst d
  exact b.single (List.mem_filter.mp hc).1 hj hy hz v t

theorem linkNe (a : Side M R C S U V n) (hi : i ∈ S) (hk : k ∈ S) (ne : i ≠ k)
    {x y : Nat} (hx : x ∈ U) (hy : y ∈ U) (xy : x ≠ y)
    (p : Link M V i x y) (q : Link M V k x y) : False := by
  obtain ⟨c,hc,u,v⟩ := p
  obtain ⟨d,hd,w,t⟩ := q
  have e := a.g.red _ (a.ur hx) _ (a.ur hy) xy _ (a.vc (List.mem_filter.mp hc).1)
    _ (a.vc (List.mem_filter.mp hd).1) u w v t
  subst d
  have := a.apart hi hk ne hc
  have := (List.mem_filter.mp hd).2
  simp_all


theorem enum4 (d : A.Nodup) (h : A.length = 4) :
    ∃ f : F → Nat, Function.Injective f ∧ ∀ i, f i ∈ A := by
  have lt (i : F) : i.val < A.length := by rw [h]; exact i.isLt
  refine ⟨fun i => A[i.val]'(lt i), ?_, fun i => List.getElem_mem (lt i)⟩
  intro i j eq
  have pw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp d)
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with a|a|a
  · exact False.elim (pw _ _ (lt i) (lt j) a eq)
  · exact a
  · exact False.elim (pw _ _ (lt j) (lt i) a eq.symm)

theorem onto4 {f : F → Nat} (inj : Function.Injective f) (mem : ∀ i, f i ∈ A)
    (len : A.length = 4) (hx : i ∈ A) : ∃ j, f j = i := by
  apply Classical.byContradiction
  intro z
  have ne (j : F) : i ≠ f j := fun e => z ⟨j,e.symm⟩
  have q (x y : F) (h : x ≠ y) : f x ≠ f y := fun e => h (inj e)
  have d : [i,f 0,f 1,f 2,f 3].Nodup := by
    simp [ne,q 0 1 (by decide),q 0 2 (by decide),q 0 3 (by decide),
      q 1 2 (by decide),q 1 3 (by decide),q 2 3 (by decide)]
  have := d.length_le_of_subset (show [i,f 0,f 1,f 2,f 3] ⊆ A by simp [hx,mem])
  simp [len] at this

theorem matching (a : Side M R C S U V 4) (b : Side (tr M) C R T V U 4)
    (hi : i ∈ S) (hj : j ∈ T) (hk : k ∈ T)
    (f : F → Nat) (fi : Function.Injective f) (fm : ∀ t, f t ∈ grp (tr M) U j)
    (p : Full M (grp (tr M) U j) (grp M V i))
    (q : Full M (grp (tr M) U k) (grp M V i)) :
    ∃ g : F → Nat, Function.Injective g ∧ (∀ t, g t ∈ grp (tr M) U k) ∧
      ∀ t, Link M V i (f t) (g t) := by
  have ex (t : F) : ∃ y ∈ grp (tr M) U k, Link M V i (f t) y := by
    obtain ⟨z,hz,w⟩ := hit (show 0 < deg M (grp M V i) (f t) by rw [p _ (fm t)]; decide)
    obtain ⟨y,hy,v⟩ := hit (show 0 < deg (tr M) (grp (tr M) U k) z by
      rw [reverseFull a b hi hk q _ hz]; decide)
    exact ⟨y,hy,z,hz,w,v⟩
  obtain ⟨g,hg⟩ := Classical.skolem.mp ex
  refine ⟨g,?_,fun t => (hg t).1,fun t => (hg t).2⟩
  intro x y e
  obtain ⟨c,hc,u,v⟩ := (hg x).2
  obtain ⟨d,hd,w,t⟩ := (hg y).2
  rw [← e] at t
  exact fi (linkInj a b hi hj (List.mem_filter.mp (hg x).1).1 (fm x) (fm y)
    ⟨c,hc,v,u⟩ ⟨d,hd,t,w⟩)

def Swap (M : Matrix) (V A B : L) (i j : Nat) :=
  ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧
    Link M V i x u ∧ Link M V i y v ∧ Link M V j x v ∧ Link M V j y u

theorem swapOfCross {f g : F → Nat} {p q : F → F}
    (fi : Function.Injective f) (fm : ∀ t, f t ∈ A) (gi : Function.Injective g) (gm : ∀ t, g t ∈ B)
    (pi : Function.Injective p) (l : ∀ t, Link M V i (f t) (g (p t)))
    (r : ∀ t, Link M V j (f t) (g (q t))) (h : cross p q) : Swap M V A B i j := by
  obtain ⟨x,y,ne,e,d⟩ := h
  refine ⟨_,fm x,_,fm y,fun t => ne (fi t),_,gm (p x),_,gm (p y),
    fun t => ne (pi (gi t)),l x,l y,?_,?_⟩
  · rw [d]; exact r x
  · rw [e]; exact r y

theorem getSwap (a : Side M R C S U V 4) (b : Side (tr M) C R T V U 4)
    (hj : j ∈ T) (hk : k ∈ T) (jk : j ≠ k)
    (h : 3 ≤ A.length) (ad : A.Nodup) (asub : A ⊆ S)
    (blocks : ∀ i ∈ A, Full M (grp (tr M) U j) (grp M V i) ∧
      Full M (grp (tr M) U k) (grp M V i)) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ Swap M V (grp (tr M) U j) (grp (tr M) U k) u v := by
  obtain ⟨r,hr⟩ := pick (show 0 < A.length by omega)
  obtain ⟨s,hs,t,ht,st⟩ := pick2 (ad.erase r) (by rw [List.length_erase_of_mem hr]; omega)
  obtain ⟨sr,hs⟩ := ad.mem_erase_iff.mp hs
  obtain ⟨tr',ht⟩ := ad.mem_erase_iff.mp ht
  obtain ⟨f,fi,fm⟩ := enum4 (b.vd.sublist List.filter_sublist) (b.size j hj)
  obtain ⟨g,gi,gm,gl⟩ := matching a b (asub hr) hj hk f fi fm (blocks _ hr).1 (blocks _ hr).2
  have distinct (x y : F) : f x ≠ g y := by
    intro e
    have m := b.apart hj hk jk (fm x)
    rw [e] at m
    have v := (List.mem_filter.mp (gm y)).2
    simp [m] at v
  have aux (u : Nat) (hu : u ∈ A) (ne : u ≠ r) :
      ∃ p : F → F, good p ∧ ∀ x, Link M V u (f x) (g (p x)) := by
    obtain ⟨l,li,lm,ll⟩ := matching a b (asub hu) hj hk f fi fm (blocks _ hu).1 (blocks _ hu).2
    obtain ⟨p,hp⟩ := Classical.skolem.mp (fun x => onto4 gi gm (b.size k hk) (lm x))
    have lp (x) : Link M V u (f x) (g (p x)) := by rw [hp]; exact ll x
    refine ⟨p,fun x => ⟨?_,?_⟩,lp⟩
    · intro e
      have w := lp x
      rw [e] at w
      exact linkNe a (asub hu) (asub hr) ne (List.mem_filter.mp (fm x)).1
        (List.mem_filter.mp (gm x)).1 (distinct x x) w (gl x)
    · intro y e
      apply li
      rw [← hp,← hp,e]
  obtain ⟨p,hp,lp⟩ := aux s hs sr
  obtain ⟨q,hq,lq⟩ := aux t ht tr'
  have pq (x) : p x ≠ q x := by
    intro e
    have w := lp x
    rw [e] at w
    exact linkNe a (asub hs) (asub ht) st (List.mem_filter.mp (fm x)).1
      (List.mem_filter.mp (gm (q x))).1 (distinct _ _) w (lq x)
  rcases sharedPair p q hp hq pq with z|z|z
  · exact ⟨_,asub hr,_,asub hs,sr.symm,swapOfCross fi fm gi gm (p := id) (q := p)
      (fun _ _ e => e) gl lp z⟩
  · exact ⟨_,asub hr,_,asub ht,tr'.symm,swapOfCross fi fm gi gm (p := id) (q := q)
      (fun _ _ e => e) gl lq z⟩
  · exact ⟨_,asub hs,_,asub ht,st,swapOfCross fi fm gi gm
      (fun {x y} => (hp x).2 y) lp lq z⟩


def Zero (M : Matrix) (X Y : L) := ∀ x ∈ X, ∀ y ∈ Y, M x y = false

theorem blueBox (a : Side M R C S U V n) (b : Side (tr M) C R T V U n)
    {X Y D H : L} (dx : X.Nodup) (dy : Y.Nodup) (dd : D.Nodup) (dh : H.Nodup)
    (sx : X ⊆ S) (sy : Y ⊆ T) (sd : D ⊆ U) (sh : H ⊆ V)
    (lx : X.length + D.length = 6) (ly : Y.length + H.length = 6)
    (p : Zero M X Y) (q : Zero M X H) (r : Zero (tr M) Y D) (s : Zero M D H) : False := by
  obtain ⟨u,v⟩ := a.finish dx dd sx sd
  obtain ⟨w,t⟩ := b.finish dy dh sy sh
  apply a.g.blue _ _ u w (by simpa) (by simpa) v t
  intro i hi j hj
  rcases List.mem_append.mp hi with hi|hi <;> rcases List.mem_append.mp hj with hj|hj
  · exact p _ hi _ hj
  · exact q _ hi _ hj
  · exact r _ hj _ hi
  · exact s _ hi _ hj

theorem untouched (a : Side M R C S U V 4) (hi : i ∈ S)
    {x y u v : Nat} (hx : x ∈ U) (hy : y ∈ U) (hu : u ∈ U) (hv : v ∈ U)
    (l : Link M V i x u) (r : Link M V i y v) :
    ∃ D : L, D.Nodup ∧ D.length = 2 ∧ D ⊆ grp M V i ∧
      ∀ j ∈ D, M x j = false ∧ M y j = false ∧ M u j = false ∧ M v j = false := by
  obtain ⟨c,hc,xc,uc⟩ := l
  obtain ⟨d,hd,yd,vd⟩ := r
  obtain ⟨D,nd,len,sub,z⟩ := avoid (a.vd.sublist List.filter_sublist) (a.size i hi) c d
  refine ⟨D,nd,len,sub,fun j hj => ?_⟩
  have aux {w t : Nat} (hw : w ∈ U) (ht : t ∈ grp M V i) (e : M w t = true)
      (ne : j ≠ t) : M w j = false := by
    cases h : M w j with
    | false => rfl
    | true => exact False.elim (ne (a.single hw hi (sub hj) ht h e))
  exact ⟨aux hx hc xc (z _ hj).1,aux hy hd yd (z _ hj).2,
    aux hu hc uc (z _ hj).1,aux hv hd vd (z _ hj).2⟩

theorem fourBox (a : Side M R C S U V 4) (b : Side (tr M) C R T V U 4)
    (sl : S.length = 4) (tl : T.length = 4) (zero : Zero M S T)
    (hj : j ∈ T) (hk : k ∈ T) (jk : j ≠ k)
    (h : 3 ≤ A.length) (ad : A.Nodup) (asub : A ⊆ S)
    (blocks : ∀ i ∈ A, Full M (grp (tr M) U j) (grp M V i) ∧
      Full M (grp (tr M) U k) (grp M V i)) : False := by
  obtain ⟨s,hs,t,ht,st,x,hx,y,hy,xy,u,hu,v,hv,uv,l,r,p,q⟩ :=
    getSwap a b hj hk jk h ad asub blocks
  have mx := (List.mem_filter.mp hx).1
  have my := (List.mem_filter.mp hy).1
  have mu := (List.mem_filter.mp hu).1
  have mv := (List.mem_filter.mp hv).1
  obtain ⟨D,dd,ld,sd,zd⟩ := untouched a hs mx my mu mv l r
  obtain ⟨H,dh,lh,sh,zh⟩ := untouched a ht mx my mv mu p q
  obtain ⟨X,dx,lx,sx,zx⟩ := avoid a.sd sl s t
  obtain ⟨Y,dy,ly,sy,zy⟩ := avoid b.sd tl j k
  obtain ⟨dc,sc⟩ := a.disjoint hs ht st dd dh sd sh
  have sub1 : [x,y] ⊆ grp (tr M) U j := by simp [hx,hy]
  have sub2 : [u,v] ⊆ grp (tr M) U k := by simp [hu,hv]
  obtain ⟨dr,sr⟩ := b.disjoint hj hk jk (by simp [xy]) (by simp [uv]) sub1 sub2
  refine blueBox a b dx dy dr dc sx sy sr sc (by simp [lx]) (by simp [ly,ld,lh])
    (fun _ i _ j => zero _ (sx i) _ (sy j)) ?_ ?_ ?_
  · intro i hi c hc
    rcases List.mem_append.mp hc with h'|h'
    · exact a.apart hs (sx hi) (zx _ hi).1.symm (sd h')
    · exact a.apart ht (sx hi) (zx _ hi).2.symm (sh h')
  · intro i hi c hc
    rcases List.mem_append.mp hc with h'|h'
    · exact b.apart hj (sy hi) (zy _ hi).1.symm (sub1 h')
    · exact b.apart hk (sy hi) (zy _ hi).2.symm (sub2 h')
  · intro i hi c hc
    have w : M x c = false ∧ M y c = false ∧ M u c = false ∧ M v c = false := by
      rcases List.mem_append.mp hc with h'|h'
      · exact zd _ h'
      · obtain ⟨e,f,g,l'⟩ := zh _ h'
        exact ⟨e,f,l',g⟩
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl <;> simp_all only [w.1,w.2.1,w.2.2.1,w.2.2.2]


-- At most three low core rows. Choose one clean group and any other.
theorem fourEnd (s : Sq M R C n) (a : Side M R C S U V 4) (b : Side (tr M) C R T V U 4)
    (sl : S.length = 4) (tl : T.length = 4) (zero : Zero M S T)
    (few : (lows M U C).length ≤ 3) : False := by
  have clean : ∃ j ∈ T, deg (tr M) (lows M U C) j = 0 := by
    apply Classical.byContradiction
    intro h
    have u : E (tr M) T (lows M U C) = (lows M U C).length * 1 := by
      rw [Etr]
      exact uniform fun i hi => b.part i (lowmem.mp hi).1
    have v := lower (R := T) (f := deg (tr M) (lows M U C)) (n := 1) fun j hj =>
      Nat.pos_of_ne_zero (fun e => h ⟨j,hj,e⟩)
    unfold E at u
    omega
  obtain ⟨j,hj,hz⟩ := clean
  obtain ⟨k,hk⟩ := pick (show 0 < (T.erase j).length by rw [List.length_erase_of_mem hj,tl]; decide)
  obtain ⟨kj,hk⟩ := b.sd.mem_erase_iff.mp hk
  have high {x t i : Nat} (hx : x ∈ grp (tr M) U t) (d : 4 < deg M C x) (hi : i ∈ S) :
      deg M (grp M V i) x = 1 := by
    have m := (List.mem_filter.mp hx).1
    have := a.rest x m
    exact a.full m (by omega) hi
  have goodj (i) (hi : i ∈ S) : Full M (grp (tr M) U j) (grp M V i) := by
    intro x hx
    apply high hx _ hi
    apply Nat.lt_of_not_ge
    intro d
    have m := List.mem_filter.mp hx
    have := dpos (lowmem.mpr ⟨m.1,d⟩) m.2
    omega
  by_cases e : ∃ x ∈ grp (tr M) U k, deg M C x ≤ 4
  · obtain ⟨x,hx,dx⟩ := e
    have mx := List.mem_filter.mp hx
    let A := S.filter fun i => decide (deg M (grp M V i) x = 1)
    have l : A.length = deg M V x := by
      rw [← a.sum]
      unfold A
      rw [← tot_ones]
      apply tot_congr
      intro i hi
      have := a.cap mx.1 hi
      simp
      split <;> omega
    have := a.rest x mx.1
    have := s.four (a.ur mx.1)
    refine fourBox a b sl tl zero hj hk kj.symm (show 3 ≤ A.length by omega)
      (a.sd.sublist List.filter_sublist) List.filter_sublist.subset ?_
    intro i hi
    obtain ⟨hi,p⟩ := List.mem_filter.mp hi
    refine ⟨goodj i hi,?_⟩
    intro y hy
    by_cases d : 4 < deg M C y
    · exact high hy d hi
    have my := List.mem_filter.mp hy
    have eq := unique (s.g.rows.sublist List.filter_sublist) (s.flip.lowCap (b.sr hk))
      (lowmem.mpr ⟨a.ur mx.1,dx⟩) (lowmem.mpr ⟨a.ur my.1,Nat.le_of_not_gt d⟩) mx.2 my.2
    subst y
    exact of_decide_eq_true p
  · refine fourBox a b sl tl zero hj hk kj.symm (show 3 ≤ S.length by omega) a.sd
      (fun _ u => u) fun i hi => ⟨goodj i hi,fun y hy => high hy ?_ hi⟩
    exact Nat.lt_of_not_ge (fun d => e ⟨y,hy,d⟩)

def spokes (M : Matrix) (C : L) (i j : Nat) := (C.filter (M i)).erase j
theorem spokeMem (d : C.Nodup) {x} :
    x ∈ spokes M C i j ↔ x ≠ j ∧ x ∈ C ∧ M i x = true := by
  unfold spokes
  rw [(d.sublist List.filter_sublist).mem_erase_iff,List.mem_filter]

theorem spokeLen (d : P M R C i) (hj : j ∈ C) (e : M i j = true) :
    (spokes M C i j).length = 4 := by
  unfold spokes
  rw [List.length_erase_of_mem (List.mem_filter.mpr ⟨hj,e⟩)]
  change deg M C i - 1 = _
  rw [d.1]

theorem commonCap (g : Good M R C 6 6) (hi : i ∈ R) (hk : k ∈ R) (ne : k ≠ i) :
    deg M (grp M C i) k ≤ 1 := by
  apply one ((g.cols.sublist List.filter_sublist).sublist List.filter_sublist)
  intro y hy z hz
  obtain ⟨hy,a⟩ := List.mem_filter.mp hy
  obtain ⟨hz,b⟩ := List.mem_filter.mp hz
  obtain ⟨cy,c⟩ := List.mem_filter.mp hy
  obtain ⟨cz,d⟩ := List.mem_filter.mp hz
  exact g.red _ hk _ hi ne _ cy _ cz a b c d

theorem centerSide (s : Sq M R C 21) (hi : i ∈ R) (hj : j ∈ C)
    (p : P M R C i) (q : P (tr M) C R j) (e : M i j = true) :
    Side M R C (spokes (tr M) R j i) (blueCols (tr M) R j) (blueCols M C i) 4 := by
  let S := spokes (tr M) R j i
  let V := blueCols M C i
  have sd : S.Nodup := (s.g.rows.sublist List.filter_sublist).erase i
  have size (x) (hx : x ∈ S) : deg M V x = 4 := by
    obtain ⟨ne,rx,w⟩ := (spokeMem s.g.rows).mp hx
    have h := commonCap s.g hi rx ne
    have pos : 0 < deg M (grp M C i) x := dpos (List.mem_filter.mpr ⟨hj,e⟩) w
    have l := fsum C (M i) (fun y => if M x y then 1 else 0)
    simp only [tot_ones] at l
    change deg M C x = deg M (grp M C i) x + deg M V x at l
    have d : deg M C x = 5 := s.flip.neighbor q rx w
    omega
  have cap (y) (hy : y ∈ V) : deg (tr M) S y ≤ 1 := by
    obtain ⟨cy,by'⟩ := List.mem_filter.mp hy
    have ne : y ≠ j := by intro z; subst y; simp [e] at by'
    apply one (sd.sublist List.filter_sublist)
    intro x hx z hz
    obtain ⟨hx,a⟩ := List.mem_filter.mp hx
    obtain ⟨hz,b⟩ := List.mem_filter.mp hz
    obtain ⟨_,rx,c⟩ := (spokeMem s.g.rows).mp hx
    obtain ⟨_,rz,d⟩ := (spokeMem s.g.rows).mp hz
    exact s.g.flip.red _ cy _ hj ne _ rx _ rz a b c d
  refine ⟨s.g,sd,s.g.rows.sublist List.filter_sublist,s.g.cols.sublist List.filter_sublist,
    List.erase_subset.trans List.filter_sublist.subset,List.filter_sublist.subset,
    List.filter_sublist.subset,?_,size,?_,?_⟩
  · intro x hx u
    have h := (List.mem_filter.mp hx).2
    have w := ((spokeMem s.g.rows).mp u).2.2
    simp [w] at h
  · intro y hy
    apply tight cap _ hy
    change _ ≤ E (tr M) V S
    rw [Etr]
    have u : E M S V = S.length * 4 := uniform size
    have v : S.length = 4 := spokeLen q hi e
    have w : deg M C i + V.length = C.length := splitCols M C i
    have := s.c
    have := p.1
    omega
  · intro x hx
    obtain ⟨rx,w⟩ := List.mem_filter.mp hx
    have ne : x ≠ i := by intro z; subst x; simp [tr,e] at w
    have l := fsum C (M i) (fun y => if M x y then 1 else 0)
    simp only [tot_ones] at l
    change deg M C x = deg M (C.filter (M i)) x + deg M V x at l
    have pos : deg M (C.filter (M i)) x = 1 := by
      have massi : lost M R C i = 25 := by
        unfold lost
        rw [uniform (n := 5) (fun y hy => s.neighbor p (List.mem_filter.mp hy).1 (List.mem_filter.mp hy).2)]
        change deg M C i * 5 = 25
        rw [p.1]
      change E (tr M) (C.filter (M i)) R = 25 at massi
      rw [Etr,edgeSplit hi] at massi
      have self : deg M (C.filter (M i)) i = 5 := by simpa [deg,List.filter_filter] using p.1
      rw [self] at massi
      apply tight (R := R.erase i) (f := deg M (C.filter (M i))) _ _
        ((List.mem_erase_of_ne ne).mpr rx)
      · intro y hy
        obtain ⟨yn,yr⟩ := s.g.rows.mem_erase_iff.mp hy
        exact commonCap s.g hi yr yn
      · rw [List.length_erase_of_mem hi,s.r]
        unfold E at massi
        omega
    change deg M V x + 1 = _
    omega


theorem end21 (s : Sq M R C 21) : False := by
  obtain ⟨i,hi,j,hj,p,q,e⟩ := s.center
  have a := centerSide s hi hj p q e
  have b := centerSide s.flip hj hi q p e
  apply fourEnd s a b (spokeLen q hi e) (spokeLen p hj e)
  · intro x hx y hy
    obtain ⟨nx,rx,u⟩ := (spokeMem s.g.rows).mp hx
    obtain ⟨ny,cy,v⟩ := (spokeMem s.g.cols).mp hy
    cases z : M x y with
    | false => rfl
    | true => exact False.elim (ny (s.g.red _ rx _ hi nx _ cy _ hj z u v e))
  · apply Nat.le_trans _ s.few
    apply (a.ud.sublist List.filter_sublist).length_le_of_subset
    intro x hx
    exact lowmem.mpr ⟨a.ur (lowmem.mp hx).1,(lowmem.mp hx).2⟩
end BR26

open BR26 in
theorem br_2_6_le_21 : BipartiteRamseyLe 6 21 := by
  refine ⟨by decide,fun M h => end21 (M := M) (R := List.range 21) (C := List.range 21)
    ⟨FlowDual.good_of_valid h,List.length_range,List.length_range,
      impossibleOfBound r20_18 (by decide),impossibleOfBound r19_14 (by decide),.inr rfl⟩⟩

#print axioms br_2_6_le_21
