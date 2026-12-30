import Ramsey
import Counting
import FlowDual
import BR29Cert
import BR26Upper21

open FlowDual
namespace BR26
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {M : Matrix} {R C S T U V A B : L} {i j k n : Nat}

-- Pull a labeled submatrix back to the indices used by IsValidMatrix.
def label (R : L) (i : Nat) := R[i]?.getD 0

theorem relabel {X : L} (d : R.Nodup) (r : R.length = n) (h : Selection n k X) :
    (X.map (label R)).Nodup ∧ (X.map (label R)).length = k ∧ X.map (label R) ⊆ R := by
  have lt {i} (hi : i ∈ X) : i < R.length := by rw [r]; exact List.mem_range.mp (h.2.2 hi)
  have eq {i} (hi : i ∈ X) : label R i = R[i]'(lt hi) := by
    simp [label,List.getElem?_eq_getElem (lt hi)]
  refine ⟨?_,by simp [h.2.1],?_⟩
  · apply List.pairwise_map.mpr
    apply h.1.imp_of_mem
    intro x y hx hy ne e
    rw [eq hx,eq hy] at e
    have p := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp d)
    rcases Nat.lt_trichotomy x y with v|v|v
    · exact p _ _ (lt hx) (lt hy) v e
    · exact ne v
    · exact p _ _ (lt hy) (lt hx) v e.symm
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [eq hi]
    exact List.getElem_mem _

theorem unlabel {m a b : Nat} (h : ∀ M, ¬ IsValidMatrix m n a b M) : Impossible m n a b := by
  intro M R C r c g
  let N : Matrix := fun i j => M (label R i) (label C j)
  have lift {x y : Nat} {v : Bool} (z : Box m n x y N v) :
      ∃ X Y : L, X.Nodup ∧ Y.Nodup ∧ X.length = x ∧ Y.length = y ∧
      X ⊆ R ∧ Y ⊆ C ∧ ∀ i ∈ X, ∀ j ∈ Y, M i j = v := by
    obtain ⟨X,Y,hx,hy,p⟩ := z
    obtain ⟨dx,lx,sx⟩ := relabel g.rows r hx
    obtain ⟨dy,ly,sy⟩ := relabel g.cols c hy
    refine ⟨_,_,dx,dy,lx,ly,sx,sy,?_⟩
    intro i hi j hj
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    exact p _ hu _ hv
  apply h N
  constructor
  · intro z
    obtain ⟨X,Y,dx,dy,lx,ly,sx,sy,p⟩ := lift z
    obtain ⟨u,hu,v,hv,uv⟩ := pick2 dx (by omega)
    obtain ⟨w,hw,t,ht,wt⟩ := pick2 dy (by omega)
    exact wt (g.red _ (sx hu) _ (sx hv) uv _ (sy hw) _ (sy ht)
      (p _ hu _ hw) (p _ hu _ ht) (p _ hv _ hw) (p _ hv _ ht))
  · intro z
    obtain ⟨X,Y,dx,dy,lx,ly,sx,sy,p⟩ := lift z
    exact g.blue _ _ dx dy lx ly sx sy p

namespace Sq
variable (s : Sq M R C 20)
include s

theorem highOne (hi : i ∈ highs M R C) : deg M (lows (tr M) C R) i = 1 := by
  obtain ⟨hi,h⟩ := highmem.mp hi
  have := s.lowCap hi
  have := s.loss hi
  have := s.g.lostCap hi
  have := s.r
  omega

theorem lowTotal : E M R (lows (tr M) C R) = (lows M R C).length * 4 := by
  rw [← Etr,s.balanced]
  apply uniform
  intro x hx
  obtain ⟨hx,d⟩ := lowmem.mp hx
  exact Nat.le_antisymm d (s.flip.four hx)

theorem lowCount : (lows M R C).length = 4 ∨ (lows M R C).length = 5 := by
  have b := upper (f := deg M (lows (tr M) C R)) (n := 1) fun i hi => s.lowCap hi
  have e := s.lowTotal
  have t : E M R (lows (tr M) C R) = E M (lows M R C) (lows (tr M) C R) +
      E M (highs M R C) (lows (tr M) C R) := fsum R _ _
  have u : E M (highs M R C) (lows (tr M) C R) = (highs M R C).length * 1 :=
    uniform fun _ hi => s.highOne hi
  have := parts M R C
  have := s.r
  unfold E at e t u
  omega

theorem lowLow (hi : i ∈ lows M R C) :
    deg M (lows (tr M) C R) i + 4 = (lows M R C).length := by
  have e := s.lowTotal
  rcases s.lowCount with k|k
  · have t : E M R (lows (tr M) C R) = E M (lows M R C) (lows (tr M) C R) +
        E M (highs M R C) (lows (tr M) C R) := fsum R _ _
    have u : E M (highs M R C) (lows (tr M) C R) = (highs M R C).length * 1 :=
      uniform fun _ h => s.highOne h
    have v : E M (lows M R C) (lows (tr M) C R) = _ := tot_erase hi _
    have := parts M R C
    have := s.r
    omega
  · have u := tight (f := deg M (lows (tr M) C R)) (n := 1) (fun _ h => s.lowCap h)
      (by change _ ≤ E M R _; rw [e,s.r,k]; decide) (lowmem.mp hi).1
    omega

theorem side20 (len : (lows M R C).length + n = 8) :
    Side M R C (lows M R C) (highs M R C) (highs (tr M) C R) n := by
  refine ⟨s.g,s.g.rows.sublist List.filter_sublist,s.g.rows.sublist List.filter_sublist,
    s.g.cols.sublist List.filter_sublist,List.filter_sublist.subset,List.filter_sublist.subset,
    List.filter_sublist.subset,?_,?_,?_,?_⟩
  · intro x hx u
    exact Nat.not_le_of_gt (highmem.mp hx).2 (lowmem.mp u).2
  · intro x hx
    have := s.lowLow hx
    have := lsplit M R C x
    obtain ⟨hx,d⟩ := lowmem.mp hx
    have := s.four hx
    omega
  · exact fun _ h => s.flip.highOne h
  · intro x hx
    have := s.highOne hx
    have := lsplit M R C x
    omega

theorem caseFour (l : (lows M R C).length = 4) : False := by
  have r := s.balanced.symm.trans l
  apply fourEnd s (s.side20 (n := 4) (by omega)) (s.flip.side20 (n := 4) (by omega)) l r
  · intro i hi j hj
    have := s.lowLow hi
    cases w : M i j with
    | false => rfl
    | true => have := dpos hj w; omega
  · have z : lows M (highs M R C) C = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨hx,d⟩ := lowmem.mp hx
      exact Nat.not_le_of_gt (highmem.mp hx).2 d
    rw [z]
    decide
end Sq


abbrev I := Fin 5

-- The low matching supplies a common index on the two sides.
structure Five (M : Matrix) (R C S T U V : L) where
  a : Side M R C S U V 3
  b : Side (tr M) C R T V U 3
  len : S.length = 5
  r : I → Nat
  c : I → Nat
  ri : Function.Injective r
  ci : Function.Injective c
  rm : ∀ i, r i ∈ S
  cm : ∀ i, c i ∈ T
  edge : ∀ i, M (r i) (c i) = true
  off : ∀ i j, i ≠ j → M (r i) (c j) = false

theorem Sq.five (s : Sq M R C 20) (l : (lows M R C).length = 5) :
    Nonempty (Five M R C (lows M R C) (lows (tr M) C R) (highs M R C) (highs (tr M) C R)) := by
  let S := lows M R C
  let T := lows (tr M) C R
  have ds : S.Nodup := s.g.rows.sublist List.filter_sublist
  have dt : T.Nodup := s.g.cols.sublist List.filter_sublist
  have lt (i : I) : i.val < S.length := by rw [show S.length = 5 from l]; exact i.isLt
  let r := fun i : I => S[i.val]'(lt i)
  have rm (i) : r i ∈ S := List.getElem_mem (lt i)
  have ri : Function.Injective r := by
    intro i j eq
    have pw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp ds)
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with a|a|a
    · exact False.elim (pw _ _ (lt i) (lt j) a eq)
    · exact a
    · exact False.elim (pw _ _ (lt j) (lt i) a eq.symm)
  have ex (i) : ∃ j ∈ T, M (r i) j = true :=
    hit (show 0 < deg M (lows (tr M) C R) (r i) by have := s.lowLow (rm i); omega)
  obtain ⟨c,hc⟩ := Classical.skolem.mp ex
  have ci : Function.Injective c := by
    intro i j eq
    have e := (hc j).2
    rw [← eq] at e
    exact ri (unique ds (s.flip.lowCap (lowmem.mp (hc i).1).1) (rm i) (rm j) (hc i).2 e)
  have := s.balanced
  refine ⟨⟨s.side20 (by omega),s.flip.side20 (by omega),l,r,c,ri,ci,rm,
    fun i => (hc i).1,fun i => (hc i).2,?_⟩⟩
  intro i j ne
  cases e : M (r i) (c j) with
  | false => rfl
  | true => exact False.elim (ne (ci (unique dt (s.lowCap (lowmem.mp (rm i)).1)
      (hc i).1 (hc j).1 (hc i).2 e)))

-- The third point in a triple, with an exhaustion property.
theorem third (d : A.Nodup) (l : A.length = 3) (hi : i ∈ A) (hj : j ∈ A) (ne : i ≠ j) :
    ∃ k ∈ A, k ≠ i ∧ k ≠ j ∧ ∀ x ∈ A, x = i ∨ x = j ∨ x = k := by
  have h := (d.mem_erase_iff.mpr ⟨ne.symm,hj⟩)
  have len : ((A.erase i).erase j).length = 1 := by
    rw [List.length_erase_of_mem h,List.length_erase_of_mem hi,l]
  obtain ⟨k,hk⟩ := pick (show 0 < ((A.erase i).erase j).length by omega)
  obtain ⟨kj,m⟩ := (d.erase i).mem_erase_iff.mp hk
  obtain ⟨ki,m⟩ := d.mem_erase_iff.mp m
  refine ⟨k,m,ki,kj,?_⟩
  intro x hx
  by_cases xi : x = i
  · exact .inl xi
  by_cases xj : x = j
  · exact .inr (.inl xj)
  have hx' := (d.erase i).mem_erase_iff.mpr ⟨xj,d.mem_erase_iff.mpr ⟨xi,hx⟩⟩
  apply Or.inr
  apply Or.inr
  apply Classical.byContradiction
  intro xk
  have := (show [x,k].Nodup by simp [xk]).length_le_of_subset
    (show [x,k] ⊆ (A.erase i).erase j by simp [hx',hk])
  simp [len] at this

namespace Five
variable (f : Five M R C S T U V)
abbrev Row (t : I) := grp (tr M) U (f.c t)
abbrev Col (t : I) := grp M V (f.r t)
theorem rl (t : I) : (f.Row t).length = 3 := f.b.size _ (f.cm t)
theorem cl (t : I) : (f.Col t).length = 3 := f.a.size _ (f.rm t)
theorem rd (t : I) : (f.Row t).Nodup := f.b.vd.sublist List.filter_sublist
theorem cd (t : I) : (f.Col t).Nodup := f.a.vd.sublist List.filter_sublist

theorem diag (t : I) : Zero M (f.Row t) (f.Col t) := by
  intro x hx y hy
  obtain ⟨xu,u⟩ := List.mem_filter.mp hx
  obtain ⟨yv,v⟩ := List.mem_filter.mp hy
  have ne : x ≠ f.r t := fun eq => f.a.sep x xu (eq.symm ▸ f.rm t)
  have ny : y ≠ f.c t := fun eq => f.b.sep y yv (eq.symm ▸ f.cm t)
  cases e : M x y with
  | false => rfl
  | true => exact False.elim (ny (f.a.g.red _ (f.a.ur xu) _ (f.a.sr (f.rm t)) ne _
      (f.a.vc yv) _ (f.b.sr (f.cm t)) e u v (f.edge t)))

theorem block {t u : I} (ne : t ≠ u) (high : ∀ x ∈ U, deg M C x = 5) :
    Full M (f.Row t) (f.Col u) := by
  intro x hx
  have xu := (List.mem_filter.mp hx).1
  have e : deg M (f.Col t) x = 0 := by
    by_cases p : 0 < deg M (f.Col t) x
    · obtain ⟨y,hy,w⟩ := hit p
      have := f.diag t x hx y hy
      simp_all
    · omega
  have s := f.a.sum x
  rw [tot_erase (f.rm t)] at s
  change deg M (f.Col t) x + _ = _ at s
  have l := f.a.rest x xu
  have := high x xu
  apply tight (R := S.erase (f.r t)) (f := fun i => deg M (grp M V i) x)
    (fun i hi => f.a.cap xu (List.erase_subset hi)) _
    ((List.mem_erase_of_ne (fun eq => ne (f.ri eq.symm))).mpr (f.rm u))
  rw [List.length_erase_of_mem (f.rm t), f.len]
  omega

def Blocks := ∀ t u : I, t ≠ u → Full M (f.Row t) (f.Col u)

theorem rowHit (h : f.Blocks) {t u : I} (ne : t ≠ u) (hx : i ∈ f.Row t) :
    ∃ y ∈ f.Col u, M i y = true :=
  hit (show 0 < deg M (f.Col u) i by rw [h t u ne i hx]; decide)

theorem colHit (h : f.Blocks) {t u : I} (ne : t ≠ u) (hy : j ∈ f.Col u) :
    ∃ x ∈ f.Row t, M x j = true :=
  hit (M := tr M) (show 0 < deg (tr M) (f.Row t) j by
    rw [reverseFull f.a f.b (f.rm u) (f.cm t) (h t u ne) _ hy]; decide)

theorem rowBlue {t : I} (hx : i ∈ U) (hy : j ∈ f.Col t) (hz : k ∈ f.Col t)
    (e : M i j = true) (ne : k ≠ j) : M i k = false := by
  cases w : M i k with
  | false => rfl
  | true => exact False.elim (ne (f.a.single hx (f.rm t) hz hy w e))

theorem colBlue {t : I} (hy : j ∈ V) (hx : i ∈ f.Row t) (hz : k ∈ f.Row t)
    (e : M i j = true) (ne : k ≠ i) : M k j = false := by
  cases w : M k j with
  | false => rfl
  | true => exact False.elim (ne (f.b.single hy (f.cm t) hz hx w e))


-- Each row group 0, 1, 2 matches the columns in groups 3 and 4.
abbrev Pair (t : I) (x y : Nat) := Link (tr M) U (f.c t) x y

theorem mate (h : f.Blocks) {t : I} (a : t ≠ 3) (b : t ≠ 4) (hx : i ∈ f.Col 3) :
    ∃ y ∈ f.Col 4, f.Pair t i y := by
  obtain ⟨r,hr,e⟩ := f.colHit h a hx
  obtain ⟨y,hy,w⟩ := f.rowHit h b hr
  exact ⟨y,hy,r,hr,e,w⟩

theorem exclusive {t u : I} (ne : t ≠ u) (hx : i ∈ f.Col 3) (hy : j ∈ f.Col 4)
    (p : f.Pair t i j) (q : f.Pair u i j) : False := by
  have d : i ≠ j := by
    intro e
    have z := f.a.apart (f.rm 3) (f.rm 4) (fun eq => (by decide : (3:I) ≠ 4) (f.ri eq)) hx
    rw [e] at z
    have w := (List.mem_filter.mp hy).2
    simp [z] at w
  exact linkNe f.b (f.cm t) (f.cm u) (fun e => ne (f.ci e))
    (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 d p q

theorem inverse {t : I} (hx : i ∈ f.Col 3) (hz : k ∈ f.Col 3) (hy : j ∈ f.Col 4)
    (p : f.Pair t i j) (q : f.Pair t k j) : i = k := by
  obtain ⟨x,hx',a,b⟩ := p
  obtain ⟨y,hy',c,d⟩ := q
  exact linkInj f.b f.a (f.cm t) (f.rm 3) (List.mem_filter.mp hy).1 hx hz
    ⟨x,hx',b,a⟩ ⟨y,hy',d,c⟩

-- In a permutation of order three, two disjoint pairs force the last one.
theorem forced (h : f.Blocks) {t u : I} (ne : t ≠ u) (a : t ≠ 3) (b : t ≠ 4)
    {x y z v w d : Nat} (hx : x ∈ f.Col 3) (hy : y ∈ f.Col 3) (hz : z ∈ f.Col 3)
    (hv : v ∈ f.Col 4) (hw : w ∈ f.Col 4) (hd : d ∈ f.Col 4)
    (xy : x ≠ y) (zy : z ≠ y) (all : ∀ j ∈ f.Col 4, j = v ∨ j = w ∨ j = d)
    (p : f.Pair t x v) (q : f.Pair u y w) (r : f.Pair t z d) : False := by
  obtain ⟨j,hj,s⟩ := f.mate h a b hy
  rcases all j hj with e|e|e <;> subst j
  · exact xy (f.inverse hx hy hv p s)
  · exact f.exclusive ne hy hw s q
  · exact zy (f.inverse hz hy hd r s)

theorem latin (h : f.Blocks) {x y z v w d : Nat}
    (hx : x ∈ f.Col 3) (hy : y ∈ f.Col 3) (hz : z ∈ f.Col 3)
    (hv : v ∈ f.Col 4) (hw : w ∈ f.Col 4) (hd : d ∈ f.Col 4)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y)
    (all : ∀ j ∈ f.Col 4, j = v ∨ j = w ∨ j = d)
    (p : f.Pair 0 x v) (q : f.Pair 1 y w) : f.Pair 2 z d := by
  obtain ⟨v0,h0,p0⟩ := f.mate (t := 0) h (by decide) (by decide) hz
  obtain ⟨v1,h1,p1⟩ := f.mate (t := 1) h (by decide) (by decide) hz
  obtain ⟨v2,h2,p2⟩ := f.mate (t := 2) h (by decide) (by decide) hz
  have ne : v0 ≠ v1 := by
    intro e
    subst v1
    exact f.exclusive (by decide) hz h0 p0 p1
  obtain ⟨l,hl,_,_,cover⟩ := third (f.cd 4) (f.cl 4) h0 h1 ne
  have e2 : v2 = l := by
    rcases cover v2 h2 with e|e|e
    · subst v2; exact False.elim (f.exclusive (by decide) hz h0 p0 p2)
    · subst v2; exact False.elim (f.exclusive (by decide) hz h1 p1 p2)
    · exact e
  rcases cover d hd with e|e|e
  · subst v0
    exact False.elim (f.forced h (by decide) (by decide) (by decide)
      hx hy hz hv hw hd xy zy all p q p0)
  · subst v1
    have all' : ∀ j ∈ f.Col 4, j = w ∨ j = v ∨ j = d := by
      intro j hj
      rcases all j hj with eq|eq|eq <;> simp [eq]
    exact False.elim (f.forced h (by decide) (by decide) (by decide)
      hy hx hz hw hv hd xy.symm zx all' q p p1)
  · rw [e,← e2]; exact p2

theorem different (h : f.Blocks) {t : I} (t2 : t ≠ 2) (t0 : 0 ≠ t) (t1 : 1 ≠ t)
    {x y z : Nat} (hx : x ∈ f.Row 0) (hy : y ∈ f.Row 1) (hz : z ∈ f.Col 2)
    (xz : M x z = true) (yz : M y z = true) :
    ∃ u ∈ f.Col t, ∃ v ∈ f.Col t, M x u = true ∧ M y v = true ∧ u ≠ v := by
  obtain ⟨u,hu,xu⟩ := f.rowHit h t0 hx
  obtain ⟨v,hv,yv⟩ := f.rowHit h t1 hy
  refine ⟨u,hu,v,hv,xu,yv,?_⟩
  intro eq
  subst v
  have xy : x ≠ y := by
    intro e
    have w := f.b.apart (f.cm 0) (f.cm 1) (fun e => (by decide : (0:I) ≠ 1) (f.ci e)) hx
    rw [e] at w
    have := (List.mem_filter.mp hy).2
    simp [w] at this
  exact linkNe f.a (f.rm t) (f.rm 2) (fun e => t2 (f.ri e))
    (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 xy ⟨u,hu,xu,yv⟩ ⟨z,hz,xz,yz⟩


theorem rowSep {t u : I} (ne : t ≠ u) (hx : i ∈ f.Row t) : i ∉ f.Row u := by
  intro hy
  have w := f.b.apart (f.cm t) (f.cm u) (fun e => ne (f.ci e)) hx
  have := (List.mem_filter.mp hy).2
  simp [w] at this

theorem colSep {t u : I} (ne : t ≠ u) (hx : i ∈ f.Col t) : i ∉ f.Col u := by
  intro hy
  have w := f.a.apart (f.rm t) (f.rm u) (fun e => ne (f.ri e)) hx
  have := (List.mem_filter.mp hy).2
  simp [w] at this

theorem endFive (h : f.Blocks) : False := by
  obtain ⟨z,hz⟩ := pick (show 0 < (f.Col 2).length by rw [f.cl]; decide)
  obtain ⟨x,hx,xz⟩ := f.colHit (t := 0) h (by decide) hz
  obtain ⟨y,hy,yz⟩ := f.colHit (t := 1) h (by decide) hz
  obtain ⟨u,hu,v,hv,xu,yv,uv⟩ := f.different (t := 3) h (by decide) (by decide) (by decide) hx hy hz xz yz
  obtain ⟨w,hw,t,ht,xw,yt,wt⟩ := f.different (t := 4) h (by decide) (by decide) (by decide) hx hy hz xz yz
  obtain ⟨c,hc,cu,cv,_⟩ := third (f.cd 3) (f.cl 3) hu hv uv
  obtain ⟨d,hd,dw,dt,all⟩ := third (f.cd 4) (f.cl 4) hw ht wt
  obtain ⟨r,hr,rc',rd'⟩ := f.latin h hu hv hc hw ht hd uv cu cv all
    ⟨x,hx,xu,xw⟩ ⟨y,hy,yv,yt⟩
  let D := (f.Row 2).erase r
  let H := (f.Col 2).erase z
  have ld : D.length = 2 := by unfold D; rw [List.length_erase_of_mem hr,f.rl]
  have lh : H.length = 2 := by unfold H; rw [List.length_erase_of_mem hz,f.cl]
  have nx : x ∉ D := fun m => f.rowSep (by decide : (0:I) ≠ 2) hx (List.erase_subset m)
  have ny : y ∉ D := fun m => f.rowSep (by decide : (1:I) ≠ 2) hy (List.erase_subset m)
  have nc : c ∉ H := fun m => f.colSep (by decide : (3:I) ≠ 2) hc (List.erase_subset m)
  have nd : d ∉ H := fun m => f.colSep (by decide : (4:I) ≠ 2) hd (List.erase_subset m)
  have xy : x ≠ y := fun e => f.rowSep (by decide : (0:I) ≠ 1) hx (e.symm ▸ hy)
  have cd : c ≠ d := fun e => f.colSep (by decide : (3:I) ≠ 4) hc (e.symm ▸ hd)
  have dr : (x::y::D).Nodup := List.nodup_cons.mpr
    ⟨by simp [xy,nx],List.nodup_cons.mpr ⟨ny,(f.rd 2).erase r⟩⟩
  have dc : (c::d::H).Nodup := List.nodup_cons.mpr
    ⟨by simp [cd,nc],List.nodup_cons.mpr ⟨nd,(f.cd 2).erase z⟩⟩
  have sr : x::y::D ⊆ U := by
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl|rfl|h'
    · exact (List.mem_filter.mp hx).1
    · exact (List.mem_filter.mp hy).1
    · exact (List.mem_filter.mp (List.erase_subset h')).1
  have sc : c::d::H ⊆ V := by
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl|rfl|h'
    · exact (List.mem_filter.mp hc).1
    · exact (List.mem_filter.mp hd).1
    · exact (List.mem_filter.mp (List.erase_subset h')).1
  have rn : f.r 0 ≠ f.r 1 := fun e => (by decide : (0:I) ≠ 1) (f.ri e)
  have cn : f.c 3 ≠ f.c 4 := fun e => (by decide : (3:I) ≠ 4) (f.ci e)
  refine blueBox f.a f.b (show [f.r 0,f.r 1].Nodup by simp [rn])
    (show [f.c 3,f.c 4].Nodup by simp [cn]) dr dc (by simp [f.rm]) (by simp [f.cm])
    sr sc (by simp [ld]) (by simp [lh]) ?_ ?_ ?_ ?_
  · intro i hi j hj
    simp at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> exact f.off _ _ (by decide)
  · intro i hi j hj
    have aux {a b : I} (ne : a ≠ b) (m : j ∈ f.Col a) : M (f.r b) j = false :=
      f.a.apart (f.rm a) (f.rm b) (fun e => ne (f.ri e)) m
    simp at hi
    simp only [List.mem_cons] at hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl|m
    · exact aux (by decide) hc
    · exact aux (by decide) hd
    · exact aux (a := 2) (by decide) (List.erase_subset m)
    · exact aux (by decide) hc
    · exact aux (by decide) hd
    · exact aux (a := 2) (by decide) (List.erase_subset m)
  · intro i hi j hj
    have aux {a b : I} (ne : a ≠ b) (m : j ∈ f.Row a) : tr M (f.c b) j = false :=
      f.b.apart (f.cm a) (f.cm b) (fun e => ne (f.ci e)) m
    simp at hi
    simp only [List.mem_cons] at hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl|m
    · exact aux (by decide) hx
    · exact aux (by decide) hy
    · exact aux (a := 2) (by decide) (List.erase_subset m)
    · exact aux (by decide) hx
    · exact aux (by decide) hy
    · exact aux (a := 2) (by decide) (List.erase_subset m)
  · intro i hi j hj
    have iu := sr hi
    have jv := sc hj
    simp only [List.mem_cons] at hi hj
    rcases hi with rfl|rfl|m <;> rcases hj with rfl|rfl|p
    · exact f.rowBlue iu hu hc xu cu
    · exact f.rowBlue iu hw hd xw dw
    · exact f.rowBlue iu hz (List.erase_subset p) xz ((f.cd 2).mem_erase_iff.mp p).1
    · exact f.rowBlue iu hv hc yv cv
    · exact f.rowBlue iu ht hd yt dt
    · exact f.rowBlue iu hz (List.erase_subset p) yz ((f.cd 2).mem_erase_iff.mp p).1
    · exact f.colBlue jv hr (List.erase_subset m) rc' ((f.rd 2).mem_erase_iff.mp m).1
    · exact f.colBlue jv hr (List.erase_subset m) rd' ((f.rd 2).mem_erase_iff.mp m).1
    · exact f.diag 2 _ (List.erase_subset m) _ (List.erase_subset p)
end Five

theorem end20 (s : Sq M R C 20) : False := by
  rcases s.lowCount with l|l
  · exact s.caseFour l
  · obtain ⟨f⟩ := s.five l
    apply f.endFive
    intro t u ne
    apply f.block ne
    intro x hx
    obtain ⟨hx,d⟩ := highmem.mp hx
    exact Nat.le_antisymm (s.maxdeg hx) d
end BR26

open BR26 in
theorem br_2_6_le_20_of_rect1813
    (h1813 : ∀ M, ¬ IsValidMatrix 18 13 4 6 M) : BipartiteRamseyLe 6 20 := by
  exact ⟨by decide,fun M h => end20 (M := M) (R := List.range 20) (C := List.range 20)
    ⟨FlowDual.good_of_valid h,List.length_range,List.length_range,
      impossibleOfBound r19_18 (by decide),unlabel h1813,.inl rfl⟩⟩

#print axioms br_2_6_le_20_of_rect1813
