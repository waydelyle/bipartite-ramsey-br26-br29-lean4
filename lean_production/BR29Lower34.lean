import Ramsey
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

-- Pure Init/Std Lean 4.36.0 proof of BR(2, 9) >= 34.
-- Witness: w33 = PG(2, 5) (+) [[1, 1], [1, 0]] of size 33 x 33 (189 red edges).
-- Core orbit-pruning certificate for PG(2, 5) covers all subsets of size <= 7
-- up to PGL(3, 5) automorphisms, proving both ¬ Box 31 31 7 9 pg false and
-- ¬ Box 31 31 8 8 pg false via kernel reduction.

def pg : Matrix := fun i j => [0,1,3,8,12,18].contains ((j+31-i)%31)

def w33 : Matrix := fun i j =>
  if i < 31 ∧ j < 31 then pg i j
  else (i == 31 && j == 31) || (i == 31 && j == 32) || (i == 32 && j == 31)

namespace BR29LowerCore

def points : List Nat := List.range 31

def common (c : Bool) (s : List Nat) : List Nat :=
  points.filter fun j => s.all fun i => pg i j == c

theorem common_bound {s C : List Nat} {k c} (hc : Selection 31 k C)
    (h : ∀ i ∈ s, ∀ j ∈ C, pg i j = c) : k ≤ (common c s).length := by
  rw [← hc.2.1]
  apply hc.1.length_le_of_subset
  intro j hj
  exact List.mem_filter.mpr ⟨hc.2.2 hj, List.all_eq_true.mpr fun i hi => beq_iff_eq.mpr (h i hi j hj)⟩

def redTest : Bool := points.all fun i => points.all fun j =>
  i == j || decide ((common true [i,j]).length ≤ 1)

theorem redOK : redTest = true := by decide +kernel

abbrev PermCode := List Nat × List Nat
abbrev Step := List Nat × Nat
abbrev Layer := List (List Nat × List Step)

def atP (p : List Nat) (i : Nat) : Nat := p[i]?.getD 31

def permTest (p : List Nat) : Bool := points.all fun i =>
  decide (atP p i < 31) && points.all fun j => i == j || !(atP p i == atP p j)

def genTest (g : PermCode) : Bool := permTest g.1 && permTest g.2 &&
  points.all fun i => points.all fun j => pg (atP g.1 i) (atP g.2 j) == pg i j

theorem splitAnd {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h

theorem mapSel {p k s} (ok : permTest p = true) (hs : Selection 31 k s) :
    Selection 31 k (s.map (atP p)) := by
  have hp := List.all_eq_true.mp ok
  refine ⟨?_, by simp [hs.2.1], ?_⟩
  · have nd := hs.1
    have sub := hs.2.2
    clear hs
    induction s with
    | nil => simp
    | cons i l ih =>
      have hl : l ⊆ points := fun _ h => sub (List.mem_cons_of_mem _ h)
      obtain ⟨ni, nl⟩ := List.nodup_cons.mp nd
      refine List.nodup_cons.mpr ⟨?_, ih nl hl⟩
      intro he
      obtain ⟨j, hj, e⟩ := List.mem_map.mp he
      have z := List.all_eq_true.mp (splitAnd (hp j (hl hj))).2 i (sub (by simp))
      have je : j = i := by simpa [e] using z
      exact ni (je ▸ hj)
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mpr (of_decide_eq_true (splitAnd (hp i (hs.2.2 hi))).1)

def Safe (a b : Nat) (s : List Nat) : Prop :=
  ∀ R C, Selection 31 a R → Selection 31 b C → s ⊆ R →
    (∀ i ∈ R, ∀ j ∈ C, pg i j = false) → False

theorem transport {a b g s} (hg : genTest g = true) (h : Safe a b (s.map (atP g.1))) :
    Safe a b s := by
  intro R C hr hc sub blue
  obtain ⟨u, v⟩ := splitAnd hg
  obtain ⟨pa, pb⟩ := splitAnd u
  apply h _ _ (mapSel pa hr) (mapSel pb hc)
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact List.mem_map.mpr ⟨x, sub hx, rfl⟩
  · intro i hi j hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
    have z := List.all_eq_true.mp (List.all_eq_true.mp v x (hr.2.2 hx)) y (hc.2.2 hy)
    exact (beq_iff_eq.mp z).trans (blue x hx y hy)

theorem extendSafe {a b} {s : List Nat} (short : s.length < a)
    (next : ∀ i ∈ points, i ∉ s → Safe a b (i::s)) : Safe a b s := by
  intro R C hr hc sub blue
  by_cases h : R ⊆ s
  · have := hr.1.length_le_of_subset h
    have := hr.2.1
    omega
  · apply h
    intro i hi
    by_cases hi' : i ∈ s
    · exact hi'
    · exact False.elim (next i (hr.2.2 hi) hi' R C hr hc
        (fun _ hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hi) (fun h => sub h)) blue)

def generators : List (List Nat × List Nat) := [
([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,0]),
([2,0,1,25,4,17,13,8,19,28,6,5,18,10,26,14,21,11,27,7,16,20,30,9,3,24,15,12,23,22,29],[10,3,1,2,12,4,25,16,20,0,9,6,5,18,13,26,22,29,14,8,19,28,7,17,21,11,27,15,24,23,30]),
([4,1,2,24,0,22,13,19,10,12,8,11,9,6,27,15,18,29,16,7,23,21,5,20,3,25,28,14,26,17,30],[7,4,2,5,1,3,25,0,22,13,20,11,12,9,14,27,18,30,16,19,10,24,8,23,21,6,28,15,26,29,17]),
([0,1,4,25,2,5,19,8,7,16,13,22,26,10,14,23,9,30,28,6,20,27,11,15,24,3,12,21,18,29,17],[18,1,4,12,2,5,6,20,8,19,16,25,3,13,22,26,10,17,0,9,7,28,14,23,27,11,15,24,21,30,29])]

def layer0 : Layer := [
([],[([],0),([1],0),([1,1],0),([0,2],0),([2],0),([2,1,0],0),([3,0,0,0,1,0],0),([0,0,1,0,0,0],0),([0,1,0,0,0],0),([1,0,0,0],0),([0,3,1,0],0),([3,1,0],0),([2,1,0,0,0],0),([1,0,3,1,0],0),([2,0,0,0,0],0),([0,0,3,0],0),([0,3,0],0),([3,0],0),([3,0,0,0],0),([0,0,0,1,0],0),([0,0,1,0],0),([0,1,0],0),([1,0],0),([0,1,0,2],0),([1,0,2],0),([3,0,2],0),([2,0,0,0],0),([0,0,0,0],0),([0,0,0],0),([0,0],0),([0],0)])]

def layer1 : Layer := [
([0],[([],0),([],0),([1,1],0),([0,2],0),([3,1,1],0),([2,1,2,0],0),([2,0,1,2,0,0,0],0),([3,0,3,1,0,1,0],0),([0,3,1,0,1,0],0),([1,0,0,2,0],0),([0,3,1,0],0),([3,1,0,0,2],0),([0,1,0,3,1,0],0),([3,0,3,1,0],0),([1,2,0,0,2,0],0),([0,1,0,1,0],0),([0,3,0,1,1],0),([3,0],0),([2,1,2,0,1,0],0),([2,1,2,0,3,1,0],0),([0,0,1,0,1,1],0),([0,1,0],0),([1,0,0,2],0),([0,1,0,2],0),([0,3,0,1,2],0),([3,0,2],0),([0,0,0,0,2,0],0),([3,0,1,0],0),([0,0,0,0,2],0),([0,0,1,1],0),([0],0)])]

def layer2 : Layer := [
([0,1],[([],0),([],0),([],0),([0,2],0),([3],0),([2,0,2,1,1,0,1,0,0],0),([3,0,1,0,3,2,0],0),([3,2,0,3,1,2,0,0],0),([2,0,3,1,2,0,0],0),([3,0,3,2,0],0),([3,0,2,3,2,0,1,0],0),([2,3,1,0],0),([2,3,1,0,1,0],0),([0,2,3,2,0,1,0],0),([],1),([0,1,0,1,0],0),([0,3,2,0],0),([3,0],0),([3,0,2,3,2,0],0),([0,1,0,3,2,0],0),([2,3,1],1),([0,1,0],0),([1,0,0,2],0),([0,1,0,2],0),([2,1,0,1,0,0,3,2,0],1),([3,0,2],0),([0,3,2,0,1,0],0),([3,0,1,0],0),([0,2,3,2,0],0),([2,1,0,2,3,1,0,1,0],1),([0],0)])]

def layer3 : Layer := [
([0,1,2],[([],0),([],0),([],0),([],0),([],1),([0,2,0,2,0,2,0,0,0,0,0,0,0],1),([3,1,0,1,0,1,0,3,1,0,0,0,0],1),([3,0,0,2,0,1,0,0,0,0,0,0,0],1),([3,1,0,1,0,2,3,1,0,0,0,0],1),([0,0,3,1,2,0],1),([3,1,2,0,1,0,2,3,1,0,0,0,0],1),([0,1,0,0,3,0,1,2,0,0,3,0],1),([2,0,3,0,0,3,0,1,0,3,0,0],1),([3,0,0,2,0,0,3,1,1,0,0,0,0],1),([1,2,0,3,0,0,3,0,1,0,3,0,0],0),([0,0,0,1,0,0,0,0,0,1,0,0,0],0),([2,3,0,3,0,0,3,0,1,0,3,0,0],0),([0,3,0,0,3,0,1,0,0,3,0,0,0],1),([2,3,0,3,0,0,3,0,1,0,3,0,0],1),([3,0,3,1,0,3,1,0,2,0,2,0,0],1),([0,3,0,0,3,0,0,0,1,0,3,1],0),([3,0,0,2,0,1,0,0,0,0,0,0,0],0),([1,0],0),([1,0,0,3,1,2,0],1),([1],0),([1,1],0),([2,0,3,0,0,3,0,1,0,3,0,0],0),([1,2,0,3,0,0,3,0,1,0,3,0,0],1),([0,2,3,2,0],1),([1,1,0],0),([0],0)]),
([0,1,14],[([],0),([],0),([1,2,0,3,0,0,3,0,1,0,3,0,0],0),([3,0,0,3,0,1,2,0,0,3,0,1],0),([0,3,1,0,3,1,0,3,1,0,3,1],0),([2,0,0,0,1,2,0,3,1,0,1],0),([3,2,1,0,1,0,3,0,0,0,3],0),([2,1,2,0,1,0,3,0,1,1,0,1],0),([2,0,0,3,0,0,0,0,0,0,3],0),([1,2,0,3,0,1,0,0,3,0,1],0),([2,1,0,1,0,3,1,0,0,1,1],0),([1,0,1,0,0,0,0,2,3,0,0,0],0),([3,2,1,0,1,0,3,1,0,1],0),([0,1,2,1,0,1,0,3,1,0,1],0),([],0),([2,0,0,3,0,0,0,1,0,1],0),([2,1,0,1,0,3,1,0,3,1],0),([0,3,1,0,3,1,0,3,1,0,1],0),([1,0,1,0,1,0,3,1,0,1,1,0],0),([2,1,0,1,0,3,0,0,0,3],0),([],2),([2,1,2,0,3,1,0,3,1,0,1],0),([0,3,1,2,0,1,0,3,1,0,3,1],0),([3,2,0,0,3,0,0,0,1,0,1],0),([2,0,0,0,2,0],2),([0,0,3,0,1,2,0,0,3,0,1],0),([2,1,0,1,0,3,1,0,1],0),([1,2,0,2,0,3,0,2,3,0,0,0],0),([1,2,0,3,0,0,3,0,1,0,0,0],0),([1,2,0,0,2,0],2),([1,2,0,2,0,2,0,2,0,0,0,1],0)])]

def layer4 : Layer := [
([0,1,2,3],[([],0),([],0),([],0),([],0),([],0),([],1),([2,0,3,1,0,0,0,0,0,0,0,1],1),([1,0,1,0,0,3,2,0,1,0,0,3,0],1),([2,3,0,3,1,0,0,0,0,0,0,0,1],1),([0,0,3,1,2,0,0],1),([0,2,1],1),([2,3,2],1),([1,0,0,3,0,1,2,0,0,3,0,1,0],1),([1,0,0,3,2,0,1,0,0,3,2,0,1,0],1),([1,0,1,0,0,3,0,1,2,0,0,3,0,0],0),([1,0,0,3,0,1,2,0,0,3,0,1,0],0),([],2),([1,0,1,0,0,3,0,1,2,0,0,3,0],0),([1,0,1,0,0,3,0,1,2,0,0,3,0],1),([2,3,2,0,2,1],1),([1,0,1,0,0,3,2,0,1,0,0,2,0,0],0),([1,0,0,3,2,0,1,0,0,3,2,0,1,0],0),([0,2,1],2),([2,1,0,2,1,1,0,0],0),([1,2,1,0,3,2,1,0],0),([2,1,0,3,2,1,0],0),([2,3,2],2),([1,0,0,3,0,1,2,0,0,3,0,1,0,0],0),([0,1,2,3],1),([2,3,2,0],0),([0],0)]),
([0,1,2,4],[([],0),([],0),([],0),([],0),([],0),([2,1,0],1),([],3),([2,3],3),([2,1],3),([0,3,0,0,0,1,0,1,0,3,0,0,0],1),([1],3),([3,1,0],1),([2,0,3,0,0,0,1,0,1,0,3,0,0,0],1),([2],3),([0,0,3,0,3,1,0,3,1,0,0,3,0,2],1),([3,0,3,0,0,3,0,1,0,3,0,0,1],1),([3,0,3,0,0,0,1,0,1,0,3,0,0,0],1),([3,0],1),([0,3,0,3,0,1,0,3,0,0,0,1,1],1),([3],3),([2,0,3,0,0,3,0,1,0,3,0,0,1],1),([1,2,0,3,0,0,3,0,1,0,3,0,0,1],1),([1,0],1),([0,3,0,0,3,0,1,0,3,0,0,1],1),([1],0),([3],0),([2,0,0,3,0,0,0,1,0,3,0,3,0,0],1),([0,3,0,1,0,0,2,0,0,3,0,3,0,1],1),([0,0,3,0,0,0,1,0,3,0,3,0,0],1),([1,1,0],1),([0],1)]),
([0,1,14,20],[([],0),([],0),([3,2,0,1,0,2],2),([0,2,0,1,0,1,0],2),([2,0,1,0,2],2),([1,0,3,0,1,1,0,0],2),([1,0,2,0,0,0,2,0,0],2),([0,0,1,0,1,1,0,0],2),([2,0,1,2,1,0,3,0],2),([1,1,0,1,0,1,2,0],2),([3,1,0,3,1,0,0,1,0],2),([3,1,0,3,0,1,0],2),([0,0,1,2,0,1,1,0,0],2),([1,0,3,1,0,0,1,0],2),([],0),([2,3,0,1,0,1,2,0],2),([2,3,0,1,1,0,0,1,0],2),([3,0,0,1,0,1,0],2),([2,0,3,2,0,3,0],2),([0,2,0,1,0,1,2,0],2),([],0),([0,1,0,0,1,0,1,0],2),([1,0,3,0,1,0],2),([0,2,0,1,2,0,1,0],2),([],4),([1,0,3,0,1,2,0],2),([0,0,0,0,2,0,3,0],2),([0,0,1,1,0,0,1,0],2),([0,1,1,0,3,0,1,0],2),([1,0,0,1,2],4),([0,0,1,0,1,0],2)])]

def layer5 : Layer := [
([0,1,2,3,4],[([],0),([],0),([],0),([],0),([],0),([],0),([],1),([],2),([2,1],1),([],3),([3,1,1],1),([2,1],0),([1,2,3],3),([2,3,1],2),([1,2,1,1],3),([2,3,1],3),([],4),([0,1,0,0,3,0,1,0,3,0,3,0,0,0],4),([3,1,1],3),([3,1,2],1),([2,1],3),([3,1,2],3),([0,2,0,3,0,0,3,0,0,0,1,0,1],4),([2,1],4),([],5),([1,1],5),([3,1,2],4),([3,1,1],4),([2,3,2],3),([3,1,2],0),([0],0)]),
([0,1,2,3,5],[([],0),([],0),([],0),([],0),([],0),([],0),([2,1,0,3,1,2,0,0],1),([1,0,1,0,0,3,2,0,1,0,0,3,0,0],1),([2,3,0,3,1,0,0,0,0,0,0,0,1,0],1),([],6),([],7),([2,1,0,3,2,1,0],6),([0,2,0,2,0,2,0,0,0,0,0,0,0,0],7),([2,1,0,2,1,2,0],7),([1,0,1,0,0,2,1,1,0,0,3,2,0,1,0],1),([1,0,1,2,0,0,3,0,0,0,1,0,1],2),([],8),([1,0,1,0,0,3,0,1,2,0,0,3,0],2),([2,1,0,1,2,0,0],1),([1,0,1,0,0,3,0,1,0,0,3,0],2),([0,3,0,0,3,0,1,0,0,3,0,1,1,0,0],1),([2,1,2,0,3,0,3,2,1,0],3),([2,1,0,3,2,1,0],8),([2,1,0,2,1,1,0,0],1),([2,3,1,0,3,2,1,0],3),([2,1,0,3],0),([1,0,2,0,0,1,0,0,3,0,1,0,0,2],4),([3,1,2,0,0,2,1,2,0],3),([3,1,0,1,0,0,0,0,0,0,0,0,3],2),([0,1,2,3,0,2,1],3),([0],1)]),
([0,1,2,3,16],[([],0),([],0),([],0),([],0),([],4),([],8),([0,3,2,0,2,3,2],8),([0,0,1,0,0,0,0,0,1,0,0,0],4),([3,1,0,3,0,2,0,0,0],8),([0,1,2,3,0,2,1],8),([0,2,3,1,0,2,3,1],8),([3,0,2,0,3,0,0,3,0,1,0,0,2],4),([3,1,0,0,2,0,0,0],8),([0,2,0,0,3,1,2],8),([2,0,0,1,0,2,0,0,0,0,1,0],4),([3,1,0,1,2,0,0,3,0,1,0,3,0,0],4),([],0),([1,0,1,0,0,3,2,0,1,0],4),([2,0,0,1,0,0,3,0,0,0,1,0],4),([3,0,3,0,1,0,3,0,0,0,3,0,3],4),([1,0,1,0,2,3,1,0,1,0,2],4),([0,0,0,0,1,0,3,0,3,0,0,1,1],4),([],9),([0,3,2,0,3,1,2],4),([0,0,1,2,3,0,2,0],4),([0,1,0,0,3,2,0,1,0,0,3,2,0,0],4),([0,1,2,3],9),([1,2,0,1,2,0,0,3,0,1,0],4),([0,0,1,2,3,0,0],8),([0,0,1,2,1,1,0],4),([1,1,0,3,0,0,3,0,0,0,1,0,1],4)]),
([0,1,2,4,6],[([],0),([],0),([],0),([],1),([],0),([3,2,1,0],6),([],0),([1,0,1,0,2,3,1,0,0,0,0,0],6),([0,3,1,0,1,0,3,0,1,1,0],6),([0,3,1,0,3,1,0,3,0,1,1,0],2),([2,0,1,0,2,3,1,0,0,0,0,0],6),([0,3,0,3,0,1,0,3,0,0,1,0,2,0],1),([0,3,1,0,2,0,2,0,2,0,2,3],6),([3,0,3,1,0,3,0,3,1,1,0],6),([0,0,0,1,0,0,0,0,0,1,0,0,0,2],1),([3,0,1,1,0,1,0,0,3,2,0,1,0],2),([2,0,3,0,0,1,0,1,0,3,0,0,1],6),([2,1,0,1,2,0,0,3,0,1,0,3,0,1],1),([0,0,3,0,3,1,0,3,0,3,0,0,1],1),([],10),([0,3,1,0,3,1,0,2,0,2,0,0,3],1),([3,0,3,0,0,1,0,3,0,3,0,1],6),([3,1,0,1,0,2,0,2,0,2,0,3,0,2],1),([0,3,0,0,3,0,1,0,3,0,0,1],6),([3,1],2),([1,2],1),([0,0,3,1,1,0,1,0,3,0,0,0,3],2),([0,0,1,2,1,0,1,0,0,0,0,0,0,0],2),([3,0,2,0,3,0,0,2,0,0,0,3,0,1],1),([3,1,1,0],6),([3,0,3,1,0,2,0,2,0,0,1,0,0],1)]),
([0,1,14,20,24],[([],0),([],0),([3,2,0,3,2],9),([0,1,2,0,3,2],9),([2,0,3,2],9),([0,1,1,0,3,1,0,1,1],9),([3,0,2,0,1,0,1,2,0],9),([0,0,1,0,1,1,0,0],9),([2,0,1,2,1,0,0,2],9),([3,0,3,0,1,2,1],9),([3,1,0,3,1,0,1,1],9),([3,1,0,3,1,1],9),([0,0,1,2,0,1,1,0,0],9),([1,0,3,1,0,1,1],9),([],0),([2,3,0,1,0,1,2,0],9),([0,3,0,1,2,1],9),([3,2,0,1,2,1],9),([2,0,3,2,0,0,2],9),([0,2,0,1,0,1,2,0],9),([],0),([1,0,0,1,2,0,0],9),([1,0,3,1,1],9),([1,0,0,3,1,2,0,0],9),([],0),([1,0,3,0,3,1,2],9),([1,0,0,2,1,1,0,0],9),([2,0,0,0,2,0,0,0],9),([0,1,1,0,3,1,1],9),([],11),([2,0,1,2,1],9)])]

def layer6 : Layer := [
([0,1,2,3,4,5],[([],0),([],0),([],0),([],0),([],0),([],0),([],0),([],1),([2,1,0],1),([],2),([1,2,1,1,0],1),([2,1,0],0),([],3),([2,3,1],1),([2,1,0,2,3,1],1),([2,3,1],2),([],4),([2,1,0,2,3,1],4),([1,2,1,1,0],4),([2,1,0],2),([2,1,0,1,2,1,1,0],1),([2,3,1],3),([2,1,0,1,2,1,1,0],4),([2,3,1],4),([],5),([],6),([2,1,0],5),([1,2,1,1,0],5),([2,1,0],4),([2,1,0],3),([0],0)]),
([0,1,2,3,4,6],[([],0),([],0),([],0),([],0),([],0),([],0),([],0),([],7),([],8),([0,3,1,0,3,1,0,2,0,2,0,0,2],1),([3,1,1],8),([2,3,1,0],1),([],9),([2,3,1],7),([0,0,0,1,0,0,0,0,0,1,0,0,0,2,0],1),([1,0,1,2,0,0,3,0,1,0,0,3,0,0,0],1),([],10),([],11),([],12),([],13),([3,0,0,3,0,0,0,0,3,0,2,0,1],1),([2,3,1],9),([2,3,1],11),([2,3,1],10),([],14),([],15),([2,0,2,3,2,0,2,3],4),([1,2,0,0,3,1,2,0,1],4),([2,3,1],12),([3,1,1,0],2),([0],1)]),
([0,1,2,3,4,7],[([],0),([],0),([],0),([],0),([],0),([],1),([],7),([],0),([2,1],7),([0,0,3,1,2,0,1,0,0],12),([3,1,1],7),([2,1],1),([0,1,0,3,1,0,2,0,2,0,0,2],2),([],16),([1,0,1,0,2,3,1,0,0,1,1,0,1],2),([3,2,0,0,3,2,0,0,0,0,2,3,0,1],2),([3,0,1,0,0,3,2,0,0,0,1,0,1,0],4),([0,1,0,0,3,0,1,0,3,0,3,0,0,0],10),([3,0,2,3,2,0,2,3,0,0],12),([3,1,2],7),([3,2,0,3,1,2,0,3,0],12),([1,2,0,3,1,2,0,3,0],12),([0,2,0,3,0,0,3,0,0,0,1,0,3,1],10),([0,1,0,0,0,1,0,3,0,3,0,1],4),([1,2,1],14),([2,3],14),([0,1,0,3,1,0,3,0,1,1,0,1],4),([2,1,0,1,0,3,1,0,3,0,1,1,0,1],4),([0,1,0,0,0,1,0,3,0,3,0,2,1],2),([3,1,2],1),([3,1,1],1)]),
([0,1,2,3,4,9],[([],0),([],0),([],0),([],0),([],0),([],2),([0,3,1,0,3,1,0,2,0,2,0,0,2],1),([0,0,3,1,2,0,1,0,0],12),([2,1],12),([],0),([0,1,1,0,1,0,0,0,0,0,1,0,0,1],1),([2,3,1,0],4),([3,0,3,2,1,0,0,1,0,0],11),([1,0,3,0,0,3,0,1,0,3,0,2,0],2),([0,2,0,2,3,0,0,1,0,0,3,0,1,0],2),([1,0,1,2,0,0,3,0,1,0,0,2,0,0],12),([0,0,0,0,1,0,3,0,3,0,0,1,1,0],11),([0,3,0,0,3,2,0,0,0,1,0,3,1,0,1],4),([1,0,0,1,0,0,3,0,1,0,3,0,1],15),([1,2,3],9),([0,1,0,3,1,0,1,0,3,0,0,2,0,2],15),([0,0,1,1,0,0,0,0,2,3,0,1,0,1],3),([0,1,0,3,0,3,0,2,0,0,3,0,1],5),([0,3,0,0,0,1,0,1,0,3,0,0,2,0],5),([3,1,0,3,2,1,0],15),([0,0,3,1,2,0,2,0],5),([2,3,0,0,0,3,0,1,0,0,3,0,2],4),([0,0,3,0,0,0,1,0,3,0,2,1,1,0],11),([0,1,2,0,0,3,0,1,0,3,0,0,0],3),([1,2,3],3),([0,1,2,1,1,0],1)]),
([0,1,2,3,4,16],[([],0),([],0),([],0),([],0),([],0),([],4),([],10),([3,0,1,0,0,3,2,0,0,0,1,0,1,0],4),([3,1,0,0,1,2,3,0,1],4),([0,0,0,0,1,0,3,0,3,0,0,1,1,0],11),([1,2,1,1],10),([2,3,1,0],5),([0,0,1,0,0,0,0,0,1,0,0,0,0],11),([0,0,3,0,0,1,2,0,3,1,0,1],4),([0,0,3,0,2,0,3,0,3,0,2,0,3,0],11),([3,0,3,0,0,3,0,1,0,3,0,0,1],5),([],0),([],17),([2,0,3,0,3,0,1,0,3,0,0,0,3,0],5),([3,0,0,3,1,2,0,1],4),([0,1,0,2,0,3,0,0,3,0,1,0],11),([0,0,0,0,1,0,3,0,3,0,0,2,1,1],4),([],18),([1,0,1,2,0,0,3,0,1,0],17),([0,3,2,1,0,3,1,1],5),([3,0,0,3,1,2,0,2,0],5),([3,0,0,3,1,2,0,1],18),([3,0,1,2,0,0,3,0,1,0],17),([2,0,0,0,3,0,1,0,0,3,0,2],4),([3,1,1,0],5),([1,2,1,1],4)]),
([0,1,2,3,4,24],[([],0),([],0),([],0),([],0),([],0),([],5),([],14),([1,2,1],14),([2,1],15),([3,1,0,3,2,1,0],15),([1],15),([1],6),([1,2,1,0,3,2,1,0],15),([2],14),([0,3,2,1,0,1,1],5),([0,3,2,1,0,3],15),([0,3,2,1,0,3,1,1],5),([1,2,1],5),([0,3,2,1,0,2,1],5),([3,1,2],14),([0,2,3,0,3,2,1,0,2],5),([0,3,2,1,0],15),([2],5),([1,0,0,3,1,2,0,2,0],5),([],0),([0,3,2,1,0,1,2],6),([2,0,2,3,0,3,2,1,0],5),([0,3,2,1,0,2,3],5),([0,2,3,0,3,2,1,0],5),([3,1,2],5),([0],6)]),
([0,1,2,3,5,9],[([],0),([],0),([],0),([],0),([],2),([],0),([2,1,0,3,1,2,0,0],8),([3,0,3,2,1,0,0,0,0],9),([0,3,0,0,3,0,0,0,1,0,0,3,0],7),([],0),([3,0,2,0,2,0,0,0,0,0,2,3,0],7),([3,2,0,0,3,0,1,0,3,0,0,0,0],16),([3,0,3,2,1,0,0,1,0,0],8),([1,0,2,3,1,0,0,0,0,2,1],7),([3,2,0,0,0,1,2,0,3,1,0,2],7),([1,0,0,3,0,1,2,0,0,3,0,1,0],16),([3,0,1,0,3,0,0,0,3,0,0,3,2],10),([1,0,2,3,1,0,0,0,0,3,2,1],7),([2,1,0,2,1,2,0,0],9),([1,0,1,0,0,3,0,1,0,0,3,0],16),([1,1,0,1,0,3],9),([1,1,0,3,2,0,2,1,1],2),([0,3,0,1,0,0,0,0,0,0,0,1,0,1],10),([2,1,0,3,2,1,0,0],9),([0,0,3,1,2,0,2,0,0],9),([2,1,0,3],0),([1,0,2,0,0,1,0,0,3,0,1,0,0,2],10),([2,1,2,0,1,1,0],9),([0,2,0,1,0,0,0,0,0,0,0,2,1],7),([0,0,3,1,2,0,0],2),([0,3,1,1],8)]),
([0,1,2,3,5,10],[([],0),([],0),([],0),([],0),([1,2,1,1,0],1),([],0),([0,1,1,0,3,1,0,3,0,1,1,0],1),([3,1,0,3,1,0,3,0,1,1,0],1),([1,0,2,0,1,0,2,1,1,0,1,0],1),([3,0,2,0,2,0,0,0,0,0,2,3,0],7),([],0),([0,0,0,0,0,0,3,1,0,0,0,1,0],7),([],19),([0,2,1],19),([0,3,0,1,1,0,1,0,0,3,2,0,2],8),([0,3,1,1,0,2,0,2,1,2],12),([0,1,0,1,0,3,2,0,1,0,1],19),([3,1,2,0,3,1,0,1,0,3],12),([3,1,0,2,0,2,1,1,0,1,0],1),([3,0,0,3,0,1,0,3,0,0,1,0,0],7),([1,2,0,0,3,0,0,1,2,0,2],8),([0,0,2,1,1,0,1,0,0,0],12),([3,0,1,0,3,2,0,1,0,1],19),([0,3,1,0,3],1),([3,0,0,3,0,1,0,3,0,0,2,0],3),([2,1,2,0,3],1),([2,1,0,1],17),([1,2,3,0,2,0,0,3,1],12),([0,3,0,0,0,1,0,3,0,2,1,1,0],7),([3,0,0,3,0,1,0,3,0,0,0],3),([0,2,3,1,0],1)]),
([0,1,2,3,5,16],[([],0),([],0),([],0),([],0),([],4),([],0),([2,1,0,3,1,2,0,0],10),([1,2,0,0,0,1,0,3,1,0,2],4),([1,0,1,0,0,3,0,0,0,1,2,1],10),([3,0,1,0,3,0,0,0,3,0,0,3,2],10),([0,1,0,1,0,3,2,0,1,0,1],19),([3,0,3,0,0,2,0,0,3,0,0,1,1,0],10),([2,1,0,1,1,0],19),([0,2,0,0,3,0,2,0,1,2],19),([2,0,0,1,0,2,0,0,0,0,1,0],4),([0,0,1,0,0,0,0,3,0,0,1,1,0,1],10),([],0),([3,0,3,0,0,2,0,0,3,0,0,3,0,0],4),([2,1,0,2,1,2,0,0],11),([3,0,3,0,1,0,3,0,0,0,3,0,3],4),([1,0,0,0,0,1,1,0,1,2,0,0,2],10),([3,0,0,3,0,0,3,0,1,0,3,0,2,3],4),([],20),([0,3,2,0,2,3,2],10),([0,3,1,2,0,0,0,1,0,3,0,3,0,1],4),([2,1,0,2,1,2,0],4),([2,1,0,3,2],18),([3,1,0,0,0,0,1,0,2,0,1,0,1],11),([3,1,0,0,0,0,0,1,1,0,0,1,1],10),([3,2,0,0,3,2,0,0,0,0,3,0,0,1],11),([0],11)]),
([0,1,2,3,16,22],[([],0),([],0),([],0),([],0),([],18),([],20),([0,3,2,0,2,3,1,0,3,2],18),([2,0,0,2,0,1,0,3,0],18),([2,3,1,0,3,1,0,2],18),([0,0,3,1,2,0,1,1],18),([0,2,1],20),([2,3,1,0,2],18),([2,3,1,0,2],20),([1,0,2,3,2],20),([2,0,0,1,0,2,0,0,0,0,1,0],18),([2,3,1,0,3,1,0,3,1,0,2],18),([],0),([0,0,0,3,0,2,0,1,0,3,0],18),([0,0,0,1,2,0,2,0,1],18),([0,1,0,2,1,1,0,0,3],18),([0,3,0,0,3,0,0,0,1,0,2],18),([0,3,2,0,2,3,1,0,1,0,2],18),([],0),([2,1,0,2,1,1,0,0],18),([1,0,3,1,2],18),([2,1,0,3,2,1,0],18),([],21),([1,0,0,3,2,0,1,0,1,0],18),([0,2,3,2,0,2],18),([1,1,0,0,3,1,2],18),([0,2,1],18)]),
([0,1,2,4,6,19],[([],0),([],0),([],0),([],13),([],0),([0,1,1,0,1,2,1,0,1,0,0,3,0],16),([],0),([2,0,1,0,3,2,0,1,0],16),([0,1,1,0,1,0,3,0],16),([0,3,1,0,3,1,0,3,0,1,1,0],16),([2,3,1,0,1,1,0,1,0,3,0],16),([0,1,1,0,1,0,3,0,1,1],13),([2,0,1,0,2,0,2,0,2,0,3,0],16),([1,2,0,1,1,0,1,0,3,0],16),([0,1,2,1,0,1,0,3,1,0,3,1,0],13),([0,0,0,1,0,0,0,0,0,1,0,0,0],16),([3,0,3,1,0,3,1,0,3,0,1,1,0],16),([0,2,3,1,0,2,3,0,1,0],13),([0,1,0,3,0,0,1,0,0,0,0,0,0],13),([],0),([0,3,1,0,1,0,3,1,0,0,1,1,0],13),([0,2,0,2,0,2,0,0,0,0,2,3,0],16),([2,0,1,0,3,2,0,1,0,2],13),([0,1,1,0,1,0,0,3,2,0,1,0],16),([1],16),([3],13),([3,2,0,1,0,2,0,2,0,2,0,3,0],16),([0,0,1,2,1,0,1,0,0,0,0,0,0,0],16),([2,0,0,1,0,0,0,0,3,0,0,0,1],13),([1,0,3,2,0,0,3,0,1,0,0,3,0],16),([3,0,2,3,1,0,2,3,0,1,0],13)]),
([0,1,14,20,24,29],[([],0),([],0),([1],21),([0,2,0],21),([3,1],21),([1,0,3,0,1,1,0,0],21),([1,0,2,3,0,1,0,0],21),([1,0,3,1,0,1,0,0],21),([0,0,0,3,1,0,0],21),([3,0,3,2,0,0],21),([3,1,0,3,1,0,0],21),([2,3,1,0,0],21),([2,3,1,0,1,0,0],21),([1,0,3,1,0,0],21),([],0),([0,1,0,1,0,0],21),([0,3,2,0,0],21),([3,0,0],21),([3,0,0,0,3,0],21),([0,1,0,3,2,0,0],21),([],0),([0,1,0,0],21),([1,0,3,0],21),([0,1,0,2,0],21),([],0),([3,0,2,0],21),([0,3,2,0,1,0,0],21),([3,0,1,0,0],21),([0,0,0,3,0],21),([],0),([0,0],21)])]

def leaves : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,5,7],[0,1,2,3,4,5,9],[0,1,2,3,4,5,12],[0,1,2,3,4,5,16],[0,1,2,3,4,5,24],[0,1,2,3,4,5,25],[0,1,2,3,4,6,7],[0,1,2,3,4,6,8],[0,1,2,3,4,6,12],[0,1,2,3,4,6,16],[0,1,2,3,4,6,17],[0,1,2,3,4,6,18],[0,1,2,3,4,6,19],[0,1,2,3,4,6,24],[0,1,2,3,4,6,25],[0,1,2,3,4,7,13],[0,1,2,3,4,16,17],[0,1,2,3,4,16,22],[0,1,2,3,5,10,12],[0,1,2,3,5,16,22],[0,1,2,3,16,22,26]]

def pickGen (i : Nat) : PermCode := generators[i]?.getD ([],[])

def applyWord : List Nat → List Nat → List Nat
  | [], s => s
  | i::w, s => applyWord w (s.map (atP (pickGen i).1))

theorem genOK : generators.all genTest = true := by decide +kernel

def goodWord (w : List Nat) : Bool := w.all fun i => decide (i < generators.length)

theorem wordSafe {a b w s} (ok : goodWord w = true) (h : Safe a b (applyWord w s)) :
    Safe a b s := by
  induction w generalizing s with
  | nil => exact h
  | cons i w ih =>
    simp [goodWord] at ok
    have gen : genTest (pickGen i) = true := by
      apply List.all_eq_true.mp genOK
      simp only [pickGen, List.getElem?_eq_getElem ok.1, Option.getD_some]
      exact List.getElem_mem _
    exact transport gen (ih (List.all_eq_true.mpr fun j hj => decide_eq_true (ok.2 j hj)) h)

def layerTest (l : Layer) (next : List (List Nat)) : Bool := l.all fun z =>
  decide (z.1.length < 7) && points.all fun i =>
    z.1.contains i ||
    let p := z.2[i]?.getD ([],0)
    goodWord p.1 && decide (p.2 < next.length) &&
      (next[p.2]?.getD []).all (applyWord p.1 (i::z.1)).contains

def Sound (a b : Nat) (ss : List (List Nat)) : Prop := ∀ s ∈ ss, Safe a b s

theorem layerSafe {a b} (ha : 7 ≤ a) {l next} (ok : layerTest l next = true) (h : Sound a b next) :
    Sound a b (l.map Prod.fst) := by
  intro s hs
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hs
  obtain ⟨u, v⟩ := splitAnd (List.all_eq_true.mp ok z hz)
  apply extendSafe (Nat.lt_of_lt_of_le (of_decide_eq_true u) ha)
  intro i hi ni
  have zc : z.1.contains i = false := by simp [ni]
  have y := List.all_eq_true.mp v i hi
  rw [zc, Bool.false_or] at y
  let p := z.2[i]?.getD ([],0)
  obtain ⟨ww, ss⟩ := splitAnd y
  obtain ⟨gw, lim⟩ := splitAnd ww
  have lt : p.2 < next.length := of_decide_eq_true lim
  have mem : next[p.2]?.getD [] ∈ next := by
    rw [List.getElem?_eq_getElem lt]
    exact List.getElem_mem _
  apply wordSafe gw
  intro R C hr hc sub blue
  apply h _ mem R C hr hc _ blue
  intro j hj
  exact sub (by simpa using List.all_eq_true.mp ss j hj)

theorem check6 : layerTest layer6 leaves = true := by decide +kernel
theorem check5 : layerTest layer5 (layer6.map Prod.fst) = true := by decide +kernel
theorem check4 : layerTest layer4 (layer5.map Prod.fst) = true := by decide +kernel
theorem check3 : layerTest layer3 (layer4.map Prod.fst) = true := by decide +kernel
theorem check2 : layerTest layer2 (layer3.map Prod.fst) = true := by decide +kernel
theorem check1 : layerTest layer1 (layer2.map Prod.fst) = true := by decide +kernel
theorem check0 : layerTest layer0 (layer1.map Prod.fst) = true := by decide +kernel

theorem climb {a b} (ha : 7 ≤ a) (h7 : Sound a b leaves) : Safe a b [] := by
  have h6 : Sound a b (layer6.map Prod.fst) := layerSafe ha check6 h7
  have h5 : Sound a b (layer5.map Prod.fst) := layerSafe ha check5 h6
  have h4 : Sound a b (layer4.map Prod.fst) := layerSafe ha check4 h5
  have h3 : Sound a b (layer3.map Prod.fst) := layerSafe ha check3 h4
  have h2 : Sound a b (layer2.map Prod.fst) := layerSafe ha check2 h3
  have h1 : Sound a b (layer1.map Prod.fst) := layerSafe ha check1 h2
  have h0 : Sound a b (layer0.map Prod.fst) := layerSafe ha check0 h1
  exact h0 [] (by decide +kernel)

def leafTest79 (s : List Nat) : Bool := decide ((common false s).length < 9)

theorem leafSafe79 {s} (ok : leafTest79 s = true) : Safe 7 9 s := by
  intro R C _ hc sub blue
  have hlt : (common false s).length < 9 := of_decide_eq_true ok
  have hge := common_bound (s := s) hc (fun i hi => blue i (sub hi))
  omega

theorem endCheck79 : leaves.all leafTest79 = true := by decide +kernel

theorem sound7_79 : Sound 7 9 leaves :=
  fun s hs => leafSafe79 (List.all_eq_true.mp endCheck79 s hs)

def leafTest88 (s : List Nat) : Bool := decide (s.length < 8) && points.all fun i =>
  s.contains i || decide ((common false (i::s)).length < 8)

theorem leafSafe88 {s} (ok : leafTest88 s = true) : Safe 8 8 s := by
  obtain ⟨u, v⟩ := splitAnd ok
  apply extendSafe (of_decide_eq_true u)
  intro i hi ni R C _ hc sub blue
  have z := List.all_eq_true.mp v i hi
  simp [ni] at z
  have hge := common_bound (s := i::s) hc (fun j hj => blue j (sub hj))
  omega

theorem endCheck88 : leaves.all leafTest88 = true := by decide +kernel

theorem sound7_88 : Sound 8 8 leaves :=
  fun s hs => leafSafe88 (List.all_eq_true.mp endCheck88 s hs)

def neg31 (x : Nat) : Nat := (31 - x) % 31

theorem neg31_lt (x : Nat) : neg31 x < 31 :=
  Nat.mod_lt _ (by decide)

theorem neg31_inj {x y : Nat} (hx : x < 31) (hy : y < 31) (h : neg31 x = neg31 y) : x = y := by
  unfold neg31 at h; omega

theorem pg_transpose_neg {i j : Nat} (hi : i < 31) (hj : j < 31) :
    pg (neg31 j) (neg31 i) = pg i j := by
  unfold pg neg31
  have hmod : ((31 - i) % 31 + 31 - (31 - j) % 31) % 31 = (j + 31 - i) % 31 := by omega
  rw [hmod]

theorem map_neg31_sel {k s} (hs : Selection 31 k s) : Selection 31 k (s.map neg31) := by
  refine ⟨?_, by simp [hs.2.1], ?_⟩
  · have nd := hs.1
    have sub := hs.2.2
    clear hs
    induction s with
    | nil => simp
    | cons i l ih =>
      have hl : l ⊆ List.range 31 := fun _ h => sub (List.mem_cons_of_mem _ h)
      obtain ⟨ni, nl⟩ := List.nodup_cons.mp nd
      refine List.nodup_cons.mpr ⟨?_, ih nl hl⟩
      intro he
      obtain ⟨j, hj, eq⟩ := List.mem_map.mp he
      have hi31 : i < 31 := List.mem_range.mp (sub (by simp))
      have hj31 : j < 31 := List.mem_range.mp (hl hj)
      exact ni (neg31_inj hj31 hi31 eq ▸ hj)
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mpr (neg31_lt i)

theorem take_filter_lt31 {s : List Nat} {k : Nat}
    (hnd : s.Nodup) (hlen : k ≤ (s.filter (· < 31)).length) :
    Selection 31 k ((s.filter (· < 31)).take k) ∧ (s.filter (· < 31)).take k ⊆ s := by
  refine ⟨⟨(hnd.filter _).sublist (List.take_sublist _ _), ?_, ?_⟩, ?_⟩
  · simp [List.length_take, Nat.min_eq_left hlen]
  · intro x hx
    have hmem := List.mem_filter.mp (List.mem_of_mem_take hx)
    exact List.mem_range.mpr (of_decide_eq_true hmem.2)
  · intro x hx
    exact (List.mem_filter.mp (List.mem_of_mem_take hx)).1

theorem filter_lt31_ge_7 {s : List Nat} (hs : Selection 33 9 s) :
    7 ≤ (s.filter (· < 31)).length := by
  have hsub : s ⊆ s.filter (· < 31) ++ [31, 32] := by
    intro x hx
    have hx33 : x < 33 := List.mem_range.mp (hs.2.2 hx)
    by_cases hlt : x < 31
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hx, decide_eq_true hlt⟩)
    · have hcase : x = 31 ∨ x = 32 := by omega
      exact List.mem_append_right _ (by simp [hcase])
  have hle := hs.1.length_le_of_subset hsub
  simp [hs.2.1] at hle
  omega

theorem filter_lt31_ge_8 {s : List Nat} (hs : Selection 33 9 s) (h31 : 31 ∉ s) :
    8 ≤ (s.filter (· < 31)).length := by
  have hsub : s ⊆ s.filter (· < 31) ++ [32] := by
    intro x hx
    have hx33 : x < 33 := List.mem_range.mp (hs.2.2 hx)
    by_cases hlt : x < 31
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hx, decide_eq_true hlt⟩)
    · have hne : x ≠ 31 := fun e => h31 (e ▸ hx)
      have h32 : x = 32 := by omega
      exact List.mem_append_right _ (by simp [h32])
  have hle := hs.1.length_le_of_subset hsub
  simp [hs.2.1] at hle
  omega

theorem sel_of_fin {n k : Nat} (f : Fin k → Fin n)
    (hf : ∀ i j, i ≠ j → f i ≠ f j) :
    Selection n k (List.ofFn fun i => (f i).val) := by
  refine ⟨?_, by simp, ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij eq
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn] at eq
    have hne : (⟨i, hi⟩ : Fin k) ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
    exact hf ⟨i, hi⟩ ⟨j, hj⟩ hne (Fin.ext eq)
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact List.mem_range.mpr (f i).isLt

end BR29LowerCore

theorem pg_red : ¬ Box 31 31 2 2 pg true := by
  rintro ⟨R, C, ⟨nd, len, sub⟩, hc, h⟩
  match R with
  | [i, j] =>
    have t := List.all_eq_true.mp (List.all_eq_true.mp BR29LowerCore.redOK i (sub (by simp))) j (sub (by simp))
    have ne : i ≠ j := by simpa using nd
    simp [ne] at t
    have z := BR29LowerCore.common_bound hc h
    omega
  | [] | [_] | _::_::_::_ => simp at len

theorem pg_blue_7_9 : ¬ Box 31 31 7 9 pg false := by
  rintro ⟨R, C, hr, hc, h⟩
  exact BR29LowerCore.climb (Nat.le_refl 7) BR29LowerCore.sound7_79 R C hr hc (List.nil_subset _) h

theorem pg_blue_8_8 : ¬ Box 31 31 8 8 pg false := by
  rintro ⟨R, C, hr, hc, h⟩
  exact BR29LowerCore.climb (by omega) BR29LowerCore.sound7_88 R C hr hc (List.nil_subset _) h

theorem pg_blue_9_7 : ¬ Box 31 31 9 7 pg false := by
  rintro ⟨R, C, hR, hC, hblue⟩
  apply pg_blue_7_9
  refine ⟨C.map BR29LowerCore.neg31, R.map BR29LowerCore.neg31,
    BR29LowerCore.map_neg31_sel hC, BR29LowerCore.map_neg31_sel hR, ?_⟩
  intro i hi j hj
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
  rw [BR29LowerCore.pg_transpose_neg (List.mem_range.mp (hR.2.2 hr)) (List.mem_range.mp (hC.2.2 hc))]
  exact hblue r hr c hc

theorem w33_true_same_side {i j : Nat} (h : w33 i j = true) :
    (i < 31 ∧ j < 31) ∨ ((i = 31 ∨ i = 32) ∧ (j = 31 ∨ j = 32)) := by
  by_cases hi : i < 31
  · by_cases hj : j < 31
    · exact Or.inl ⟨hi, hj⟩
    · simp [w33, hi, hj] at h; omega
  · by_cases hj : j < 31
    · simp [w33, hi, hj] at h; omega
    · simp [w33, hi, hj] at h; omega

theorem w33_red : ¬ Box 33 33 2 2 w33 true := by
  rintro ⟨R, C, ⟨ndR, lenR, _⟩, ⟨ndC, lenC, _⟩, hred⟩
  match R, C with
  | [r1, r2], [c1, c2] =>
    have hneR : r1 ≠ r2 := by simpa using ndR
    have hneC : c1 ≠ c2 := by simpa using ndC
    have e11 : w33 r1 c1 = true := hred r1 (by simp) c1 (by simp)
    have e12 : w33 r1 c2 = true := hred r1 (by simp) c2 (by simp)
    have e21 : w33 r2 c1 = true := hred r2 (by simp) c1 (by simp)
    have e22 : w33 r2 c2 = true := hred r2 (by simp) c2 (by simp)
    have s11 := w33_true_same_side e11
    have s12 := w33_true_same_side e12
    have s21 := w33_true_same_side e21
    rcases s11 with ⟨hr1, hc1⟩ | ⟨hr1, hc1⟩
    · have hc2 : c2 < 31 := by rcases s12 with ⟨_, h⟩ | ⟨h, _⟩; exact h; omega
      have hr2 : r2 < 31 := by rcases s21 with ⟨h, _⟩ | ⟨_, h⟩; exact h; omega
      apply pg_red
      refine ⟨[r1, r2], [c1, c2], ⟨ndR, rfl, ?_⟩, ⟨ndC, rfl, ?_⟩, ?_⟩
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact List.mem_range.mpr (by omega)
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact List.mem_range.mpr (by omega)
      · intro x hx y hy
        simp at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · simpa [w33, hr1, hc1] using e11
        · simpa [w33, hr1, hc2] using e12
        · simpa [w33, hr2, hc1] using e21
        · simpa [w33, hr2, hc2] using e22
    · have hc2 : c2 = 31 ∨ c2 = 32 := by rcases s12 with ⟨h, _⟩ | ⟨_, h⟩; omega; exact h
      have hr2 : r2 = 31 ∨ r2 = 32 := by rcases s21 with ⟨_, h⟩ | ⟨h, _⟩; omega; exact h
      rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl <;>
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
      all_goals first | exact absurd rfl hneR | exact absurd rfl hneC | simp [w33] at e11 e12 e21 e22
  | [], _ | [_], _ | _::_::_::_, _ | _, [] | _, [_] | _, _::_::_::_ =>
    simp at lenR lenC

theorem w33_blue : ¬ Box 33 33 9 9 w33 false := by
  rintro ⟨R, C, hR, hC, hblue⟩
  by_cases h31R : 31 ∈ R
  · have hC31 : Selection 31 9 C := by
      refine ⟨hC.1, hC.2.1, ?_⟩
      intro j hj
      have hj33 : j < 33 := List.mem_range.mp (hC.2.2 hj)
      have hb : w33 31 j = false := hblue 31 h31R j hj
      have hne31 : j ≠ 31 := by intro e; subst e; simp [w33] at hb
      have hne32 : j ≠ 32 := by intro e; subst e; simp [w33] at hb
      exact List.mem_range.mpr (by omega)
    obtain ⟨hR7, hR7sub⟩ := BR29LowerCore.take_filter_lt31 hR.1 (BR29LowerCore.filter_lt31_ge_7 hR)
    apply pg_blue_7_9
    refine ⟨(R.filter (· < 31)).take 7, C, hR7, hC31, ?_⟩
    intro i hi j hj
    have hi31 : i < 31 := List.mem_range.mp (hR7.2.2 hi)
    have hj31 : j < 31 := List.mem_range.mp (hC31.2.2 hj)
    have hb := hblue i (hR7sub hi) j hj
    simpa [w33, hi31, hj31] using hb
  · by_cases h31C : 31 ∈ C
    · have hR31 : Selection 31 9 R := by
        refine ⟨hR.1, hR.2.1, ?_⟩
        intro i hi
        have hi33 : i < 33 := List.mem_range.mp (hR.2.2 hi)
        have hb : w33 i 31 = false := hblue i hi 31 h31C
        have hne31 : i ≠ 31 := by intro e; subst e; simp [w33] at hb
        have hne32 : i ≠ 32 := by intro e; subst e; simp [w33] at hb
        exact List.mem_range.mpr (by omega)
      obtain ⟨hC7, hC7sub⟩ := BR29LowerCore.take_filter_lt31 hC.1 (BR29LowerCore.filter_lt31_ge_7 hC)
      apply pg_blue_9_7
      refine ⟨R, (C.filter (· < 31)).take 7, hR31, hC7, ?_⟩
      intro i hi j hj
      have hi31 : i < 31 := List.mem_range.mp (hR31.2.2 hi)
      have hj31 : j < 31 := List.mem_range.mp (hC7.2.2 hj)
      have hb := hblue i hi j (hC7sub hj)
      simpa [w33, hi31, hj31] using hb
    · obtain ⟨hR8, hR8sub⟩ := BR29LowerCore.take_filter_lt31 hR.1 (BR29LowerCore.filter_lt31_ge_8 hR h31R)
      obtain ⟨hC8, hC8sub⟩ := BR29LowerCore.take_filter_lt31 hC.1 (BR29LowerCore.filter_lt31_ge_8 hC h31C)
      apply pg_blue_8_8
      refine ⟨(R.filter (· < 31)).take 8, (C.filter (· < 31)).take 8, hR8, hC8, ?_⟩
      intro i hi j hj
      have hi31 : i < 31 := List.mem_range.mp (hR8.2.2 hi)
      have hj31 : j < 31 := List.mem_range.mp (hC8.2.2 hj)
      have hb := hblue i (hR8sub hi) j (hC8sub hj)
      simpa [w33, hi31, hj31] using hb

theorem w33_valid : IsValidMatrix 33 33 9 9 w33 := ⟨w33_red, w33_blue⟩

theorem br_2_9_ge_34 : BipartiteRamseyGe 9 34 := by
  intro n _ lt
  have hn : n ≤ 33 := by omega
  exact ⟨w33, fun h => w33_red (h.grow hn hn), fun h => w33_blue (h.grow hn hn)⟩

theorem br_2_9_ge_34_fin :
    ∃ c : Fin 33 → Fin 33 → Bool,
      ¬ (∃ r s : Fin 2 → Fin 33,
          (∀ i j, i ≠ j → r i ≠ r j) ∧
          (∀ i j, i ≠ j → s i ≠ s j) ∧
          ∀ i j, c (r i) (s j) = true) ∧
      ¬ (∃ r s : Fin 9 → Fin 33,
          (∀ i j, i ≠ j → r i ≠ r j) ∧
          (∀ i j, i ≠ j → s i ≠ s j) ∧
          ∀ i j, c (r i) (s j) = false) := by
  refine ⟨fun i j => w33 i.val j.val, ?_, ?_⟩
  · rintro ⟨r, s, hr, hs, hred⟩
    apply w33_red
    refine ⟨List.ofFn (fun i => (r i).val), List.ofFn (fun j => (s j).val),
      BR29LowerCore.sel_of_fin r hr, BR29LowerCore.sel_of_fin s hs, ?_⟩
    intro x hx y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact hred i j
  · rintro ⟨r, s, hr, hs, hblue⟩
    apply w33_blue
    refine ⟨List.ofFn (fun i => (r i).val), List.ofFn (fun j => (s j).val),
      BR29LowerCore.sel_of_fin r hr, BR29LowerCore.sel_of_fin s hs, ?_⟩
    intro x hx y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact hblue i j

#check @br_2_9_ge_34
#check @br_2_9_ge_34_fin
#print axioms br_2_9_ge_34
#print axioms br_2_9_ge_34_fin
