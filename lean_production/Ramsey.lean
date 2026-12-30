import Std
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

abbrev Matrix := Nat → Nat → Bool

def Selection (n k : Nat) (s : List Nat) : Prop :=
  s.Nodup ∧ s.length = k ∧ s ⊆ List.range n

def Box (m n a b : Nat) (M : Matrix) (color : Bool) : Prop :=
  ∃ R C, Selection m a R ∧ Selection n b C ∧
    ∀ i ∈ R, ∀ j ∈ C, M i j = color

def IsValidMatrix (m n a b : Nat) (M : Matrix) : Prop :=
  ¬ Box m n 2 2 M true ∧ ¬ Box m n a b M false

def BipartiteRamseyGe (t N : Nat) : Prop :=
  ∀ n, 0 < n → n < N → ∃ M, IsValidMatrix n n t t M

def BipartiteRamseyLe (t N : Nat) : Prop :=
  0 < N ∧ ∀ M, ¬ IsValidMatrix N N t t M

def BipartiteRamseyEq (t N : Nat) : Prop :=
  BipartiteRamseyGe t N ∧ BipartiteRamseyLe t N

theorem Selection.grow {n m k s} (h : Selection n k s) (le : n ≤ m) : Selection m k s :=
  ⟨h.1, h.2.1, fun _ x => List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp (h.2.2 x)) le)⟩

theorem Box.grow {m n m' n' a b M c} (h : Box m n a b M c) (u : m ≤ m') (v : n ≤ n') :
    Box m' n' a b M c := by
  obtain ⟨r, s, hr, hs, w⟩ := h
  exact ⟨r, s, hr.grow u, hs.grow v, w⟩
