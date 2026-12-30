import Ramsey
import Counting
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace FlowDual

/-! ## Section 1: Integer sums over lists -/

def itot : L → (Nat → Int) → Int
  | [], _ => 0
  | a :: s, f => f a + itot s f

@[simp] theorem itot_nil (f) : itot [] f = 0 := rfl
@[simp] theorem itot_cons (a s f) : itot (a :: s) f = f a + itot s f := rfl

theorem itot_add (s : L) (f g : Nat → Int) :
    itot s (fun i => f i + g i) = itot s f + itot s g := by
  induction s with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem itot_mul_left (s : L) (a : Int) (f : Nat → Int) :
    itot s (fun i => a * f i) = a * itot s f := by
  induction s with
  | nil => simp
  | cons x l ih => simp [ih, Int.mul_add]

theorem itot_mul_right (s : L) (a : Int) (f : Nat → Int) :
    itot s (fun i => f i * a) = itot s f * a := by
  induction s with
  | nil => simp
  | cons x l ih => simp [ih, Int.add_mul]

theorem itot_const (s : L) (a : Int) :
    itot s (fun _ => a) = (s.length : Int) * a := by
  induction s with
  | nil => simp
  | cons x l ih =>
    simp only [itot_cons, ih, List.length_cons]
    have h : ((l.length + 1 : Nat) : Int) = (l.length : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]
    omega

theorem itot_le {s : L} {f g : Nat → Int} (h : ∀ i ∈ s, f i ≤ g i) :
    itot s f ≤ itot s g := by
  induction s with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    simp only [itot_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun j hj => h j (by simp [hj]))
    omega

theorem itot_congr {s : L} {f g : Nat → Int} (h : ∀ i ∈ s, f i = g i) :
    itot s f = itot s g :=
  Int.le_antisymm (itot_le fun i hi => Int.le_of_eq (h i hi))
    (itot_le fun i hi => Int.le_of_eq (h i hi).symm)

theorem itot_nonneg {s : L} {f : Nat → Int} (h : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ itot s f := by
  have z := itot_le (s := s) (f := fun _ => (0 : Int)) (g := f) h
  rw [itot_const, Int.mul_zero] at z
  exact z

theorem itot_nonpos {s : L} {f : Nat → Int} (h : ∀ i ∈ s, f i ≤ 0) :
    itot s f ≤ 0 := by
  have z := itot_le (s := s) (f := f) (g := fun _ => (0 : Int)) h
  rw [itot_const, Int.mul_zero] at z
  exact z

theorem itot_swap (s t : L) (f : Nat → Nat → Int) :
    itot s (fun i => itot t (f i)) = itot t (fun j => itot s (fun i => f i j)) := by
  induction s with
  | nil => simp [itot_const]
  | cons a l ih => simp [itot_add, ih]

theorem itot_filter (s : L) (p : Nat → Bool) (f : Nat → Int) :
    itot (s.filter p) f = itot s (fun j => if p j then f j else 0) := by
  induction s with
  | nil => rfl
  | cons a l ih => cases hp : p a <;> simp [hp, ih]

theorem itot_ofNat (s : L) (f : Nat → Nat) :
    itot s (fun i => (f i : Int)) = (tot s f : Int) := by
  induction s with
  | nil => rfl
  | cons a l ih => simp [ih]

/-! ## Section 2: Pair counts and upper bounds (Cap) -/

def choose2 (d : Nat) : Nat := d * (d - 1) / 2

theorem two_mul_choose2 (d : Nat) : 2 * choose2 d = d * (d - 1) := by
  unfold choose2
  induction d with
  | zero => decide
  | succ k ih =>
    have h : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => decide
      | succ m =>
        simp [Nat.add_mul, Nat.mul_add]
        omega
    simp only [Nat.add_sub_cancel]
    rw [h]
    omega

theorem rowPairsCap {M : Matrix} {R C : L} {a b : Nat} (h : Good M R C a b) :
    tot R (fun x => choose2 (deg M C x)) ≤ choose2 C.length := by
  have hm := mass (tr M) C R
  have htop := tot_le (s := C) (f := lost (tr M) C R)
    (g := fun j => deg (tr M) R j + (C.length - 1))
    (fun j hj => h.flip.lostCap hj)
  rw [tot_add, tot_const] at htop
  change tot C (lost (tr M) C R) ≤ E (tr M) C R + C.length * (C.length - 1) at htop
  rw [Etr, hm] at htop
  change tot R (fun x => deg M C x * deg M C x) ≤ E M R C + C.length * (C.length - 1) at htop
  have hsq : ∀ x ∈ R, 2 * choose2 (deg M C x) + deg M C x = deg M C x * deg M C x := by
    intro x _
    have h2 := two_mul_choose2 (deg M C x)
    cases hd : deg M C x with
    | zero => simp [choose2]
    | succ k =>
      rw [hd] at h2
      simp only [Nat.add_sub_cancel] at h2
      rw [h2, Nat.mul_add, Nat.mul_one]
  have hsum := tot_congr hsq
  rw [tot_add, tot_mul] at hsum
  change 2 * tot R (fun x => choose2 (deg M C x)) + E M R C = _ at hsum
  have hC := two_mul_choose2 C.length
  omega

theorem deg_le_len (M : Matrix) (C : L) (i : Nat) : deg M C i ≤ C.length := by
  have := splitCols M C i
  omega

theorem E_le_mul (M : Matrix) (R C : L) : E M R C ≤ R.length * C.length := by
  have h := tot_le (s := R) (f := deg M C) (g := fun _ => C.length) (fun i _ => deg_le_len M C i)
  rw [tot_const] at h
  exact h

def Cap (m n k : Nat) : Prop :=
  ∀ (a b : Nat) (M : Matrix) (R C : L),
    R.length = m → C.length = n → Good M R C a b → E M R C ≤ k

theorem Cap.trivial (m n : Nat) : Cap m n (m * n) := by
  intro _ _ M R C u v _
  rw [← u, ← v]
  exact E_le_mul M R C

theorem Cap.mono {m n k k' : Nat} (h : Cap m n k) (hle : k ≤ k') : Cap m n k' :=
  fun a b M R C u v g => Nat.le_trans (h a b M R C u v g) hle

theorem Cap.min {m n k1 k2 : Nat} (h1 : Cap m n k1) (h2 : Cap m n k2) : Cap m n (min k1 k2) :=
  fun a b M R C u v g => Nat.le_min.mpr ⟨h1 a b M R C u v g, h2 a b M R C u v g⟩

theorem Cap.flip {m n k : Nat} (h : Cap m n k) : Cap n m k := by
  intro a b M R C u v g
  rw [← Etr]
  exact h b a (tr M) C R v u g.flip

theorem Cap.reimanRow {m n k : Nat} (_hpos : 0 < m)
    (htest : let e := k + 1; let q := e / m; m * (q * (q + 1)) + n * (n - 1) < 2 * q * e) :
    Cap m n k := by
  intro a b M R C u v g
  by_cases hle : E M R C ≤ k
  · exact hle
  · exfalso
    dsimp only at htest
    have hpc := g.pairCap ((k + 1) / m)
    rw [u, v] at hpc
    have hmul : 2 * ((k + 1) / m) * (k + 1) ≤ 2 * ((k + 1) / m) * E M R C :=
      Nat.mul_le_mul_left (2 * ((k + 1) / m)) (by omega)
    omega

theorem Cap.reimanCol {m n k : Nat} (hpos : 0 < n)
    (htest : let e := k + 1; let q := e / n; n * (q * (q + 1)) + m * (m - 1) < 2 * q * e) :
    Cap m n k :=
  (Cap.reimanRow hpos htest).flip

theorem Cap.avgRow {m n c k : Nat} (hm : 1 < m) (prev : Cap (m - 1) n c)
    (htest : m * c < (m - 1) * (k + 1)) : Cap m n k := by
  intro a b M R C u v g
  have each : ∀ i ∈ R, E M R C ≤ deg M C i + c := by
    intro i hi
    have es := edgeSplit (M := M) (C := C) hi
    have hsub := prev a b M (R.erase i) C (by rw [List.length_erase_of_mem hi, u]) v
      (g.restrict List.erase_sublist (List.Sublist.refl _))
    omega
  have agg := tot_le (s := R) (f := fun _ => E M R C) (g := fun i => deg M C i + c) each
  rw [tot_const, tot_add, tot_const, u] at agg
  change m * E M R C ≤ E M R C + m * c at agg
  by_cases hle : E M R C ≤ k
  · exact hle
  · have hge : k + 1 ≤ E M R C := by omega
    have hmul := Nat.mul_le_mul_left (m - 1) hge
    have hsub : (m - 1) * E M R C + E M R C = m * E M R C := by
      rw [Nat.sub_mul, Nat.one_mul]
      have : E M R C ≤ m * E M R C := Nat.le_mul_of_pos_left _ (by omega)
      omega
    omega

theorem Cap.avgCol {m n c k : Nat} (hn : 1 < n) (prev : Cap m (n - 1) c)
    (htest : n * c < (n - 1) * (k + 1)) : Cap m n k :=
  (Cap.avgRow hn prev.flip htest).flip

/-! ## Section 3: Core elimination theorems (Hull and Coupled Flow Farkas) -/

theorem hull_row_contradiction {M : Matrix} {R C : L} {m n a b e : Nat}
    (u : R.length = m) (v : C.length = n) (_h : Good M R C a b) (he : E M R C = e)
    {A s c : Int} (hA : 0 ≤ A)
    (hpt : ∀ x ∈ R, s * (deg M C x : Int) + c ≤ A * (E M (R.erase x) (blueCols M C x) : Int))
    (hbud : let q := e / n;
      A * ((m : Int) * (e : Int) + (n : Int) * ((q * (q + 1) : Nat) : Int) -
        ((2 * q + 1 : Nat) : Int) * (e : Int)) < s * (e : Int) + (m : Int) * c) :
    False := by
  have hagg := itot_le hpt
  rw [itot_add, itot_mul_left, itot_ofNat, itot_const, itot_mul_left, itot_ofNat, u] at hagg
  change s * (E M R C : Int) + (m : Int) * c ≤
    A * (tot R (fun x => E M (R.erase x) (blueCols M C x)) : Int) at hagg
  rw [he] at hagg
  have hsplit : ∀ x ∈ R, lost M R C x + E M (R.erase x) (blueCols M C x) = e := by
    intro x hx
    rw [← residualSplit hx, he]
  have hsum := tot_congr hsplit
  rw [tot_add, tot_const, u] at hsum
  let q := e / n
  have hmass := massLower M R C q
  rw [he, v] at hmass
  have hres_le : (tot R (fun x => E M (R.erase x) (blueCols M C x)) : Int) ≤
      (m : Int) * (e : Int) + (n : Int) * ((q * (q + 1) : Nat) : Int) -
        ((2 * q + 1 : Nat) : Int) * (e : Int) := by
    omega
  have hmul := Int.mul_le_mul_of_nonneg_left hres_le hA
  exact Int.not_lt.mpr (Int.le_trans hagg hmul) hbud

theorem farkas_core {M : Matrix} {R C : L} {m n a b e : Nat}
    (u : R.length = m) (v : C.length = n) (h : Good M R C a b) (he : E M R C = e)
    (yR0 yR1 yC0 yC1 uRP uCP : Int) (huRP : 0 ≤ uRP) (huCP : 0 ≤ uCP)
    (yfR uRmax uRmin : Nat → Int) (huRmax : ∀ d, 0 ≤ uRmax d) (huRmin : ∀ d, 0 ≤ uRmin d)
    (yfC uCmax uCmin : Nat → Int) (huCmax : ∀ d, 0 ≤ uCmax d) (huCmin : ∀ d, 0 ≤ uCmin d)
    (minXR maxXR minXC maxXC : Nat → Nat)
    (hlostR : ∀ x ∈ R, minXR (deg M C x) ≤ lost M R C x ∧ lost M R C x ≤ maxXR (deg M C x))
    (hlostC : ∀ y ∈ C, minXC (deg (tr M) R y) ≤ lost (tr M) C R y ∧ lost (tr M) C R y ≤ maxXC (deg (tr M) R y))
    (hcolR : ∀ x ∈ R,
      0 ≤ yR0 + (deg M C x : Int) * yR1 + (choose2 (deg M C x) : Int) * uRP
          - (deg M C x : Int) * yfR (deg M C x)
          - (maxXR (deg M C x) : Int) * uRmax (deg M C x)
          + (minXR (deg M C x) : Int) * uRmin (deg M C x))
    (hcolC : ∀ y ∈ C,
      0 ≤ yC0 + (deg (tr M) R y : Int) * yC1 + (choose2 (deg (tr M) R y) : Int) * uCP
          - (deg (tr M) R y : Int) * yfC (deg (tr M) R y)
          - (maxXC (deg (tr M) R y) : Int) * uCmax (deg (tr M) R y)
          + (minXC (deg (tr M) R y) : Int) * uCmin (deg (tr M) R y))
    (hcolE : ∀ x ∈ R, ∀ y ∈ C, M x y = true →
      0 ≤ yfR (deg M C x) + yfC (deg (tr M) R y)
          + (deg (tr M) R y : Int) * (uRmax (deg M C x) - uRmin (deg M C x))
          + (deg M C x : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y)))
    (hrhs : (m : Int) * yR0 + (e : Int) * yR1 + (n : Int) * yC0 + (e : Int) * yC1
          + (choose2 n : Int) * uRP + (choose2 m : Int) * uCP < 0) :
    False := by
  let SR := itot R fun x =>
    yR0 + (deg M C x : Int) * yR1 + (choose2 (deg M C x) : Int) * uRP
    - (deg M C x : Int) * yfR (deg M C x)
    - (maxXR (deg M C x) : Int) * uRmax (deg M C x)
    + (minXR (deg M C x) : Int) * uRmin (deg M C x)
  let SC := itot C fun y =>
    yC0 + (deg (tr M) R y : Int) * yC1 + (choose2 (deg (tr M) R y) : Int) * uCP
    - (deg (tr M) R y : Int) * yfC (deg (tr M) R y)
    - (maxXC (deg (tr M) R y) : Int) * uCmax (deg (tr M) R y)
    + (minXC (deg (tr M) R y) : Int) * uCmin (deg (tr M) R y)
  let SE := itot R fun x => itot C fun y =>
    if M x y then
      yfR (deg M C x) + yfC (deg (tr M) R y)
      + (deg (tr M) R y : Int) * (uRmax (deg M C x) - uRmin (deg M C x))
      + (deg M C x : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y))
    else 0
  have hSR : 0 ≤ SR := itot_nonneg hcolR
  have hSC : 0 ≤ SC := itot_nonneg hcolC
  have hSE : 0 ≤ SE := itot_nonneg fun x hx => itot_nonneg fun y hy => by
    cases hxy : M x y
    · simp
    · simpa [hxy] using hcolE x hx y hy hxy
  have hSE_eq : SE =
      itot R (fun x => (deg M C x : Int) * yfR (deg M C x))
      + itot C (fun y => (deg (tr M) R y : Int) * yfC (deg (tr M) R y))
      + itot R (fun x => (lost M R C x : Int) * (uRmax (deg M C x) - uRmin (deg M C x)))
      + itot C (fun y => (lost (tr M) C R y : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y))) := by
    have hsplit_inner : ∀ x,
        itot C (fun y => if M x y then
          yfR (deg M C x) + yfC (deg (tr M) R y)
          + (deg (tr M) R y : Int) * (uRmax (deg M C x) - uRmin (deg M C x))
          + (deg M C x : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y))
        else 0) =
        itot C (fun y => if M x y then yfR (deg M C x) else 0)
        + itot C (fun y => if M x y then yfC (deg (tr M) R y) else 0)
        + itot C (fun y => if M x y then (deg (tr M) R y : Int) * (uRmax (deg M C x) - uRmin (deg M C x)) else 0)
        + itot C (fun y => if M x y then (deg M C x : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y)) else 0) := by
      intro x
      rw [← itot_add, ← itot_add, ← itot_add]
      apply itot_congr; intro y _; cases M x y <;> simp
    have hSE0 : SE =
        itot R (fun x => itot C (fun y => if M x y then yfR (deg M C x) else 0))
        + itot R (fun x => itot C (fun y => if M x y then yfC (deg (tr M) R y) else 0))
        + itot R (fun x => itot C (fun y => if M x y then (deg (tr M) R y : Int) * (uRmax (deg M C x) - uRmin (deg M C x)) else 0))
        + itot R (fun x => itot C (fun y => if M x y then (deg M C x : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y)) else 0)) := by
      dsimp only [SE]
      rw [← itot_add, ← itot_add, ← itot_add]
      exact itot_congr fun x _ => hsplit_inner x
    rw [hSE0]
    have h1 : itot R (fun x => itot C (fun y => if M x y then yfR (deg M C x) else 0)) =
        itot R (fun x => (deg M C x : Int) * yfR (deg M C x)) := by
      apply itot_congr; intro x _
      rw [← itot_filter, itot_const]; rfl
    have h2 : itot R (fun x => itot C (fun y => if M x y then yfC (deg (tr M) R y) else 0)) =
        itot C (fun y => (deg (tr M) R y : Int) * yfC (deg (tr M) R y)) := by
      rw [itot_swap]
      apply itot_congr; intro y _
      change itot R (fun i => if tr M y i then yfC (deg (tr M) R y) else 0) = _
      rw [← itot_filter R (tr M y) (fun _ => yfC (deg (tr M) R y)), itot_const]; rfl
    have h3 : itot R (fun x => itot C (fun y => if M x y then (deg (tr M) R y : Int) * (uRmax (deg M C x) - uRmin (deg M C x)) else 0)) =
        itot R (fun x => (lost M R C x : Int) * (uRmax (deg M C x) - uRmin (deg M C x))) := by
      apply itot_congr; intro x _
      rw [← itot_filter C (M x), itot_mul_right, itot_ofNat]; rfl
    have h4 : itot R (fun x => itot C (fun y => if M x y then (deg M C x : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y)) else 0)) =
        itot C (fun y => (lost (tr M) C R y : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y))) := by
      rw [itot_swap]
      apply itot_congr; intro y _
      change itot R (fun i => if tr M y i then (deg (tr (tr M)) C i : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y)) else 0) = _
      rw [← itot_filter R (tr M y), itot_mul_right, itot_ofNat]; rfl
    rw [h1, h2, h3, h4]
  have hR_bound :
      SR + itot R (fun x => (deg M C x : Int) * yfR (deg M C x))
         + itot R (fun x => (lost M R C x : Int) * (uRmax (deg M C x) - uRmin (deg M C x)))
      ≤ (m : Int) * yR0 + (e : Int) * yR1 + (choose2 n : Int) * uRP := by
    have hcomb :
        SR + itot R (fun x => (deg M C x : Int) * yfR (deg M C x))
           + itot R (fun x => (lost M R C x : Int) * (uRmax (deg M C x) - uRmin (deg M C x)))
        = itot R (fun x =>
            (yR0 + (deg M C x : Int) * yR1 + (choose2 (deg M C x) : Int) * uRP)
            + (((lost M R C x : Int) - (maxXR (deg M C x) : Int)) * uRmax (deg M C x)
               + ((minXR (deg M C x) : Int) - (lost M R C x : Int)) * uRmin (deg M C x))) := by
      dsimp only [SR]
      rw [← itot_add, ← itot_add]
      apply itot_congr; intro x _
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
      omega
    rw [hcomb, itot_add]
    have hneg : itot R (fun x =>
        ((lost M R C x : Int) - (maxXR (deg M C x) : Int)) * uRmax (deg M C x)
        + ((minXR (deg M C x) : Int) - (lost M R C x : Int)) * uRmin (deg M C x)) ≤ 0 := by
      apply itot_nonpos; intro x hx
      obtain ⟨hlo, hhi⟩ := hlostR x hx
      have h1 : ((lost M R C x : Int) - (maxXR (deg M C x) : Int)) * uRmax (deg M C x) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (huRmax _)
      have h2 : ((minXR (deg M C x) : Int) - (lost M R C x : Int)) * uRmin (deg M C x) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (huRmin _)
      omega
    have hmain : itot R (fun x => yR0 + (deg M C x : Int) * yR1 + (choose2 (deg M C x) : Int) * uRP)
        ≤ (m : Int) * yR0 + (e : Int) * yR1 + (choose2 n : Int) * uRP := by
      rw [itot_add, itot_add, itot_const, itot_mul_right, itot_ofNat, itot_mul_right, itot_ofNat, u]
      change (m : Int) * yR0 + (E M R C : Int) * yR1 +
        (tot R (fun x => choose2 (deg M C x)) : Int) * uRP ≤ _
      rw [he]
      have hpc : (tot R (fun x => choose2 (deg M C x)) : Int) ≤ (choose2 n : Int) := by
        have := rowPairsCap h; rw [v] at this; exact Int.ofNat_le.mpr this
      have hmul := Int.mul_le_mul_of_nonneg_right hpc huRP
      omega
    omega
  have hC_bound :
      SC + itot C (fun y => (deg (tr M) R y : Int) * yfC (deg (tr M) R y))
         + itot C (fun y => (lost (tr M) C R y : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y)))
      ≤ (n : Int) * yC0 + (e : Int) * yC1 + (choose2 m : Int) * uCP := by
    have hcomb :
        SC + itot C (fun y => (deg (tr M) R y : Int) * yfC (deg (tr M) R y))
           + itot C (fun y => (lost (tr M) C R y : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y)))
        = itot C (fun y =>
            (yC0 + (deg (tr M) R y : Int) * yC1 + (choose2 (deg (tr M) R y) : Int) * uCP)
            + (((lost (tr M) C R y : Int) - (maxXC (deg (tr M) R y) : Int)) * uCmax (deg (tr M) R y)
               + ((minXC (deg (tr M) R y) : Int) - (lost (tr M) C R y : Int)) * uCmin (deg (tr M) R y))) := by
      dsimp only [SC]
      rw [← itot_add, ← itot_add]
      apply itot_congr; intro y _
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
      omega
    rw [hcomb, itot_add]
    have hneg : itot C (fun y =>
        ((lost (tr M) C R y : Int) - (maxXC (deg (tr M) R y) : Int)) * uCmax (deg (tr M) R y)
        + ((minXC (deg (tr M) R y) : Int) - (lost (tr M) C R y : Int)) * uCmin (deg (tr M) R y)) ≤ 0 := by
      apply itot_nonpos; intro y hy
      obtain ⟨hlo, hhi⟩ := hlostC y hy
      have h1 : ((lost (tr M) C R y : Int) - (maxXC (deg (tr M) R y) : Int)) * uCmax (deg (tr M) R y) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (huCmax _)
      have h2 : ((minXC (deg (tr M) R y) : Int) - (lost (tr M) C R y : Int)) * uCmin (deg (tr M) R y) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (huCmin _)
      omega
    have hmain : itot C (fun y => yC0 + (deg (tr M) R y : Int) * yC1 + (choose2 (deg (tr M) R y) : Int) * uCP)
        ≤ (n : Int) * yC0 + (e : Int) * yC1 + (choose2 m : Int) * uCP := by
      rw [itot_add, itot_add, itot_const, itot_mul_right, itot_ofNat, itot_mul_right, itot_ofNat, v]
      change (n : Int) * yC0 + (E (tr M) C R : Int) * yC1 +
        (tot C (fun y => choose2 (deg (tr M) R y)) : Int) * uCP ≤ _
      rw [Etr, he]
      have hpc : (tot C (fun y => choose2 (deg (tr M) R y)) : Int) ≤ (choose2 m : Int) := by
        have := rowPairsCap h.flip; rw [u] at this; exact Int.ofNat_le.mpr this
      have hmul := Int.mul_le_mul_of_nonneg_right hpc huCP
      omega
    omega
  omega

/-! ## Section 4: Base-B Packed Nat Slot Arithmetic -/

def slot14 (x idx : Nat) : Nat := (x / 16384 ^ idx) % 16384

def slot12 (x idx : Nat) : Nat := (x / 4096 ^ idx) % 4096

theorem slot14_zero (idx : Nat) : slot14 0 idx = 0 := by
  simp [slot14]

theorem slot14_sub_ne {x idx j w : Nat} (hw : w = slot14 x idx) (hne : j ≠ idx) :
    slot14 (x - w * 16384 ^ idx) j = slot14 x j := by
  have hB : 0 < 16384 := by decide
  have hP : 0 < 16384 ^ idx := Nat.pow_pos hB
  let Q := (x / 16384 ^ idx) / 16384
  let R := x % 16384 ^ idx
  have hq : x / 16384 ^ idx = Q * 16384 + w := by
    have := Nat.div_add_mod (x / 16384 ^ idx) 16384
    rw [Nat.mul_comm] at this
    simpa [slot14, hw, Q] using this.symm
  have hx : x = (x / 16384 ^ idx) * 16384 ^ idx + R := by
    have := Nat.div_add_mod x (16384 ^ idx)
    rw [Nat.mul_comm] at this
    exact this.symm
  have hwlt : w < 16384 := by
    rw [hw]; exact Nat.mod_lt _ hB
  have hRlt : R < 16384 ^ idx := Nat.mod_lt x hP
  have hx_decomp : x = Q * (16384 * 16384 ^ idx) + w * 16384 ^ idx + R := by
    rw [hx, hq, Nat.add_mul, Nat.mul_assoc]
  have hsub : x - w * 16384 ^ idx = Q * (16384 * 16384 ^ idx) + R := by
    omega
  have hle : w * 16384 ^ idx ≤ x := by omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ idx by omega)
    have hpow : 16384 ^ idx = 16384 ^ j * (16384 * 16384 ^ d) := by
      rw [hd, Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
    have hmul : w * 16384 ^ idx = (w * 16384 ^ d * 16384) * 16384 ^ j := by
      rw [hpow]; ac_rfl
    have hxeq : x = (x - w * 16384 ^ idx) + (w * 16384 ^ d * 16384) * 16384 ^ j := by
      rw [← hmul]; omega
    unfold slot14
    calc ((x - w * 16384 ^ idx) / 16384 ^ j) % 16384
        = ((x - w * 16384 ^ idx) / 16384 ^ j + (w * 16384 ^ d) * 16384) % 16384 := by
            rw [Nat.add_mul_mod_self_right]
      _ = (((x - w * 16384 ^ idx) + (w * 16384 ^ d * 16384) * 16384 ^ j) / 16384 ^ j) % 16384 := by
            rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hB)]
      _ = (x / 16384 ^ j) % 16384 := by rw [← hxeq]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show idx + 1 ≤ j by omega)
    have hpow : 16384 ^ j = (16384 * 16384 ^ idx) * 16384 ^ d := by
      rw [hd, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      ac_rfl
    have hrem1 : R < 16384 * 16384 ^ idx := by
      have : 16384 ^ idx ≤ 16384 * 16384 ^ idx := Nat.le_mul_of_pos_left _ hB
      omega
    have hrem2 : w * 16384 ^ idx + R < 16384 * 16384 ^ idx := by
      have h2 : (w + 1) * 16384 ^ idx ≤ 16384 * 16384 ^ idx :=
        Nat.mul_le_mul_right _ hwlt
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
    have hBP : 0 < 16384 * 16384 ^ idx := Nat.mul_pos hB hP
    have ha : (x - w * 16384 ^ idx) / (16384 * 16384 ^ idx) = Q := by
      rw [hsub, Nat.mul_comm Q, Nat.mul_add_div hBP, Nat.div_eq_of_lt hrem1, Nat.add_zero]
    have hb : x / (16384 * 16384 ^ idx) = Q := by
      have hx' : x = (16384 * 16384 ^ idx) * Q + (w * 16384 ^ idx + R) := by
        rw [Nat.mul_comm (16384 * 16384 ^ idx)]; omega
      rw [hx', Nat.mul_add_div hBP, Nat.div_eq_of_lt hrem2, Nat.add_zero]
    have hdiv_eq : (x - w * 16384 ^ idx) / (16384 * 16384 ^ idx) = x / (16384 * 16384 ^ idx) := by
      rw [ha, hb]
    unfold slot14
    rw [hpow, ← Nat.div_div_eq_div_mul (x - w * 16384 ^ idx), ← Nat.div_div_eq_div_mul x, hdiv_eq]

theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases heq : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true heq) h

/-! ## Section 5: Static Functional Cap Table (Strong Induction on m + n) -/

def getCapFn (capFn : Nat → Nat → Nat) (m n : Nat) : Nat :=
  if Nat.blt m 38 && Nat.blt n 38 then
    if Nat.ble m n then min (m * n) (capFn m n)
    else min (m * n) (capFn n m)
  else m * n

def CapsValidFn (capFn : Nat → Nat → Nat) : Prop :=
  ∀ m n, Cap m n (getCapFn capFn m n)

def checkCapCell (capFn : Nat → Nat → Nat) (m n : Nat) : Bool :=
  let k := capFn m n
  Nat.ble (m * n) k ||
  (Nat.blt 0 m &&
    let e := k + 1
    let q := e / m
    Nat.blt (m * (q * (q + 1)) + n * (n - 1)) (2 * q * e)) ||
  (Nat.blt 0 n &&
    let e := k + 1
    let q := e / n
    Nat.blt (n * (q * (q + 1)) + m * (m - 1)) (2 * q * e)) ||
  (Nat.blt 1 m && Nat.blt (m * getCapFn capFn (m - 1) n) ((m - 1) * (k + 1))) ||
  (Nat.blt 1 n && Nat.blt (n * getCapFn capFn m (n - 1)) ((n - 1) * (k + 1)))

def allIntervalAux (p : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, d => p d && allIntervalAux p rem (d + 1)

def allInterval (lo hi : Nat) (p : Nat → Bool) : Bool :=
  allIntervalAux p (hi + 1 - lo) lo

theorem allIntervalAux_true {p : Nat → Bool} {rem lo d : Nat}
    (h : allIntervalAux p rem lo = true) (h1 : lo ≤ d) (h2 : d < lo + rem) :
    p d = true := by
  induction rem generalizing lo with
  | zero => omega
  | succ rem ih =>
    simp only [allIntervalAux, Bool.and_eq_true] at h
    by_cases heq : lo = d
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

theorem allInterval_true {lo hi d : Nat} {p : Nat → Bool}
    (h : allInterval lo hi p = true) (h1 : lo ≤ d) (h2 : d ≤ hi) :
    p d = true :=
  allIntervalAux_true h h1 (by omega)

def checkAllCaps (capFn : Nat → Nat → Nat) : Bool :=
  allInterval 1 37 fun m => allInterval m 37 fun n => checkCapCell capFn m n

theorem checkAllCaps_sound {capFn : Nat → Nat → Nat} (hok : checkAllCaps capFn = true) :
    CapsValidFn capFn := by
  have hstrong : ∀ s m n, m + n = s → Cap m n (getCapFn capFn m n) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro m n hsum
      by_cases hlt : m < 38 ∧ n < 38
      · obtain ⟨hm38, hn38⟩ := hlt
        by_cases hzero : m = 0 ∨ n = 0
        · rcases hzero with rfl | rfl
          · exact (Cap.trivial 0 n).mono (by simp [getCapFn])
          · exact (Cap.trivial m 0).mono (by simp [getCapFn])
        · have hm0 : 0 < m := by omega
          have hn0 : 0 < n := by omega
          have hcell_of_le : ∀ m' n', 1 ≤ m' → m' ≤ n' → n' ≤ 37 → m' + n' = s →
              Cap m' n' (capFn m' n') := by
            intro m' n' hm' hle' hn' hsum'
            unfold checkAllCaps at hok
            have hm_row := allInterval_true hok hm' (by omega : m' ≤ 37)
            have hc := allInterval_true hm_row hle' hn'
            unfold checkCapCell at hc
            dsimp only at hc
            simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
            rcases hc with (((h1 | ⟨hm0', h2⟩) | ⟨hn0', h3⟩) | ⟨hm1', h4⟩) | ⟨hn1', h5⟩
            · exact (Cap.trivial m' n').mono h1
            · exact Cap.reimanRow hm0' h2
            · exact Cap.reimanCol hn0' h3
            · exact Cap.avgRow hm1' (ih (m' - 1 + n') (by omega) (m' - 1) n' rfl) h4
            · exact Cap.avgCol hn1' (ih (m' + (n' - 1)) (by omega) m' (n' - 1) rfl) h5
          unfold getCapFn
          have hb : (Nat.blt m 38 && Nat.blt n 38) = true := by simp [Nat.blt_eq, hm38, hn38]
          simp only [hb, ↓reduceIte]
          by_cases hle : m ≤ n
          · have hble : Nat.ble m n = true := Nat.ble_eq.mpr hle
            simp only [hble, ↓reduceIte]
            exact Cap.min (Cap.trivial m n) (hcell_of_le m n hm0 hle (by omega) hsum)
          · have hble : Nat.ble m n = false := by
              cases h : Nat.ble m n
              · rfl
              · exact absurd (Nat.ble_eq.mp h) hle
            simp only [hble, Bool.false_eq_true, ↓reduceIte]
            exact Cap.min (Cap.trivial m n) (hcell_of_le n m hn0 (by omega) (by omega) (by omega)).flip
      · unfold getCapFn
        have hb : (Nat.blt m 38 && Nat.blt n 38) = false := by
          cases h : (Nat.blt m 38 && Nat.blt n 38)
          · rfl
          · simp only [Bool.and_eq_true, Nat.blt_eq] at h
            exact absurd h hlt
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact Cap.trivial m n
  intro m n
  exact hstrong (m + n) m n rfl

/-! ## Section 6: Static Functional Lower Bound Table -/

def isCanon (m n a b : Nat) : Bool :=
  Nat.blt m n || (Nat.beq m n && Nat.ble a b)

def getLbFn (lbFn : Nat → Nat → Nat → Nat → Nat) (m n a b : Nat) : Nat :=
  if Nat.blt m a || Nat.blt n b then 0
  else if Nat.beq a 1 then m * (n + 1 - b)
  else if Nat.beq b 1 then n * (m + 1 - a)
  else if Nat.blt 1 a && Nat.blt 1 b && Nat.blt m 38 && Nat.blt n 38 && Nat.blt a 10 && Nat.blt b 10 then
    if isCanon m n a b then lbFn m n a b
    else lbFn n m b a
  else 0

def LbsValidBelow (lbFn : Nat → Nat → Nat → Nat → Nat) (s : Nat) : Prop :=
  ∀ m n a b, m + n < s → Bound m n a b (getLbFn lbFn m n a b)

def LbsValidFn (lbFn : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ m n a b, Bound m n a b (getLbFn lbFn m n a b)

/-! ## Section 7: Degree Feasibility, Stabilization, and Per-e Refutation -/

def degFeasibleFast (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (m n a b e oppMin lbRem capRem d : Nat) : Bool :=
  if Nat.ble d n && Nat.ble d e then
    let rem := e - d
    if Nat.ble lbRem rem && Nat.ble rem capRem then
      let xLo := max d (d * oppMin)
      let xHi := if Nat.beq d 0 then 0 else min e (d + m - 1)
      if Nat.ble xLo xHi && Nat.ble xLo e then
        let lbRes := getLbFn lbFn (m - 1) (n - d) (a - 1) b
        let capRes := getCapFn capFn (m - 1) (n - d)
        Nat.ble (max lbRes (e - xHi)) (min capRes (e - xLo))
      else false
    else false
  else false

def degFeasible (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (m n a b e oppMin d : Nat) : Bool :=
  degFeasibleFast capFn lbFn m n a b e oppMin
    (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n) d

def degLoRes (lbFn : Nat → Nat → Nat → Nat → Nat) (m n a b e d : Nat) : Nat :=
  let xHi := if Nat.beq d 0 then 0 else min e (d + m - 1)
  max (getLbFn lbFn (m - 1) (n - d) (a - 1) b) (e - xHi)

def degHiRes (capFn : Nat → Nat → Nat) (m n e oppMin d : Nat) : Nat :=
  let xLo := max d (d * oppMin)
  min (getCapFn capFn (m - 1) (n - d)) (e - xLo)

def degMinX (capFn : Nat → Nat → Nat) (m n e oppMin d : Nat) : Nat :=
  max d (e - degHiRes capFn m n e oppMin d)

def degMaxX (lbFn : Nat → Nat → Nat → Nat → Nat) (m n a b e d : Nat) : Nat :=
  min (if Nat.beq d 0 then 0 else d + m - 1) (e - degLoRes lbFn m n a b e d)

theorem lost_zero_of_deg_zero {M : Matrix} {R C : L} {x : Nat} (hd : deg M C x = 0) :
    lost M R C x = 0 := by
  unfold deg at hd
  have hnil : C.filter (M x) = [] := List.eq_nil_of_length_eq_zero hd
  unfold lost
  rw [hnil]
  rfl

theorem lost_ge_mul_opp {M : Matrix} {R C : L} {x oppMin : Nat} (hx : x ∈ R)
    (hopp : ∀ y ∈ C, oppMin ≤ deg (tr M) R y) :
    max (deg M C x) (deg M C x * oppMin) ≤ lost M R C x := by
  have h1 : ∀ y ∈ C.filter (M x), 1 ≤ deg (tr M) R y := by
    intro y hy
    obtain ⟨_, hxy⟩ := List.mem_filter.mp hy
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, hxy⟩ : x ∈ R.filter ((tr M) y))
  have h2 : ∀ y ∈ C.filter (M x), oppMin ≤ deg (tr M) R y := by
    intro y hy
    exact hopp y (List.mem_filter.mp hy).1
  have t1 := tot_le (s := C.filter (M x)) (f := fun _ => 1) (g := deg (tr M) R) h1
  rw [tot_const, Nat.mul_one] at t1
  have t2 := tot_le (s := C.filter (M x)) (f := fun _ => oppMin) (g := deg (tr M) R) h2
  rw [tot_const] at t2
  exact Nat.max_le.mpr ⟨t1, t2⟩

theorem row_deg_facts {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    (hcap : CapsValidFn capFn)
    {M : Matrix} {R C : L} {m n a b e oppMin : Nat}
    (hlb : LbsValidBelow lbFn (m + n))
    (hm : 0 < m) (ha : 0 < a) (u : R.length = m) (v : C.length = n)
    (h : Good M R C a b) (he : E M R C = e)
    (hopp : ∀ y ∈ C, oppMin ≤ deg (tr M) R y) :
    ∀ x ∈ R,
      e - getCapFn capFn (m - 1) n ≤ deg M C x ∧
      deg M C x ≤ min n (e - getLbFn lbFn (m - 1) n a b) ∧
      degFeasible capFn lbFn m n a b e oppMin (deg M C x) = true ∧
      degLoRes lbFn m n a b e (deg M C x) ≤ E M (R.erase x) (blueCols M C x) ∧
      degMinX capFn m n e oppMin (deg M C x) ≤ lost M R C x ∧
      lost M R C x ≤ degMaxX lbFn m n a b e (deg M C x) := by
  intro x hx
  let d := deg M C x
  change e - getCapFn capFn (m - 1) n ≤ d ∧
    d ≤ min n (e - getLbFn lbFn (m - 1) n a b) ∧
    degFeasible capFn lbFn m n a b e oppMin d = true ∧
    degLoRes lbFn m n a b e d ≤ E M (R.erase x) (blueCols M C x) ∧
    degMinX capFn m n e oppMin d ≤ lost M R C x ∧
    lost M R C x ≤ degMaxX lbFn m n a b e d
  have hd_n : d ≤ n := by rw [← v]; exact deg_le_len M C x
  have hes := edgeSplit (M := M) (C := C) hx
  rw [he] at hes
  have hd_e : d ≤ e := by omega
  have hrem_eq : E M (R.erase x) C = e - d := by omega
  have hlenR : (R.erase x).length = m - 1 := by rw [List.length_erase_of_mem hx, u]
  have hrem_lo : getLbFn lbFn (m - 1) n a b ≤ e - d := by
    rw [← hrem_eq]
    exact hlb (m - 1) n a b (by omega) M (R.erase x) C hlenR v
      (h.restrict List.erase_sublist (List.Sublist.refl _))
  have hrem_hi : e - d ≤ getCapFn capFn (m - 1) n := by
    rw [← hrem_eq]
    exact hcap (m - 1) n a b M (R.erase x) C hlenR v
      (h.restrict List.erase_sublist (List.Sublist.refl _))
  have hres_split := residualSplit (M := M) (C := C) hx
  rw [he] at hres_split
  have hlost_lo : max d (d * oppMin) ≤ lost M R C x := lost_ge_mul_opp hx hopp
  have hlost_e : lost M R C x ≤ e := by omega
  have hlost_hi_raw : lost M R C x ≤ (if Nat.beq d 0 then 0 else d + m - 1) := by
    by_cases hdz : d = 0
    · simp only [hdz, Nat.beq_refl, ↓reduceIte]
      exact Nat.le_of_eq (lost_zero_of_deg_zero hdz)
    · have hb : Nat.beq d 0 = false := nat_beq_false hdz
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hlc := h.lostCap hx
      rw [u] at hlc
      change lost M R C x ≤ d + (m - 1) at hlc
      omega
  have hlost_hi : lost M R C x ≤ (if Nat.beq d 0 then 0 else min e (d + m - 1)) := by
    by_cases hdz : d = 0
    · simp only [hdz, Nat.beq_refl, ↓reduceIte]
      exact Nat.le_of_eq (lost_zero_of_deg_zero hdz)
    · have hb : Nat.beq d 0 = false := nat_beq_false hdz
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hlost_hi_raw ⊢
      exact Nat.le_min.mpr ⟨hlost_e, hlost_hi_raw⟩
  have hblue_len : (blueCols M C x).length = n - d := by
    have := splitCols M C x; rw [v] at this; omega
  have hdrop := h.drop ha hx
  have hres_lb : getLbFn lbFn (m - 1) (n - d) (a - 1) b ≤ E M (R.erase x) (blueCols M C x) :=
    hlb (m - 1) (n - d) (a - 1) b (by omega) M (R.erase x) (blueCols M C x) hlenR hblue_len hdrop
  have hres_cap : E M (R.erase x) (blueCols M C x) ≤ getCapFn capFn (m - 1) (n - d) :=
    hcap (m - 1) (n - d) (a - 1) b M (R.erase x) (blueCols M C x) hlenR hblue_len hdrop
  have hloRes : degLoRes lbFn m n a b e d ≤ E M (R.erase x) (blueCols M C x) := by
    unfold degLoRes; exact Nat.max_le.mpr ⟨hres_lb, by omega⟩
  have hhiRes : E M (R.erase x) (blueCols M C x) ≤ degHiRes capFn m n e oppMin d := by
    unfold degHiRes; exact Nat.le_min.mpr ⟨hres_cap, by omega⟩
  refine ⟨by omega, Nat.le_min.mpr ⟨hd_n, by omega⟩, ?_, hloRes, ?_, ?_⟩
  · unfold degFeasible degFeasibleFast
    have h1 : (Nat.ble d n && Nat.ble d e) = true := by
      simp [Nat.ble_eq, hd_n, hd_e]
    have h2 : (Nat.ble (getLbFn lbFn (m - 1) n a b) (e - d) && Nat.ble (e - d) (getCapFn capFn (m - 1) n)) = true := by
      simp [Nat.ble_eq, hrem_lo, hrem_hi]
    have h3 : (Nat.ble (max d (d * oppMin)) (if Nat.beq d 0 then 0 else min e (d + m - 1)) &&
               Nat.ble (max d (d * oppMin)) e) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    dsimp only
    simp only [h1, h2, h3, ↓reduceIte]
    exact Nat.ble_eq.mpr (Nat.le_trans hloRes hhiRes)
  · unfold degMinX
    exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) hlost_lo, by omega⟩
  · unfold degMaxX
    exact Nat.le_min.mpr ⟨hlost_hi_raw, by omega⟩

def findMinDegAux (f : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | rem + 1, d => if f d then some d else findMinDegAux f rem (d + 1)

def findMinDeg (f : Nat → Bool) (hi d : Nat) : Option Nat :=
  findMinDegAux f (hi + 1 - d) d

theorem findMinDegAux_none {f : Nat → Bool} {rem d k : Nat}
    (hnone : findMinDegAux f rem d = none) (hdk : d ≤ k) (hk : k < d + rem) :
    f k = false := by
  induction rem generalizing d with
  | zero => omega
  | succ rem ih =>
    simp only [findMinDegAux] at hnone
    split at hnone
    · cases hnone
    · rename_i hfd
      by_cases heq : d = k
      · subst heq; exact Bool.eq_false_iff.mpr (by simpa using hfd)
      · exact ih hnone (by omega) (by omega)

theorem findMinDegAux_some {f : Nat → Bool} {rem d r k : Nat}
    (hsome : findMinDegAux f rem d = some r) (hdk : d ≤ k) (hkr : k < r) :
    f k = false := by
  induction rem generalizing d with
  | zero => cases hsome
  | succ rem ih =>
    simp only [findMinDegAux] at hsome
    split at hsome
    · injection hsome with hr; omega
    · rename_i hfd
      by_cases heq : d = k
      · subst heq; exact Bool.eq_false_iff.mpr (by simpa using hfd)
      · exact ih hsome (by omega)

theorem findMinDeg_none {f : Nat → Bool} {hi d k : Nat}
    (hnone : findMinDeg f hi d = none) (hdk : d ≤ k) (hkh : k ≤ hi) :
    f k = false :=
  findMinDegAux_none hnone hdk (by omega)

theorem findMinDeg_some {f : Nat → Bool} {hi d r k : Nat}
    (hsome : findMinDeg f hi d = some r) (hdk : d ≤ k) (hkr : k < r) :
    f k = false :=
  findMinDegAux_some hsome hdk hkr

def stabilizeLoop (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (m n a b e lbRemR capRemR lbRemC capRemC : Nat) :
    Nat → Nat → Nat → Option (Nat × Nat)
  | 0, rMin, cMin =>
    if Nat.blt e (rMin * m) || Nat.blt e (cMin * n) then none else some (rMin, cMin)
  | fuel + 1, rMin, cMin =>
    if Nat.blt e (rMin * m) || Nat.blt e (cMin * n) then none
    else
      let rHi := min n (e - lbRemR)
      let cHi := min m (e - lbRemC)
      match findMinDeg (degFeasibleFast capFn lbFn m n a b e cMin lbRemR capRemR) rHi rMin,
            findMinDeg (degFeasibleFast capFn lbFn n m b a e rMin lbRemC capRemC) cHi cMin with
      | some nr, some nc =>
        if Nat.ble nr rMin && Nat.ble nc cMin then some (rMin, cMin)
        else stabilizeLoop capFn lbFn m n a b e lbRemR capRemR lbRemC capRemC fuel (max rMin nr) (max cMin nc)
      | _, _ => none

theorem min_deg_sum_le {M : Matrix} {R C : L} {m e rMin : Nat}
    (u : R.length = m) (he : E M R C = e) (hr : ∀ x ∈ R, rMin ≤ deg M C x) :
    rMin * m ≤ e := by
  have h := tot_le (s := R) (f := fun _ => rMin) (g := deg M C) hr
  rw [tot_const, u] at h
  change m * rMin ≤ E M R C at h
  rw [he, Nat.mul_comm] at h
  exact h

theorem stabilizeLoop_sound {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    (hcap : CapsValidFn capFn)
    {M : Matrix} {R C : L} {m n a b e fuel rMin cMin : Nat}
    (hlb : LbsValidBelow lbFn (m + n))
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (u : R.length = m) (v : C.length = n) (h : Good M R C a b) (he : E M R C = e)
    (hr : ∀ x ∈ R, rMin ≤ deg M C x) (hc : ∀ y ∈ C, cMin ≤ deg (tr M) R y) :
    match stabilizeLoop capFn lbFn m n a b e
      (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n)
      (getLbFn lbFn (n - 1) m b a) (getCapFn capFn (n - 1) m) fuel rMin cMin with
    | none => False
    | some (r', c') =>
      (∀ x ∈ R, r' ≤ deg M C x) ∧ (∀ y ∈ C, c' ≤ deg (tr M) R y) := by
  have hlb' : LbsValidBelow lbFn (n + m) := by
    intro m' n' a' b' hlt; exact hlb m' n' a' b' (by omega)
  induction fuel generalizing rMin cMin with
  | zero =>
    dsimp only [stabilizeLoop]
    by_cases hbad : (Nat.blt e (rMin * m) || Nat.blt e (cMin * n)) = true
    · simp only [hbad, ↓reduceIte]
      simp only [Bool.or_eq_true, Nat.blt_eq] at hbad
      rcases hbad with h1 | h2
      · have := min_deg_sum_le u he hr; omega
      · have := min_deg_sum_le v (by rw [Etr, he]) hc; omega
    · simp only [hbad]
      exact ⟨hr, hc⟩
  | succ fuel ih =>
    dsimp only [stabilizeLoop]
    by_cases hbad : (Nat.blt e (rMin * m) || Nat.blt e (cMin * n)) = true
    · simp only [hbad, ↓reduceIte]
      simp only [Bool.or_eq_true, Nat.blt_eq] at hbad
      rcases hbad with h1 | h2
      · have := min_deg_sum_le u he hr; omega
      · have := min_deg_sum_le v (by rw [Etr, he]) hc; omega
    · simp only [hbad]
      have hRall := row_deg_facts hcap hlb hm ha u v h he hc
      have hCall := row_deg_facts hcap hlb' hn hb v u h.flip (by rw [Etr, he]) hr
      cases hfr : findMinDeg
          (degFeasibleFast capFn lbFn m n a b e cMin (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n))
          (min n (e - getLbFn lbFn (m - 1) n a b)) rMin with
      | none =>
        have hne : R ≠ [] := by intro h0; rw [h0] at u; simp at u; omega
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
        have hxm : x ∈ R := by simp [hx]
        have hf := findMinDeg_none hfr (hr x hxm) (hRall x hxm).2.1
        have htr : degFeasibleFast capFn lbFn m n a b e cMin (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n) (deg M C x) = true :=
          (hRall x hxm).2.2.1
        rw [htr] at hf
        cases hf
      | some nr =>
        cases hfc : findMinDeg
            (degFeasibleFast capFn lbFn n m b a e rMin (getLbFn lbFn (n - 1) m b a) (getCapFn capFn (n - 1) m))
            (min m (e - getLbFn lbFn (n - 1) m b a)) cMin with
        | none =>
          have hne : C ≠ [] := by intro h0; rw [h0] at v; simp at v; omega
          obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
          have hym : y ∈ C := by simp [hy]
          have hf := findMinDeg_none hfc (hc y hym) (hCall y hym).2.1
          have htr : degFeasibleFast capFn lbFn n m b a e rMin (getLbFn lbFn (n - 1) m b a) (getCapFn capFn (n - 1) m) (deg (tr M) R y) = true :=
            (hCall y hym).2.2.1
          rw [htr] at hf
          cases hf
        | some nc =>
          by_cases hstop : (Nat.ble nr rMin && Nat.ble nc cMin) = true
          · simp only [hstop, ↓reduceIte]
            exact ⟨hr, hc⟩
          · simp only [hstop]
            have hr' : ∀ x ∈ R, max rMin nr ≤ deg M C x := by
              intro x hx
              refine Nat.max_le.mpr ⟨hr x hx, ?_⟩
              by_cases hlt : deg M C x < nr
              · have hf := findMinDeg_some hfr (hr x hx) hlt
                have htr : degFeasibleFast capFn lbFn m n a b e cMin (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n) (deg M C x) = true :=
                  (hRall x hx).2.2.1
                rw [htr] at hf
                cases hf
              · omega
            have hc' : ∀ y ∈ C, max cMin nc ≤ deg (tr M) R y := by
              intro y hy
              refine Nat.max_le.mpr ⟨hc y hy, ?_⟩
              by_cases hlt : deg (tr M) R y < nc
              · have hf := findMinDeg_some hfc (hc y hy) hlt
                have htr : degFeasibleFast capFn lbFn n m b a e rMin (getLbFn lbFn (n - 1) m b a) (getCapFn capFn (n - 1) m) (deg (tr M) R y) = true :=
                  (hCall y hy).2.2.1
                rw [htr] at hf
                cases hf
              · omega
            exact ih hr' hc'

/-! ## Section 8: Checkers for Hull, Discrete DP, and Farkas EProofs -/

inductive EProof where
  | rangeEmpty
  | hullRow (stab : Bool) (A s c : Int)
  | hullCol (stab : Bool) (A s c : Int)
  | dpRow (stab : Bool)
  | dpCol (stab : Bool)
  | farkas (yEq yUb : List Int)

def checkHullDeg (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (m n a b e oppMin lbRem capRem : Nat) (A s c : Int) (d : Nat) : Bool :=
  if Nat.ble d n && Nat.ble d e then
    let rem := e - d
    if Nat.ble lbRem rem && Nat.ble rem capRem then
      let xLo := max d (d * oppMin)
      let xHi := if Nat.beq d 0 then 0 else min e (d + m - 1)
      if Nat.ble xLo xHi && Nat.ble xLo e then
        let lbRes := getLbFn lbFn (m - 1) (n - d) (a - 1) b
        let capRes := getCapFn capFn (m - 1) (n - d)
        let loRes := max lbRes (e - xHi)
        let hiRes := min capRes (e - xLo)
        if Nat.ble loRes hiRes then
          decide (s * (d : Int) + c ≤ A * (loRes : Int))
        else true
      else true
    else true
  else true

def checkHullSide (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (m n a b e oppMin lbRem capRem : Nat) (A s c : Int) : Bool :=
  decide (0 ≤ A) &&
  let q := e / n
  decide (A * ((m : Int) * (e : Int) + (n : Int) * ((q * (q + 1) : Nat) : Int) -
    ((2 * q + 1 : Nat) : Int) * (e : Int)) < s * (e : Int) + (m : Int) * c) &&
  let dLo := e - capRem
  let dHi := min n (e - lbRem)
  allInterval dLo dHi (checkHullDeg capFn lbFn m n a b e oppMin lbRem capRem A s c)

theorem checkHullSide_sound {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    (hcap : CapsValidFn capFn)
    {M : Matrix} {R C : L} {m n a b e oppMin : Nat} {A s c : Int}
    (hlb : LbsValidBelow lbFn (m + n))
    (hm : 0 < m) (ha : 0 < a) (u : R.length = m) (v : C.length = n)
    (h : Good M R C a b) (he : E M R C = e)
    (hopp : ∀ y ∈ C, oppMin ≤ deg (tr M) R y)
    (hok : checkHullSide capFn lbFn m n a b e oppMin
      (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n) A s c = true) :
    False := by
  unfold checkHullSide at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hA, hbud, hall⟩ := hok
  apply hull_row_contradiction u v h he hA _ hbud
  intro x hx
  have hfacts := row_deg_facts hcap hlb hm ha u v h he hopp x hx
  have hpt := allInterval_true hall hfacts.1 hfacts.2.1
  have hfeas := hfacts.2.2.1
  unfold checkHullDeg at hpt
  unfold degFeasible degFeasibleFast at hfeas
  dsimp only at hpt hfeas
  by_cases h1 : (Nat.ble (deg M C x) n && Nat.ble (deg M C x) e) = true
  · simp only [h1, ↓reduceIte] at hpt hfeas
    by_cases h2 : (Nat.ble (getLbFn lbFn (m - 1) n a b) (e - deg M C x) && Nat.ble (e - deg M C x) (getCapFn capFn (m - 1) n)) = true
    · simp only [h2, ↓reduceIte] at hpt hfeas
      by_cases h3 : (Nat.ble (max (deg M C x) (deg M C x * oppMin)) (if Nat.beq (deg M C x) 0 then 0 else min e (deg M C x + m - 1)) &&
                     Nat.ble (max (deg M C x) (deg M C x * oppMin)) e) = true
      · simp only [h3, ↓reduceIte] at hpt hfeas
        simp only [hfeas, ↓reduceIte, decide_eq_true_eq] at hpt
        have hmul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hfacts.2.2.2.1) hA
        exact Int.le_trans hpt hmul
      · simp only [h3] at hfeas; cases hfeas
    · simp only [h2] at hfeas; cases hfeas
  · simp only [h1] at hfeas; cases hfeas

def optForDeg (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (m n a b e oppMin lbRem capRem d : Nat) : Option (Nat × Nat × Nat) :=
  if Nat.ble d n && Nat.ble d e then
    let r := e - d
    if Nat.ble lbRem r && Nat.ble r capRem then
      let xLo := max d (d * oppMin)
      let xHi := if Nat.beq d 0 then 0 else min e (d + m - 1)
      if Nat.ble xLo xHi && Nat.ble xLo e then
        let lbRes := getLbFn lbFn (m - 1) (n - d) (a - 1) b
        let capRes := getCapFn capFn (m - 1) (n - d)
        let loRes := max lbRes (e - xHi)
        let hiRes := min capRes (e - xLo)
        if Nat.ble loRes hiRes then
          let minX := max d (e - hiRes)
          let maxX := min (if Nat.beq d 0 then 0 else d + m - 1) (e - loRes)
          some (d, minX, maxX)
        else none
      else none
    else none
  else none

theorem optForDeg_some {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    {m n a b e oppMin lbRem capRem d : Nat}
    (hf : degFeasibleFast capFn lbFn m n a b e oppMin lbRem capRem d = true) :
    optForDeg capFn lbFn m n a b e oppMin lbRem capRem d =
      some (d, degMinX capFn m n e oppMin d, degMaxX lbFn m n a b e d) := by
  unfold optForDeg
  unfold degFeasibleFast at hf
  dsimp only at hf ⊢
  by_cases h1 : (Nat.ble d n && Nat.ble d e) = true
  · simp only [h1, ↓reduceIte] at hf ⊢
    by_cases h2 : (Nat.ble lbRem (e - d) && Nat.ble (e - d) capRem) = true
    · simp only [h2, ↓reduceIte] at hf ⊢
      by_cases h3 : (Nat.ble (max d (d * oppMin)) (if Nat.beq d 0 then 0 else min e (d + m - 1)) &&
                     Nat.ble (max d (d * oppMin)) e) = true
      · simp only [h3, ↓reduceIte] at hf ⊢
        simp only [hf, ↓reduceIte]
        rfl
      · simp only [h3] at hf; cases hf
    · simp only [h2] at hf; cases hf
  · simp only [h1] at hf; cases hf

theorem optForDeg_fst {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    {m n a b e oppMin lbRem capRem d : Nat}
    {p : Nat × Nat × Nat} (h : optForDeg capFn lbFn m n a b e oppMin lbRem capRem d = some p) :
    p.1 = d := by
  unfold optForDeg at h
  dsimp only at h
  by_cases h1 : (Nat.ble d n && Nat.ble d e) = true
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : (Nat.ble lbRem (e - d) && Nat.ble (e - d) capRem) = true
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : (Nat.ble (max d (d * oppMin)) (if Nat.beq d 0 then 0 else min e (d + m - 1)) &&
                     Nat.ble (max d (d * oppMin)) e) = true
      · simp only [h3, ↓reduceIte] at h
        by_cases h4 : Nat.ble (max (getLbFn lbFn (m - 1) (n - d) (a - 1) b) (e - if Nat.beq d 0 then 0 else min e (d + m - 1)))
                              (min (getCapFn capFn (m - 1) (n - d)) (e - max d (d * oppMin))) = true
        · simp only [h4, ↓reduceIte] at h
          injection h with hp; subst hp; rfl
        · simp only [h4] at h; cases h
      · simp only [h3] at h; cases h
    · simp only [h2] at h; cases h
  · simp only [h1] at h; cases h

def collectOptsAux (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (m n a b e oppMin lbRem capRem : Nat) :
    Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | rem + 1, d =>
    let rest := collectOptsAux capFn lbFn m n a b e oppMin lbRem capRem rem (d + 1)
    match optForDeg capFn lbFn m n a b e oppMin lbRem capRem d with
    | some p => p :: rest
    | none => rest

def collectOpts (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (m n a b e oppMin lbRem capRem : Nat) :
    List (Nat × Nat × Nat) :=
  let dLo := e - capRem
  let dHi := min n (e - lbRem)
  collectOptsAux capFn lbFn m n a b e oppMin lbRem capRem (dHi + 1 - dLo) dLo

theorem collectOptsAux_mem {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    {m n a b e oppMin lbRem capRem rem lo d : Nat}
    (h1 : lo ≤ d) (h2 : d < lo + rem)
    (hf : degFeasibleFast capFn lbFn m n a b e oppMin lbRem capRem d = true) :
    (d, degMinX capFn m n e oppMin d, degMaxX lbFn m n a b e d) ∈
      collectOptsAux capFn lbFn m n a b e oppMin lbRem capRem rem lo := by
  induction rem generalizing lo with
  | zero => omega
  | succ rem ih =>
    unfold collectOptsAux
    by_cases heq : lo = d
    · subst heq
      rw [optForDeg_some hf]
      exact List.mem_cons_self
    · have hrec := ih (lo := lo + 1) (by omega) (by omega)
      cases optForDeg capFn lbFn m n a b e oppMin lbRem capRem lo
      · exact hrec
      · exact List.mem_cons_of_mem _ hrec

/-! ### Discrete DP Checker -/

def optMax : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (max a b)

theorem optMax_ge_left {x y : Option Nat} {u : Nat} (hx : x = some u) :
    ∃ u', optMax x y = some u' ∧ u ≤ u' := by
  subst hx
  cases y with
  | none => exact ⟨u, rfl, Nat.le_refl _⟩
  | some b => exact ⟨max u b, rfl, Nat.le_max_left _ _⟩

theorem optMax_ge_right {x y : Option Nat} {u : Nat} (hy : y = some u) :
    ∃ u', optMax x y = some u' ∧ u ≤ u' := by
  subst hy
  cases x with
  | none => exact ⟨u, rfl, Nat.le_refl _⟩
  | some a => exact ⟨max a u, rfl, Nat.le_max_right _ _⟩

def shiftAddAux (w : Nat) : List (Option Nat) → List (Option Nat) → List (Option Nat)
  | [], _ => []
  | acc, [] => acc
  | a :: acc, p :: ps =>
    let v := match p with | none => none | some x => some (x + w)
    optMax a v :: shiftAddAux w acc ps

def shiftAdd (d w : Nat) (prev acc : List (Option Nat)) : List (Option Nat) :=
  match d, acc with
  | 0, acc => shiftAddAux w acc prev
  | _ + 1, [] => []
  | d + 1, a :: acc => a :: shiftAdd d w prev acc

theorem shiftAddAux_length (w : Nat) (acc prev : List (Option Nat)) :
    (shiftAddAux w acc prev).length = acc.length := by
  induction acc generalizing prev with
  | nil => rfl
  | cons a acc ih =>
    cases prev with
    | nil => rfl
    | cons p ps => simp [shiftAddAux, ih]

theorem shiftAdd_length (d w : Nat) (prev acc : List (Option Nat)) :
    (shiftAdd d w prev acc).length = acc.length := by
  induction d generalizing acc with
  | zero => exact shiftAddAux_length w acc prev
  | succ d ih =>
    cases acc with
    | nil => rfl
    | cons a acc => simp [shiftAdd, ih]

theorem shiftAddAux_ge_acc {w k u : Nat} {acc prev : List (Option Nat)}
    (h : acc[k]? = some (some u)) :
    ∃ u', (shiftAddAux w acc prev)[k]? = some (some u') ∧ u ≤ u' := by
  induction acc generalizing prev k with
  | nil => simp at h
  | cons a acc ih =>
    cases prev with
    | nil => exact ⟨u, h, Nat.le_refl _⟩
    | cons p ps =>
      cases k with
      | zero =>
        simp at h
        subst h
        obtain ⟨u', hu', hle⟩ := optMax_ge_left (x := some u)
          (y := match p with | none => none | some x => some (x + w)) rfl
        exact ⟨u', by simp [shiftAddAux, hu'], hle⟩
      | succ k =>
        simpa [shiftAddAux] using ih (by simpa using h)

theorem shiftAddAux_ge_prev {w k u : Nat} {acc prev : List (Option Nat)}
    (hk : k < acc.length) (h : prev[k]? = some (some u)) :
    ∃ u', (shiftAddAux w acc prev)[k]? = some (some u') ∧ u + w ≤ u' := by
  induction acc generalizing prev k with
  | nil => simp at hk
  | cons a acc ih =>
    cases prev with
    | nil => simp at h
    | cons p ps =>
      cases k with
      | zero =>
        simp at h
        subst h
        obtain ⟨u', hu', hle⟩ := optMax_ge_right (x := a) (y := some (u + w)) rfl
        exact ⟨u', by simp [shiftAddAux, hu'], hle⟩
      | succ k =>
        simp only [List.length_cons] at hk
        simpa [shiftAddAux] using ih (by omega) (by simpa using h)

theorem shiftAdd_ge_acc {d w k u : Nat} {prev acc : List (Option Nat)}
    (h : acc[k]? = some (some u)) :
    ∃ u', (shiftAdd d w prev acc)[k]? = some (some u') ∧ u ≤ u' := by
  induction d generalizing acc k with
  | zero => exact shiftAddAux_ge_acc h
  | succ d ih =>
    cases acc with
    | nil => simp at h
    | cons a acc =>
      cases k with
      | zero => exact ⟨u, by simpa [shiftAdd] using h, Nat.le_refl _⟩
      | succ k => simpa [shiftAdd] using ih (by simpa using h)

theorem shiftAdd_ge_prev {d w k u : Nat} {prev acc : List (Option Nat)}
    (hk : d + k < acc.length) (h : prev[k]? = some (some u)) :
    ∃ u', (shiftAdd d w prev acc)[d + k]? = some (some u') ∧ u + w ≤ u' := by
  induction d generalizing acc with
  | zero =>
    simp only [Nat.zero_add] at hk ⊢
    exact shiftAddAux_ge_prev hk h
  | succ d ih =>
    cases acc with
    | nil => simp at hk
    | cons a acc =>
      simp only [List.length_cons, Nat.succ_add] at hk ⊢
      simpa [shiftAdd] using ih (by omega)

def dpStepOpts (prev : List (Option Nat)) :
    List (Nat × Nat × Nat) → List (Option Nat) → List (Option Nat)
  | [], acc => acc
  | (d, _, maxX) :: rest, acc => dpStepOpts prev rest (shiftAdd d maxX prev acc)

theorem dpStepOpts_ge_acc {prev : List (Option Nat)} {opts : List (Nat × Nat × Nat)}
    {acc : List (Option Nat)} {k u : Nat}
    (h : acc[k]? = some (some u)) :
    ∃ u', (dpStepOpts prev opts acc)[k]? = some (some u') ∧ u ≤ u' := by
  induction opts generalizing acc u with
  | nil => exact ⟨u, h, Nat.le_refl _⟩
  | cons o rest ih =>
    rcases o with ⟨d, _, maxX⟩
    obtain ⟨u1, h1, hle1⟩ := shiftAdd_ge_acc (d := d) (w := maxX) (prev := prev) h
    obtain ⟨u2, h2, hle2⟩ := ih h1
    exact ⟨u2, h2, Nat.le_trans hle1 hle2⟩

theorem dpStepOpts_mem {prev : List (Option Nat)} {opts : List (Nat × Nat × Nat)}
    {acc : List (Option Nat)} {d minX maxX k u : Nat}
    (hmem : (d, minX, maxX) ∈ opts) (hk : d + k < acc.length) (hprev : prev[k]? = some (some u)) :
    ∃ u', (dpStepOpts prev opts acc)[d + k]? = some (some u') ∧ u + maxX ≤ u' := by
  induction opts generalizing acc with
  | nil => cases hmem
  | cons o rest ih =>
    rcases o with ⟨od, omin, omax⟩
    rcases List.mem_cons.mp hmem with hhead | htail
    · injection hhead with h1 hrest
      injection hrest with h2 h3
      subst h1; subst h2; subst h3
      obtain ⟨u1, h1, hle1⟩ := shiftAdd_ge_prev (d := d) (w := maxX) hk hprev
      obtain ⟨u2, h2, hle2⟩ := dpStepOpts_ge_acc (opts := rest) h1
      exact ⟨u2, h2, Nat.le_trans hle1 hle2⟩
    · simp only [dpStepOpts]
      exact ih htail (by rw [shiftAdd_length]; exact hk)

def dpRun (opts : List (Nat × Nat × Nat)) (e : Nat) : Nat → List (Option Nat)
  | 0 => some 0 :: List.replicate e none
  | m + 1 =>
    let prev := dpRun opts e m
    dpStepOpts prev opts (List.replicate (e + 1) none)

theorem dpRun_sound {M : Matrix} {R C : L} {opts : List (Nat × Nat × Nat)} {e : Nat}
    (s : L)
    (hopts : ∀ x ∈ s, ∃ minX maxX, (deg M C x, minX, maxX) ∈ opts ∧ lost M R C x ≤ maxX)
    (hsum : tot s (deg M C) ≤ e) :
    ∃ u, (dpRun opts e s.length)[tot s (deg M C)]? = some (some u) ∧ tot s (lost M R C) ≤ u := by
  induction s with
  | nil =>
    refine ⟨0, ?_, Nat.le_refl _⟩
    simp [dpRun]
  | cons x xs ih =>
    simp only [tot_cons] at hsum ⊢
    obtain ⟨minX, maxX, hmem, hlost⟩ := hopts x List.mem_cons_self
    obtain ⟨u0, hget0, hle0⟩ := ih
      (fun y hy => hopts y (List.mem_cons_of_mem _ hy)) (by omega)
    simp only [List.length_cons, dpRun]
    obtain ⟨u', hget', hle'⟩ := dpStepOpts_mem (acc := List.replicate (e + 1) none)
      (k := tot xs (deg M C)) hmem (by rw [List.length_replicate]; omega) hget0
    exact ⟨u', hget', by omega⟩

def checkDpSide (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (m n a b e oppMin lbRem capRem : Nat) : Bool :=
  let opts := collectOpts capFn lbFn m n a b e oppMin lbRem capRem
  let tbl := dpRun opts e m
  match tbl[e]? with
  | some (some maxLoss) =>
    let q := e / n
    Nat.blt (maxLoss + n * (q * (q + 1))) ((2 * q + 1) * e)
  | _ => true

theorem checkDpSide_sound {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    (hcap : CapsValidFn capFn)
    {M : Matrix} {R C : L} {m n a b e oppMin : Nat}
    (hlb : LbsValidBelow lbFn (m + n))
    (hm : 0 < m) (ha : 0 < a) (u : R.length = m) (v : C.length = n)
    (h : Good M R C a b) (he : E M R C = e)
    (hopp : ∀ y ∈ C, oppMin ≤ deg (tr M) R y)
    (hok : checkDpSide capFn lbFn m n a b e oppMin
      (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n) = true) :
    False := by
  let opts := collectOpts capFn lbFn m n a b e oppMin
    (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n)
  have hopts : ∀ x ∈ R, ∃ minX maxX, (deg M C x, minX, maxX) ∈ opts ∧ lost M R C x ≤ maxX := by
    intro x hx
    have hf := row_deg_facts hcap hlb hm ha u v h he hopp x hx
    refine ⟨degMinX capFn m n e oppMin (deg M C x), degMaxX lbFn m n a b e (deg M C x), ?_, hf.2.2.2.2.2⟩
    exact collectOptsAux_mem hf.1 (by omega) hf.2.2.1
  have hdp := dpRun_sound (M := M) (R := R) (C := C) (opts := opts) (e := e) R hopts
    (by rw [← E, he]; exact Nat.le_refl _)
  rw [u] at hdp
  change ∃ maxLoss, (dpRun opts e m)[E M R C]? = some (some maxLoss) ∧ tot R (lost M R C) ≤ maxLoss at hdp
  rw [he] at hdp
  obtain ⟨maxLoss, hget, hle⟩ := hdp
  unfold checkDpSide at hok
  dsimp only at hok
  change (match (dpRun opts e m)[e]? with
    | some (some maxLoss) =>
      let q := e / n
      Nat.blt (maxLoss + n * (q * (q + 1))) ((2 * q + 1) * e)
    | _ => true) = true at hok
  rw [hget] at hok
  dsimp only at hok
  have hlt : maxLoss + n * ((e / n) * (e / n + 1)) < (2 * (e / n) + 1) * e := Nat.blt_eq.mp hok
  have hmass := massLower M R C (e / n)
  rw [he, v] at hmass
  omega

/-! ### Coupled-Flow Farkas Checker -/

def findOptIdxGo (x : Nat) : List (Nat × Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (d, _, _) :: ys, i => if Nat.beq d x then some i else findOptIdxGo x ys (i + 1)

def findOptIdx (l : List (Nat × Nat × Nat)) (x : Nat) : Option Nat :=
  findOptIdxGo x l 0

theorem findOptIdxGo_mem {l : List (Nat × Nat × Nat)} {d minX maxX idx : Nat}
    (huniq : ∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p = q)
    (hmem : (d, minX, maxX) ∈ l) :
    ∃ i, i < l.length ∧ l[i]? = some (d, minX, maxX) ∧ findOptIdxGo d l idx = some (idx + i) := by
  induction l generalizing idx with
  | nil => cases hmem
  | cons y ys ih =>
    rcases y with ⟨yd, ymin, ymax⟩
    simp only [findOptIdxGo]
    by_cases hxy : yd = d
    · subst hxy
      have heq : (yd, ymin, ymax) = (yd, minX, maxX) :=
        huniq _ List.mem_cons_self _ hmem rfl
      injection heq with _ hrest
      injection hrest with hmin hmax
      subst hmin; subst hmax
      refine ⟨0, by simp, by simp, by simp [Nat.beq_refl]⟩
    · have hbf : Nat.beq yd d = false := nat_beq_false hxy
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hmem' : (d, minX, maxX) ∈ ys := by
        rcases List.mem_cons.mp hmem with h0 | htail
        · injection h0 with hd; exact absurd hd.symm hxy
        · exact htail
      have huniq' : ∀ p ∈ ys, ∀ q ∈ ys, p.1 = q.1 → p = q :=
        fun p hp q hq => huniq p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
      obtain ⟨i, hi, hget, hgo⟩ := ih (idx := idx + 1) huniq' hmem'
      refine ⟨i + 1, by simp; omega, by simpa using hget, ?_⟩
      rw [hgo]; congr 1; omega

theorem collectOptsAux_gt {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    {m n a b e oppMin lbRem capRem rem lo : Nat}
    {p : Nat × Nat × Nat} (hp : p ∈ collectOptsAux capFn lbFn m n a b e oppMin lbRem capRem rem lo) :
    lo ≤ p.1 := by
  induction rem generalizing lo with
  | zero => cases hp
  | succ rem ih =>
    unfold collectOptsAux at hp
    cases hopt : optForDeg capFn lbFn m n a b e oppMin lbRem capRem lo with
    | none =>
      rw [hopt] at hp; have := ih hp; omega
    | some p0 =>
      rw [hopt] at hp
      rcases List.mem_cons.mp hp with rfl | htail
      · rw [optForDeg_fst hopt]; exact Nat.le_refl _
      · have := ih htail; omega

theorem collectOptsAux_uniq {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    {m n a b e oppMin lbRem capRem rem lo : Nat} :
    ∀ p ∈ collectOptsAux capFn lbFn m n a b e oppMin lbRem capRem rem lo,
    ∀ q ∈ collectOptsAux capFn lbFn m n a b e oppMin lbRem capRem rem lo,
    p.1 = q.1 → p = q := by
  induction rem generalizing lo with
  | zero => intro p hp; cases hp
  | succ rem ih =>
    unfold collectOptsAux
    cases hopt : optForDeg capFn lbFn m n a b e oppMin lbRem capRem lo with
    | none => exact ih
    | some p0 =>
      intro p hp q hq heq
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · have h1 := optForDeg_fst hopt; have h2 := collectOptsAux_gt hq'; omega
      · have h1 := optForDeg_fst hopt; have h2 := collectOptsAux_gt hp'; omega
      · exact ih p hp' q hq' heq

def iGet (l : List Int) (i : Nat) : Int := l[i]?.getD 0

def checkFarkasR (yR0 yR1 uRP : Int) (yEq yUb : List Int) : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | i, (r, minX, maxX) :: rest =>
    let yf := iGet yEq (4 + i)
    let uMax := iGet yUb (2 + 2 * i)
    let uMin := iGet yUb (2 + 2 * i + 1)
    decide (0 ≤ yR0 + (r : Int) * yR1 + (choose2 r : Int) * uRP
      - (r : Int) * yf - (maxX : Int) * uMax + (minX : Int) * uMin) &&
    checkFarkasR yR0 yR1 uRP yEq yUb (i + 1) rest

def checkFarkasC (nR : Nat) (yC0 yC1 uCP : Int) (yEq yUb : List Int) : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | j, (c, minX, maxX) :: rest =>
    let yf := iGet yEq (4 + nR + j)
    let uMax := iGet yUb (2 + 2 * nR + 2 * j)
    let uMin := iGet yUb (2 + 2 * nR + 2 * j + 1)
    decide (0 ≤ yC0 + (c : Int) * yC1 + (choose2 c : Int) * uCP
      - (c : Int) * yf - (maxX : Int) * uMax + (minX : Int) * uMin) &&
    checkFarkasC nR yC0 yC1 uCP yEq yUb (j + 1) rest

def checkFarkasERow (nR r : Nat) (yfR uRdiff : Int) (yEq yUb : List Int) : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | j, (c, _, _) :: rest =>
    let yfC := iGet yEq (4 + nR + j)
    let uCdiff := iGet yUb (2 + 2 * nR + 2 * j) - iGet yUb (2 + 2 * nR + 2 * j + 1)
    decide (0 ≤ yfR + yfC + (c : Int) * uRdiff + (r : Int) * uCdiff) &&
    checkFarkasERow nR r yfR uRdiff yEq yUb (j + 1) rest

def checkFarkasE (nR : Nat) (cOpts : List (Nat × Nat × Nat)) (yEq yUb : List Int) : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | i, (r, _, _) :: rest =>
    let yfR := iGet yEq (4 + i)
    let uRdiff := iGet yUb (2 + 2 * i) - iGet yUb (2 + 2 * i + 1)
    checkFarkasERow nR r yfR uRdiff yEq yUb 0 cOpts &&
    checkFarkasE nR cOpts yEq yUb (i + 1) rest

theorem checkFarkasR_get {yR0 yR1 uRP : Int} {yEq yUb : List Int} {opts : List (Nat × Nat × Nat)}
    {base i r minX maxX : Nat}
    (hok : checkFarkasR yR0 yR1 uRP yEq yUb base opts = true)
    (hget : opts[i]? = some (r, minX, maxX)) :
    0 ≤ yR0 + (r : Int) * yR1 + (choose2 r : Int) * uRP
      - (r : Int) * iGet yEq (4 + (base + i))
      - (maxX : Int) * iGet yUb (2 + 2 * (base + i))
      + (minX : Int) * iGet yUb (2 + 2 * (base + i) + 1) := by
  induction opts generalizing base i with
  | nil => simp at hget
  | cons p ps ih =>
    rcases p with ⟨pr, pmin, pmax⟩
    simp only [checkFarkasR, Bool.and_eq_true, decide_eq_true_eq] at hok
    cases i with
    | zero =>
      simp at hget
      obtain ⟨rfl, rfl, rfl⟩ := hget
      simpa using hok.1
    | succ i =>
      have hrec := ih (base := base + 1) (i := i) hok.2 (by simpa using hget)
      have heq : base + 1 + i = base + (i + 1) := by omega
      rw [heq] at hrec
      exact hrec

theorem checkFarkasC_get {nR : Nat} {yC0 yC1 uCP : Int} {yEq yUb : List Int} {opts : List (Nat × Nat × Nat)}
    {base j c minX maxX : Nat}
    (hok : checkFarkasC nR yC0 yC1 uCP yEq yUb base opts = true)
    (hget : opts[j]? = some (c, minX, maxX)) :
    0 ≤ yC0 + (c : Int) * yC1 + (choose2 c : Int) * uCP
      - (c : Int) * iGet yEq (4 + nR + (base + j))
      - (maxX : Int) * iGet yUb (2 + 2 * nR + 2 * (base + j))
      + (minX : Int) * iGet yUb (2 + 2 * nR + 2 * (base + j) + 1) := by
  induction opts generalizing base j with
  | nil => simp at hget
  | cons p ps ih =>
    rcases p with ⟨pc, pmin, pmax⟩
    simp only [checkFarkasC, Bool.and_eq_true, decide_eq_true_eq] at hok
    cases j with
    | zero =>
      simp at hget
      obtain ⟨rfl, rfl, rfl⟩ := hget
      simpa using hok.1
    | succ j =>
      have hrec := ih (base := base + 1) (j := j) hok.2 (by simpa using hget)
      have heq : base + 1 + j = base + (j + 1) := by omega
      rw [heq] at hrec
      exact hrec

theorem checkFarkasERow_get {nR r : Nat} {yfR uRdiff : Int} {yEq yUb : List Int}
    {opts : List (Nat × Nat × Nat)} {base j c minX maxX : Nat}
    (hok : checkFarkasERow nR r yfR uRdiff yEq yUb base opts = true)
    (hget : opts[j]? = some (c, minX, maxX)) :
    0 ≤ yfR + iGet yEq (4 + nR + (base + j))
      + (c : Int) * uRdiff
      + (r : Int) * (iGet yUb (2 + 2 * nR + 2 * (base + j)) - iGet yUb (2 + 2 * nR + 2 * (base + j) + 1)) := by
  induction opts generalizing base j with
  | nil => simp at hget
  | cons p ps ih =>
    rcases p with ⟨pc, pmin, pmax⟩
    simp only [checkFarkasERow, Bool.and_eq_true, decide_eq_true_eq] at hok
    cases j with
    | zero =>
      simp at hget
      obtain ⟨rfl, rfl, rfl⟩ := hget
      simpa using hok.1
    | succ j =>
      have hrec := ih (base := base + 1) (j := j) hok.2 (by simpa using hget)
      have heq : base + 1 + j = base + (j + 1) := by omega
      rw [heq] at hrec
      exact hrec

theorem checkFarkasE_get {nR : Nat} {cOpts rOpts : List (Nat × Nat × Nat)}
    {yEq yUb : List Int} {base i j r rmin rmax c cmin cmax : Nat}
    (hok : checkFarkasE nR cOpts yEq yUb base rOpts = true)
    (hgetR : rOpts[i]? = some (r, rmin, rmax))
    (hgetC : cOpts[j]? = some (c, cmin, cmax)) :
    0 ≤ iGet yEq (4 + (base + i)) + iGet yEq (4 + nR + j)
      + (c : Int) * (iGet yUb (2 + 2 * (base + i)) - iGet yUb (2 + 2 * (base + i) + 1))
      + (r : Int) * (iGet yUb (2 + 2 * nR + 2 * j) - iGet yUb (2 + 2 * nR + 2 * j + 1)) := by
  induction rOpts generalizing base i with
  | nil => simp at hgetR
  | cons p ps ih =>
    rcases p with ⟨pr, pmin, pmax⟩
    simp only [checkFarkasE, Bool.and_eq_true] at hok
    cases i with
    | zero =>
      simp at hgetR
      obtain ⟨rfl, rfl, rfl⟩ := hgetR
      have := checkFarkasERow_get hok.1 hgetC
      simpa using this
    | succ i =>
      have hrec := ih (base := base + 1) (i := i) hok.2 (by simpa using hgetR)
      have heq : base + 1 + i = base + (i + 1) := by omega
      rw [heq] at hrec
      exact hrec

def checkFarkas (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (m n a b e rMin cMin lbRemR capRemR lbRemC capRemC : Nat)
    (yEq yUb : List Int) : Bool :=
  let rOpts := collectOpts capFn lbFn m n a b e cMin lbRemR capRemR
  let cOpts := collectOpts capFn lbFn n m b a e rMin lbRemC capRemC
  let nR := rOpts.length
  let nC := cOpts.length
  Nat.beq yEq.length (4 + nR + nC) &&
  Nat.beq yUb.length (2 + 2 * nR + 2 * nC) &&
  yUb.all (fun v => decide (0 ≤ v)) &&
  let yR0 := iGet yEq 0
  let yR1 := iGet yEq 1
  let yC0 := iGet yEq 2
  let yC1 := iGet yEq 3
  let uRP := iGet yUb 0
  let uCP := iGet yUb 1
  decide ((m : Int) * yR0 + (e : Int) * yR1 + (n : Int) * yC0 + (e : Int) * yC1
    + (choose2 n : Int) * uRP + (choose2 m : Int) * uCP < 0) &&
  checkFarkasR yR0 yR1 uRP yEq yUb 0 rOpts &&
  checkFarkasC nR yC0 yC1 uCP yEq yUb 0 cOpts &&
  checkFarkasE nR cOpts yEq yUb 0 rOpts

theorem iGet_nonneg {l : List Int} (hall : l.all (fun v => decide (0 ≤ v)) = true) (i : Nat) :
    0 ≤ iGet l i := by
  unfold iGet
  cases h : l[i]? with
  | none => exact Int.le_refl 0
  | some v =>
    have hmem : v ∈ l := by
      have hlt : i < l.length := by
        by_cases hc : i < l.length
        · exact hc
        · rw [List.getElem?_eq_none (by omega)] at h; cases h
      rw [List.getElem?_eq_getElem hlt] at h
      injection h with hv
      subst hv
      exact List.getElem_mem hlt
    exact of_decide_eq_true (List.all_eq_true.mp hall v hmem)

theorem checkFarkas_sound {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    (hcap : CapsValidFn capFn)
    {M : Matrix} {R C : L} {m n a b e rMin cMin : Nat} {yEq yUb : List Int}
    (hlb : LbsValidBelow lbFn (m + n))
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (u : R.length = m) (v : C.length = n)
    (h : Good M R C a b) (he : E M R C = e)
    (hr : ∀ x ∈ R, rMin ≤ deg M C x) (hc : ∀ y ∈ C, cMin ≤ deg (tr M) R y)
    (hok : checkFarkas capFn lbFn m n a b e rMin cMin
      (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n)
      (getLbFn lbFn (n - 1) m b a) (getCapFn capFn (n - 1) m) yEq yUb = true) :
    False := by
  have hlb' : LbsValidBelow lbFn (n + m) := by
    intro m' n' a' b' hlt; exact hlb m' n' a' b' (by omega)
  unfold checkFarkas at hok
  dsimp only at hok
  let rOpts := collectOpts capFn lbFn m n a b e cMin
    (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n)
  let cOpts := collectOpts capFn lbFn n m b a e rMin
    (getLbFn lbFn (n - 1) m b a) (getCapFn capFn (n - 1) m)
  let nR := rOpts.length
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨_, _, hyUbPos, hrhs, hRchk, hCchk, hEchk⟩ := hok
  let yfR : Nat → Int := fun d => match findOptIdx rOpts d with | some i => iGet yEq (4 + i) | none => 0
  let uRmax : Nat → Int := fun d => match findOptIdx rOpts d with | some i => iGet yUb (2 + 2 * i) | none => 0
  let uRmin : Nat → Int := fun d => match findOptIdx rOpts d with | some i => iGet yUb (2 + 2 * i + 1) | none => 0
  let yfC : Nat → Int := fun d => match findOptIdx cOpts d with | some j => iGet yEq (4 + nR + j) | none => 0
  let uCmax : Nat → Int := fun d => match findOptIdx cOpts d with | some j => iGet yUb (2 + 2 * nR + 2 * j) | none => 0
  let uCmin : Nat → Int := fun d => match findOptIdx cOpts d with | some j => iGet yUb (2 + 2 * nR + 2 * j + 1) | none => 0
  have hmemR : ∀ x ∈ R, (deg M C x, degMinX capFn m n e cMin (deg M C x), degMaxX lbFn m n a b e (deg M C x)) ∈ rOpts := by
    intro x hx
    have hf := row_deg_facts hcap hlb hm ha u v h he hc x hx
    exact collectOptsAux_mem hf.1 (by omega) hf.2.2.1
  have hmemC : ∀ y ∈ C, (deg (tr M) R y, degMinX capFn n m e rMin (deg (tr M) R y), degMaxX lbFn n m b a e (deg (tr M) R y)) ∈ cOpts := by
    intro y hy
    have hf := row_deg_facts hcap hlb' hn hb v u h.flip (by rw [Etr, he]) hr y hy
    exact collectOptsAux_mem hf.1 (by omega) hf.2.2.1
  apply farkas_core u v h he
    (iGet yEq 0) (iGet yEq 1) (iGet yEq 2) (iGet yEq 3) (iGet yUb 0) (iGet yUb 1)
    (iGet_nonneg hyUbPos 0) (iGet_nonneg hyUbPos 1)
    yfR uRmax uRmin
    (fun d => by dsimp only [uRmax]; cases findOptIdx rOpts d <;> simp [iGet_nonneg hyUbPos])
    (fun d => by dsimp only [uRmin]; cases findOptIdx rOpts d <;> simp [iGet_nonneg hyUbPos])
    yfC uCmax uCmin
    (fun d => by dsimp only [uCmax]; cases findOptIdx cOpts d <;> simp [iGet_nonneg hyUbPos])
    (fun d => by dsimp only [uCmin]; cases findOptIdx cOpts d <;> simp [iGet_nonneg hyUbPos])
    (degMinX capFn m n e cMin) (degMaxX lbFn m n a b e)
    (degMinX capFn n m e rMin) (degMaxX lbFn n m b a e)
    (fun x hx => (row_deg_facts hcap hlb hm ha u v h he hc x hx).2.2.2.2)
    (fun y hy => (row_deg_facts hcap hlb' hn hb v u h.flip (by rw [Etr, he]) hr y hy).2.2.2.2)
    ?_ ?_ ?_ hrhs
  · intro x hx
    obtain ⟨i, _, hget, hidx⟩ := findOptIdxGo_mem (idx := 0) collectOptsAux_uniq (hmemR x hx)
    have hidx' : findOptIdx rOpts (deg M C x) = some i := by
      change findOptIdxGo (deg M C x) (collectOptsAux _ _ _ _ _ _ _ _ _ _ _ _) 0 = some i
      simpa using hidx
    have hchk := checkFarkasR_get hRchk hget
    dsimp only [yfR, uRmax, uRmin]
    rw [hidx']
    simpa using hchk
  · intro y hy
    obtain ⟨j, _, hget, hidx⟩ := findOptIdxGo_mem (idx := 0) collectOptsAux_uniq (hmemC y hy)
    have hidx' : findOptIdx cOpts (deg (tr M) R y) = some j := by
      change findOptIdxGo (deg (tr M) R y) (collectOptsAux _ _ _ _ _ _ _ _ _ _ _ _) 0 = some j
      simpa using hidx
    have hchk := checkFarkasC_get hCchk hget
    dsimp only [yfC, uCmax, uCmin]
    rw [hidx']
    simpa using hchk
  · intro x hx y hy _
    obtain ⟨i, _, hgetR, hidxR⟩ := findOptIdxGo_mem (idx := 0) collectOptsAux_uniq (hmemR x hx)
    obtain ⟨j, _, hgetC, hidxC⟩ := findOptIdxGo_mem (idx := 0) collectOptsAux_uniq (hmemC y hy)
    have hidxR' : findOptIdx rOpts (deg M C x) = some i := by
      change findOptIdxGo (deg M C x) (collectOptsAux _ _ _ _ _ _ _ _ _ _ _ _) 0 = some i
      simpa using hidxR
    have hidxC' : findOptIdx cOpts (deg (tr M) R y) = some j := by
      change findOptIdxGo (deg (tr M) R y) (collectOptsAux _ _ _ _ _ _ _ _ _ _ _ _) 0 = some j
      simpa using hidxC
    have hchk := checkFarkasE_get hEchk hgetR hgetC
    dsimp only [yfR, uRmax, uRmin, yfC, uCmax, uCmin]
    rw [hidxR', hidxC']
    simpa using hchk

def checkEProof (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (m n a b e lbRemR capRemR lbRemC capRemC : Nat) (ep : EProof) : Bool :=
  let rMin0 := e - capRemR
  let cMin0 := e - capRemC
  match ep with
  | .hullRow false A s c => checkHullSide capFn lbFn m n a b e cMin0 lbRemR capRemR A s c
  | .hullCol false A s c => checkHullSide capFn lbFn n m b a e rMin0 lbRemC capRemC A s c
  | .dpRow false => checkDpSide capFn lbFn m n a b e cMin0 lbRemR capRemR
  | .dpCol false => checkDpSide capFn lbFn n m b a e rMin0 lbRemC capRemC
  | _ =>
    match stabilizeLoop capFn lbFn m n a b e lbRemR capRemR lbRemC capRemC (m + n) rMin0 cMin0 with
    | none => true
    | some (rMin, cMin) =>
      match ep with
      | .rangeEmpty => false
      | .hullRow _ A s c => checkHullSide capFn lbFn m n a b e cMin lbRemR capRemR A s c
      | .hullCol _ A s c => checkHullSide capFn lbFn n m b a e rMin lbRemC capRemC A s c
      | .dpRow _ => checkDpSide capFn lbFn m n a b e cMin lbRemR capRemR
      | .dpCol _ => checkDpSide capFn lbFn n m b a e rMin lbRemC capRemC
      | .farkas yEq yUb => checkFarkas capFn lbFn m n a b e rMin cMin lbRemR capRemR lbRemC capRemC yEq yUb

theorem init_rMin {capFn : Nat → Nat → Nat} (hcap : CapsValidFn capFn)
    {M : Matrix} {R C : L} {m n a b e : Nat}
    (u : R.length = m) (v : C.length = n) (h : Good M R C a b) (he : E M R C = e) :
    ∀ x ∈ R, e - getCapFn capFn (m - 1) n ≤ deg M C x := by
  intro x hx
  have hes := edgeSplit (M := M) (C := C) hx
  have hsub := hcap (m - 1) n a b M (R.erase x) C (by rw [List.length_erase_of_mem hx, u]) v
    (h.restrict List.erase_sublist (List.Sublist.refl _))
  omega

theorem checkEProof_sound {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    (hcap : CapsValidFn capFn)
    {M : Matrix} {R C : L} {m n a b e : Nat} {ep : EProof}
    (hlb : LbsValidBelow lbFn (m + n))
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (u : R.length = m) (v : C.length = n) (h : Good M R C a b) (he : E M R C = e)
    (hok : checkEProof capFn lbFn m n a b e
      (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n)
      (getLbFn lbFn (n - 1) m b a) (getCapFn capFn (n - 1) m) ep = true) :
    False := by
  have hlb' : LbsValidBelow lbFn (n + m) := by
    intro m' n' a' b' hlt; exact hlb m' n' a' b' (by omega)
  have hr0 := init_rMin hcap u v h he
  have hc0 := init_rMin hcap v u h.flip (by rw [Etr, he])
  cases ep with
  | hullRow stab A s c =>
    cases stab with
    | false =>
      exact checkHullSide_sound hcap hlb hm ha u v h he hc0 hok
    | true =>
      unfold checkEProof at hok
      dsimp only at hok
      have hst := stabilizeLoop_sound hcap hlb hm hn ha hb u v h he hr0 hc0 (fuel := m + n)
      cases hres : stabilizeLoop capFn lbFn m n a b e
          (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n)
          (getLbFn lbFn (n - 1) m b a) (getCapFn capFn (n - 1) m) (m + n)
          (e - getCapFn capFn (m - 1) n) (e - getCapFn capFn (n - 1) m) with
      | none => rw [hres] at hst; exact hst
      | some p =>
        rcases p with ⟨rMin, cMin⟩
        rw [hres] at hst hok
        exact checkHullSide_sound hcap hlb hm ha u v h he hst.2 hok
  | hullCol stab A s c =>
    cases stab with
    | false =>
      exact checkHullSide_sound hcap hlb' hn hb v u h.flip (by rw [Etr, he]) hr0 hok
    | true =>
      unfold checkEProof at hok
      dsimp only at hok
      have hst := stabilizeLoop_sound hcap hlb hm hn ha hb u v h he hr0 hc0 (fuel := m + n)
      cases hres : stabilizeLoop capFn lbFn m n a b e
          (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n)
          (getLbFn lbFn (n - 1) m b a) (getCapFn capFn (n - 1) m) (m + n)
          (e - getCapFn capFn (m - 1) n) (e - getCapFn capFn (n - 1) m) with
      | none => rw [hres] at hst; exact hst
      | some p =>
        rcases p with ⟨rMin, cMin⟩
        rw [hres] at hst hok
        exact checkHullSide_sound hcap hlb' hn hb v u h.flip (by rw [Etr, he]) hst.1 hok
  | dpRow stab =>
    cases stab with
    | false =>
      exact checkDpSide_sound hcap hlb hm ha u v h he hc0 hok
    | true =>
      unfold checkEProof at hok
      dsimp only at hok
      have hst := stabilizeLoop_sound hcap hlb hm hn ha hb u v h he hr0 hc0 (fuel := m + n)
      cases hres : stabilizeLoop capFn lbFn m n a b e
          (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n)
          (getLbFn lbFn (n - 1) m b a) (getCapFn capFn (n - 1) m) (m + n)
          (e - getCapFn capFn (m - 1) n) (e - getCapFn capFn (n - 1) m) with
      | none => rw [hres] at hst; exact hst
      | some p =>
        rcases p with ⟨rMin, cMin⟩
        rw [hres] at hst hok
        exact checkDpSide_sound hcap hlb hm ha u v h he hst.2 hok
  | dpCol stab =>
    cases stab with
    | false =>
      exact checkDpSide_sound hcap hlb' hn hb v u h.flip (by rw [Etr, he]) hr0 hok
    | true =>
      unfold checkEProof at hok
      dsimp only at hok
      have hst := stabilizeLoop_sound hcap hlb hm hn ha hb u v h he hr0 hc0 (fuel := m + n)
      cases hres : stabilizeLoop capFn lbFn m n a b e
          (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n)
          (getLbFn lbFn (n - 1) m b a) (getCapFn capFn (n - 1) m) (m + n)
          (e - getCapFn capFn (m - 1) n) (e - getCapFn capFn (n - 1) m) with
      | none => rw [hres] at hst; exact hst
      | some p =>
        rcases p with ⟨rMin, cMin⟩
        rw [hres] at hst hok
        exact checkDpSide_sound hcap hlb' hn hb v u h.flip (by rw [Etr, he]) hst.1 hok
  | rangeEmpty =>
    unfold checkEProof at hok
    dsimp only at hok
    have hst := stabilizeLoop_sound hcap hlb hm hn ha hb u v h he hr0 hc0 (fuel := m + n)
    cases hres : stabilizeLoop capFn lbFn m n a b e
        (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n)
        (getLbFn lbFn (n - 1) m b a) (getCapFn capFn (n - 1) m) (m + n)
        (e - getCapFn capFn (m - 1) n) (e - getCapFn capFn (n - 1) m) with
    | none => rw [hres] at hst; exact hst
    | some p =>
      rcases p with ⟨rMin, cMin⟩
      rw [hres] at hok; cases hok
  | farkas yEq yUb =>
    unfold checkEProof at hok
    dsimp only at hok
    have hst := stabilizeLoop_sound hcap hlb hm hn ha hb u v h he hr0 hc0 (fuel := m + n)
    cases hres : stabilizeLoop capFn lbFn m n a b e
        (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n)
        (getLbFn lbFn (n - 1) m b a) (getCapFn capFn (n - 1) m) (m + n)
        (e - getCapFn capFn (m - 1) n) (e - getCapFn capFn (n - 1) m) with
    | none => rw [hres] at hst; exact hst
    | some p =>
      rcases p with ⟨rMin, cMin⟩
      rw [hres] at hst hok
      exact checkFarkas_sound hcap hlb hm hn ha hb u v h he hst.1 hst.2 hok

/-! ## Section 9: Claim Verification and Parallel Bucket Soundness -/

inductive StepProof where
  | avgRow
  | avgCol
  | bySteps (useColFloor : Bool) (floor : Nat) (proofs : List EProof)

structure Claim where
  m : Nat
  n : Nat
  a : Nat
  b : Nat
  w : Nat
  proof : StepProof

def checkFloorRow (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (m n a b w : Nat) : Bool :=
  let u := getLbFn lbFn (m - 1) n a b
  Nat.blt (getCapFn capFn (m - 1) n) u || Nat.beq w 0 || Nat.blt ((m - 1) * (w - 1)) (m * u)

def checkFloorCol (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (m n a b w : Nat) : Bool :=
  checkFloorRow capFn lbFn n m b a w

theorem checkFloorRow_sound {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    (hcap : CapsValidFn capFn)
    {m n a b w : Nat} (hlb : LbsValidBelow lbFn (m + n))
    (hm : 1 < m) (hok : checkFloorRow capFn lbFn m n a b w = true) :
    Bound m n a b w := by
  unfold checkFloorRow at hok
  dsimp only at hok
  simp only [Bool.or_eq_true, Nat.blt_eq] at hok
  rcases hok with (hinf | hw0) | havg
  · intro M R C u v h
    have hne : R ≠ [] := by intro h0; rw [h0] at u; simp at u; omega
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    have hxm : x ∈ R := by simp [hx]
    have hlenR : (R.erase x).length = m - 1 := by rw [List.length_erase_of_mem hxm, u]
    have hsub := h.restrict (List.erase_sublist (a := x)) (List.Sublist.refl _)
    have hlo := hlb (m - 1) n a b (by omega) M (R.erase x) C hlenR v hsub
    have hhi := hcap (m - 1) n a b M (R.erase x) C hlenR v hsub
    omega
  · have : w = 0 := Nat.eq_of_beq_eq_true hw0
    subst this
    exact zeroBound
  · exact Bound.average (hlb (m - 1) n a b (by omega)) hm havg

theorem checkFloorCol_sound {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    (hcap : CapsValidFn capFn)
    {m n a b w : Nat} (hlb : LbsValidBelow lbFn (m + n))
    (hn : 1 < n) (hok : checkFloorCol capFn lbFn m n a b w = true) :
    Bound m n a b w := by
  have hlb' : LbsValidBelow lbFn (n + m) := by
    intro m' n' a' b' hlt; exact hlb m' n' a' b' (by omega)
  exact (checkFloorRow_sound hcap hlb' hn hok).flip

def checkEList (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (m n a b lbRemR capRemR lbRemC capRemC : Nat) : Nat → List EProof → Bool
  | _, [] => true
  | e, ep :: rest =>
    checkEProof capFn lbFn m n a b e lbRemR capRemR lbRemC capRemC ep &&
    checkEList capFn lbFn m n a b lbRemR capRemR lbRemC capRemC (e + 1) rest

theorem checkEList_sound {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    (hcap : CapsValidFn capFn)
    {M : Matrix} {R C : L} {m n a b e0 : Nat} {eps : List EProof}
    (hlb : LbsValidBelow lbFn (m + n))
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (u : R.length = m) (v : C.length = n) (h : Good M R C a b)
    (hok : checkEList capFn lbFn m n a b
      (getLbFn lbFn (m - 1) n a b) (getCapFn capFn (m - 1) n)
      (getLbFn lbFn (n - 1) m b a) (getCapFn capFn (n - 1) m) e0 eps = true)
    (hlo : e0 ≤ E M R C) (hhi : E M R C < e0 + eps.length) :
    False := by
  induction eps generalizing e0 with
  | nil => simp at hhi; omega
  | cons ep rest ih =>
    simp only [checkEList, Bool.and_eq_true] at hok
    by_cases heq : E M R C = e0
    · exact checkEProof_sound hcap hlb hm hn ha hb u v h heq hok.1
    · exact ih hok.2 (by omega) (by simp at hhi; omega)

def checkClaimFn (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat) (c : Claim) : Bool :=
  Nat.blt 1 c.m && Nat.blt 1 c.n && Nat.blt 1 c.a && Nat.blt 1 c.b &&
  Nat.blt c.m 38 && Nat.blt c.n 38 && Nat.blt c.a 10 && Nat.blt c.b 10 &&
  match c.proof with
  | .avgRow => checkFloorRow capFn lbFn c.m c.n c.a c.b c.w
  | .avgCol => checkFloorCol capFn lbFn c.m c.n c.a c.b c.w
  | .bySteps useCol floor eps =>
    (if useCol then checkFloorCol capFn lbFn c.m c.n c.a c.b floor
     else checkFloorRow capFn lbFn c.m c.n c.a c.b floor) &&
    let stop := min c.w (getCapFn capFn c.m c.n + 1)
    Nat.ble stop (floor + eps.length) &&
    let lbRemR := getLbFn lbFn (c.m - 1) c.n c.a c.b
    let capRemR := getCapFn capFn (c.m - 1) c.n
    let lbRemC := getLbFn lbFn (c.n - 1) c.m c.b c.a
    let capRemC := getCapFn capFn (c.n - 1) c.m
    checkEList capFn lbFn c.m c.n c.a c.b lbRemR capRemR lbRemC capRemC floor eps

theorem checkClaimFn_sound {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    (hcap : CapsValidFn capFn)
    {c : Claim} (hlb : LbsValidBelow lbFn (c.m + c.n))
    (hok : checkClaimFn capFn lbFn c = true) :
    Bound c.m c.n c.a c.b c.w := by
  unfold checkClaimFn at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc] at hok
  obtain ⟨hm1, hn1, ha1, hb1, _, _, _, _, hpr⟩ := hok
  cases hp : c.proof with
  | avgRow =>
    rw [hp] at hpr
    exact checkFloorRow_sound hcap hlb hm1 hpr
  | avgCol =>
    rw [hp] at hpr
    exact checkFloorCol_sound hcap hlb hn1 hpr
  | bySteps useCol floor eps =>
    rw [hp] at hpr
    dsimp only at hpr
    simp only [Bool.and_eq_true, Nat.ble_eq] at hpr
    obtain ⟨hfl, hstop, hlist⟩ := hpr
    have hfloor : Bound c.m c.n c.a c.b floor := by
      by_cases huc : useCol = true
      · simp only [huc, ↓reduceIte] at hfl
        exact checkFloorCol_sound hcap hlb hn1 hfl
      · simp only [huc] at hfl
        exact checkFloorRow_sound hcap hlb hm1 hfl
    intro M R C u v h
    have hElo : floor ≤ E M R C := hfloor M R C u v h
    have hEcap : E M R C ≤ getCapFn capFn c.m c.n := hcap c.m c.n c.a c.b M R C u v h
    by_cases hlt : E M R C < c.w
    · exfalso
      have hlt' : E M R C < min c.w (getCapFn capFn c.m c.n + 1) := by omega
      exact checkEList_sound hcap hlb (by omega) (by omega) (by omega) (by omega) u v h hlist hElo
        (Nat.lt_of_lt_of_le hlt' hstop)
    · omega

def checkBucket (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (a b : Nat) (rem : Nat) : List Claim → Bool
  | [] => Nat.beq rem 0
  | c :: rest =>
    Nat.beq c.a a && Nat.beq c.b b &&
    Nat.blt c.m 38 && Nat.blt c.n 38 &&
    let idx := c.m * 38 + c.n
    Nat.beq (slot14 rem idx) c.w &&
    checkClaimFn capFn lbFn c &&
    checkBucket capFn lbFn a b (rem - c.w * 16384 ^ idx) rest

def BucketCovered (capFn : Nat → Nat → Nat) (lbFn : Nat → Nat → Nat → Nat → Nat)
    (a b tbl : Nat) : Prop :=
  ∀ m n, m < 38 → n < 38 → slot14 tbl (m * 38 + n) ≠ 0 →
    ∃ c : Claim, c.m = m ∧ c.n = n ∧ c.a = a ∧ c.b = b ∧
      c.w = slot14 tbl (m * 38 + n) ∧ checkClaimFn capFn lbFn c = true

theorem checkBucket_sound {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    {a b rem : Nat} {claims : List Claim}
    (hok : checkBucket capFn lbFn a b rem claims = true) :
    BucketCovered capFn lbFn a b rem := by
  induction claims generalizing rem with
  | nil =>
    intro m n _ _ hne
    simp only [checkBucket] at hok
    have h0 : rem = 0 := Nat.eq_of_beq_eq_true hok
    subst h0
    rw [slot14_zero] at hne
    exact absurd rfl hne
  | cons c rest ih =>
    intro m n hm hn hne
    simp only [checkBucket, Bool.and_eq_true, and_assoc] at hok
    obtain ⟨ha, hb, hcm, hcn, hw, hclaim, hrest⟩ := hok
    have hca : c.a = a := Nat.eq_of_beq_eq_true ha
    have hcb : c.b = b := Nat.eq_of_beq_eq_true hb
    have hcm' : c.m < 38 := Nat.blt_eq.mp hcm
    have hcn' : c.n < 38 := Nat.blt_eq.mp hcn
    have hcw : slot14 rem (c.m * 38 + c.n) = c.w := Nat.eq_of_beq_eq_true hw
    by_cases hidx : m * 38 + n = c.m * 38 + c.n
    · have hm_eq : c.m = m := by omega
      have hn_eq : c.n = n := by omega
      exact ⟨c, hm_eq, hn_eq, hca, hcb, by rw [← hcw, hidx], hclaim⟩
    · have hsub := slot14_sub_ne (x := rem) (idx := c.m * 38 + c.n) (j := m * 38 + n) (w := c.w)
        hcw.symm hidx
      have hne' : slot14 (rem - c.w * 16384 ^ (c.m * 38 + c.n)) (m * 38 + n) ≠ 0 := by
        rw [hsub]; exact hne
      obtain ⟨c', h1, h2, h3, h4, h5, h6⟩ := ih hrest m n hm hn hne'
      rw [hsub] at h5
      exact ⟨c', h1, h2, h3, h4, h5, h6⟩

theorem lbsValidFn_of_cover {capFn : Nat → Nat → Nat} {lbFn : Nat → Nat → Nat → Nat → Nat}
    (hcap : CapsValidFn capFn)
    (hcover : ∀ m n a b, m < 38 → n < 38 → 2 ≤ a → a < 10 → 2 ≤ b → b < 10 →
      lbFn m n a b ≠ 0 →
      ∃ c : Claim, c.m = m ∧ c.n = n ∧ c.a = a ∧ c.b = b ∧
        c.w = lbFn m n a b ∧ checkClaimFn capFn lbFn c = true) :
    LbsValidFn lbFn := by
  have hstrong : ∀ s m n a b, m + n = s → Bound m n a b (getLbFn lbFn m n a b) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro m n a b hsum
      have hbelow : LbsValidBelow lbFn s := fun m' n' a' b' hlt => ih (m' + n') hlt m' n' a' b' rfl
      unfold getLbFn
      split
      · exact zeroBound
      · rename_i hnotlt
        have hma : a ≤ m := by
          by_cases hc : m < a
          · exfalso; apply hnotlt; simp [Nat.blt_eq, hc]
          · omega
        have hnb : b ≤ n := by
          by_cases hc : n < b
          · exfalso; apply hnotlt; simp [Nat.blt_eq, hc]
          · omega
        split
        · rename_i ha1
          have : a = 1 := Nat.eq_of_beq_eq_true ha1
          subst this; exact baseBound
        · rename_i hna1
          have ha_ne1 : a ≠ 1 := fun h => hna1 (by simp [h])
          split
          · rename_i hb1
            have : b = 1 := Nat.eq_of_beq_eq_true hb1
            subst this; exact baseBound.flip
          · rename_i hnb1
            have hb_ne1 : b ≠ 1 := fun h => hnb1 (by simp [h])
            split
            · rename_i hbounds
              simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc] at hbounds
              obtain ⟨ha1lt, hb1lt, hm38, hn38, ha10, hb10⟩ := hbounds
              have ha2 : 2 ≤ a := by omega
              have hb2 : 2 ≤ b := by omega
              split
              · by_cases hz : lbFn m n a b = 0
                · rw [hz]; exact zeroBound
                · obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ :=
                    hcover m n a b hm38 hn38 ha2 ha10 hb2 hb10 hz
                  rw [← h5, ← h1, ← h2, ← h3, ← h4]
                  exact checkClaimFn_sound hcap (by rw [h1, h2, hsum]; exact hbelow) h6
              · by_cases hz : lbFn n m b a = 0
                · rw [hz]; exact zeroBound
                · obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ :=
                    hcover n m b a hn38 hm38 hb2 hb10 ha2 ha10 hz
                  have hB : Bound n m b a (lbFn n m b a) := by
                    rw [← h5, ← h1, ← h2, ← h3, ← h4]
                    exact checkClaimFn_sound hcap (by rw [h1, h2, Nat.add_comm, hsum]; exact hbelow) h6
                  exact hB.flip
            · exact zeroBound
  intro m n a b
  exact hstrong (m + n) m n a b rfl

/-! ## Section 10: Bridge to Ramsey.lean (IsValidMatrix / BipartiteRamseyLe) -/

theorem good_of_valid {m n a b : Nat} {M : Matrix} (h : IsValidMatrix m n a b M) :
    Good M (List.range m) (List.range n) a b := by
  refine ⟨List.nodup_range, List.nodup_range, ?_, ?_⟩
  · intro i hi k hk hne j hj l hl hij hil hkj hkl
    by_cases hjl : j = l
    · exact hjl
    · exfalso
      apply h.1
      refine ⟨[i, k], [j, l], ?_, ?_, ?_⟩
      · refine ⟨by simp [hne], rfl, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hi
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hk
          · cases hx
      · refine ⟨by simp [hjl], rfl, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hj
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact hl
          · cases hy
      · intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hx
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact hij
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact hil
            · cases hy
        · rcases List.mem_cons.mp hx with rfl | hx
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact hkj
            · rcases List.mem_cons.mp hy with rfl | hy
              · exact hkl
              · cases hy
          · cases hx
  · intro r c nr nc lr lc sr sc hblue
    exact h.2 ⟨r, c, ⟨nr, lr, sr⟩, ⟨nc, lc, sc⟩, hblue⟩

theorem unsat_of_bound {m n a b w : Nat} (hlt : m * n < w) (hB : Bound m n a b w) :
    ∀ M, ¬ IsValidMatrix m n a b M := by
  intro M hvalid
  have hg := good_of_valid hvalid
  have hlo := hB M (List.range m) (List.range n) List.length_range List.length_range hg
  have hhi := E_le_mul M (List.range m) (List.range n)
  rw [List.length_range, List.length_range] at hhi
  omega

end FlowDual
