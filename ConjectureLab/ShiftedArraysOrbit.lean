module

public import ConjectureLab.ShiftedArraysRecurrence
import Mathlib.Tactic.Ring

/-! # Backward steps for the column transfer of A250351

A function on Boolean lists describes a vector at any given width by
restriction to lists of that length. A false bit denotes a filled position.
Keeping the width implicit in this representation lets us insert or remove
pairs of adjacent positions without transports along equalities of lengths.
-/

@[expose] public section
namespace ConjectureLab.ShiftedArraysTable.Orbit
open Finset Matrix Window
open scoped Classical

abbrev V := List Bool → ℤ

def branch {R : Type*} (p : List Bool → R) (b : Bool) : List Bool → R := fun s => p (b :: s)

/-- Fill up to c vacant places after appending one new vacant place. -/
def fill {R : Type*} [AddCommMonoid R] (c : ℕ) (p : List Bool → R) : List Bool → R
  | [] => 0
  | [b] => if b = true ∨ 0 < c then p [] else 0
  | b :: d :: s =>
    fill c (branch p b) (d :: s) +
    if b = false ∧ 0 < c then fill (c-1) (branch p true) (d :: s) else 0

/-- A vacant first position uses up one unit of capacity. -/
def step (p : V) : V := fill 2 (branch p false) + fill 1 (branch p true)

def vec {R : Type*} (k : ℕ) (p : List Bool → R) : State k → R := fun s => p (List.ofFn s)

variable {k : ℕ}

@[simp] theorem list_prepend (b : Bool) (s : State k) :
    List.ofFn (prepend b s) = b :: List.ofFn s := by
  rw [List.ofFn_succ]
  simp [prepend]

theorem vec_surjective {R : Type*} [Zero R] (k : ℕ) : Function.Surjective (vec (R := R) k) := by
  intro v
  have hi : Function.Injective (List.ofFn (α := Bool) (n := k)) := List.ofFn_injective
  exact ⟨Function.extend List.ofFn v (fun _ => 0), funext (fun s => hi.extend_apply _ _ s)⟩

theorem fill_eq {R : Type*} [AddCommMonoid R] (p : List Bool → R) (c : ℕ) (t : State (k+1)) :
    vec (k+1) (fill c p) t = ∑ s : State k, if fits c s t then vec k p s else 0 := by
  induction k generalizing p c with
  | zero =>
    obtain ⟨d, u, rfl⟩ : ∃ d u, t = prepend d u := ⟨_, _, (Fin.cons_self_tail t).symm⟩
    simp [-List.ofFn_succ, vec, fill, fits_zero]
  | succ k ih =>
    obtain ⟨d, u, rfl⟩ : ∃ d u, t = prepend d u := ⟨_, _, (Fin.cons_self_tail t).symm⟩
    obtain ⟨b, s, rfl⟩ : ∃ b s, u = prepend b s := ⟨_, _, (Fin.cons_self_tail u).symm⟩
    rw [sum_states, vec, list_prepend, list_prepend, fill]
    have h (p c) := ih p c (prepend b s)
    simp only [vec, list_prepend] at h
    cases d <;> by_cases hc : 0 < c <;> simp [-List.ofFn_succ, h, hc, fits_cons, vec, branch]

theorem vec_step (p : V) (hk : 0 < k) : vec k (step p) = vec k p ᵥ* transfer k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  funext t
  change vec (k+1) (fill 2 (branch p false)) t + vec (k+1) (fill 1 (branch p true)) t = _
  rw [fill_eq, fill_eq, vecMul, dotProduct, sum_states]
  simp [-List.ofFn_succ, transfer, allowed_iff, vec, branch]

theorem vec_steps (p : V) (hk : 0 < k) (r : ℕ) :
    vec k (step^[r] p) = vec k p ᵥ* (transfer k ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', vec_step _ hk, ih, vecMul_vecMul, pow_succ]

/-! ## A symmetric form for which the transfer is self-adjoint -/

def mirror (s : State k) : State k := fun i => !(s i.rev)

@[simp] theorem mirror_mirror (s : State k) : mirror (mirror s) = s := by
  funext i
  simp [mirror]

def reflect (s : List Bool) : List Bool := s.reverse.map (!·)

theorem mirror_list (s : State k) : List.ofFn (mirror s) = reflect (List.ofFn s) := by
  apply List.ext_getElem
  · simp [reflect]
  · intro i hi hj
    simp [reflect, List.getElem_reverse, mirror, Fin.rev]
    congr 2
    omega

private theorem offer_dual (s : State k) {i : ℕ} (hi : i ≤ k) :
    offered (mirror s) i ↔ ¬ (k-i ≠ 0 ∧ pending s (k-i-1)) := by
  by_cases he : i = k
  · simp [he, offered]
  have h : i < k := by omega
  have hl : k-i-1 < k := by omega
  have e : (⟨i,h⟩ : Fin k).rev = ⟨k-i-1, hl⟩ := Fin.ext (by simp [Fin.rev]; omega)
  simp [offered, pending, h, he, hl, mirror, e, show k-i ≠ 0 by omega]

private theorem serve_dual (s t : State k) {i : ℕ} (hi : i ≤ k) :
    served (mirror t) (mirror s) i ↔ served s t (k-i) := by
  have e := offer_dual (mirror s) (show k-i ≤ k by omega)
  rw [mirror_mirror, Nat.sub_sub_self hi] at e
  rw [served, served, offer_dual t hi, ← e, and_comm]

private theorem reverse_allowed {s t : State k} (h : allowed s t) :
    allowed (mirror t) (mirror s) := by
  constructor
  · intro j hj
    have hjk : j < k := by obtain ⟨_, _⟩ := hj; assumption
    apply (offer_dual _ hjk).mpr
    rintro ⟨hn, ht⟩
    have hu := h.1 _ ht
    rw [Nat.sub_add_cancel (by omega)] at hu
    have he := (offer_dual (mirror s) (show k-(j+1) ≤ k by omega))
    rw [mirror_mirror, Nat.sub_sub_self hjk] at he
    exact he.mp hu ⟨by omega, hj⟩
  · intro i j l hij hjl hi hj hl
    have hlk : l ≤ k := by rcases hl.1 with ⟨_, _⟩ | _ <;> omega
    exact h.2 _ _ _ (show k-l < k-j by omega) (show k-j < k-i by omega)
      ((serve_dual s t hlk).mp hl) ((serve_dual s t (by omega)).mp hj)
      ((serve_dual s t (by omega)).mp hi)

theorem transfer_mirror (s t : State k) :
    transfer k (mirror t) (mirror s) = transfer k s t := by
  have e : allowed (mirror t) (mirror s) ↔ allowed s t :=
    ⟨fun h => by simpa using reverse_allowed h, reverse_allowed⟩
  simp [transfer, e]

def dual (k : ℕ) : Equiv.Perm (State k) :=
  ⟨mirror, mirror, mirror_mirror, mirror_mirror⟩

noncomputable def bracket (k : ℕ) (p q : V) : ℤ :=
  ∑ s : State k, vec k p s * vec k q (mirror s)

theorem symmetric (p q : V) : bracket k p q = bracket k q p := by
  rw [bracket, bracket, ← Equiv.sum_comp (dual k)]
  simp only [dual, Equiv.coe_fn_mk, mirror_mirror, mul_comm]

theorem adjoint (p q : V) (hk : 0 < k) :
    bracket k (step p) q = bracket k p (step q) := by
  rw [bracket, bracket, vec_step _ hk, vec_step _ hk]
  simp only [vecMul, dotProduct, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← Equiv.sum_comp (dual k) (fun t => vec k p s * (vec k q t * transfer k t (mirror s)))]
  simp only [dual, Equiv.coe_fn_mk, transfer_mirror, mul_assoc, mul_comm, mul_left_comm]

theorem adjoint_pow (p q : V) (hk : 0 < k) (r : ℕ) :
    bracket k (step^[r] p) q = bracket k p (step^[r] q) := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, adjoint _ _ hk, Function.iterate_succ_apply']

/-! ## Variable factors -/

def empty : V
  | [] => 1
  | _ :: _ => 0

/-- The factors x, x−1 and 1+x on a new first slot. -/
def full (p : V) : V
  | false :: s => p s
  | _ => 0

def left (p : V) : V
  | false :: s => p s
  | true :: s => -p s
  | [] => 0

def right (p : V) : V
  | _ :: s => p s
  | [] => 0

/-- b − a + ab on the first two slots. -/
def pair (p : V) : V
  | true :: false :: s => p s
  | false :: true :: s => -p s
  | false :: false :: s => p s
  | _ => 0

def insertPair : ℕ → V → V
  | 0, p => pair p
  | i+1, p => fun
    | [] => 0
    | b :: s => insertPair i (branch p b) s

@[simp] theorem branch_insert (p : V) (b : Bool) (i : ℕ) :
    branch (insertPair (i+1) p) b = insertPair i (branch p b) := rfl

@[simp] theorem fill_nil {R : Type*} [AddCommMonoid R] (p : List Bool → R) (c : ℕ) : fill c p [] = 0 := rfl

theorem fill_cons {R : Type*} [AddCommMonoid R] (p : List Bool → R) (c : ℕ) (b : Bool)
    (s : List Bool) (hs : s ≠ []) :
    fill c p (b :: s) = fill c (branch p b) s +
      if b = false ∧ 0 < c then fill (c-1) (branch p true) s else 0 := by
  cases s with
  | nil => contradiction
  | cons d s => rfl

@[simp] theorem fill_zero {R : Type*} [AddCommMonoid R] (c : ℕ) :
    fill c (0 : List Bool → R) = 0 := by
  funext s
  induction s generalizing c with
  | nil => rfl
  | cons b s ih =>
    have h (d : Bool) : branch (0 : List Bool → R) d = 0 := rfl
    by_cases hs : s = []
    · simp [hs, fill]
    · simp [fill_cons _ _ _ _ hs, h, ih]

@[simp] theorem fill_neg (p : V) (c : ℕ) : fill c (-p) = -fill c p := by
  funext s
  induction s generalizing c p with
  | nil => simp
  | cons b s ih =>
    have h (d : Bool) : branch (-p) d = -branch p d := rfl
    by_cases hs : s = []
    · simp [hs, fill]; split <;> omega
    · simp only [Pi.neg_apply, fill_cons _ _ _ _ hs, h, ih]
      split <;> omega

@[simp] theorem fill_full (p : V) (c : ℕ) : fill c (full p) = full (fill c p) := by
  funext s
  have h₀ : branch (full p) false = p := rfl
  have h₁ : branch (full p) true = 0 := rfl
  cases s with
  | nil => rfl
  | cons b s =>
    by_cases hs : s = []
    · cases b <;> simp [hs, fill, full]
    · cases b <;> rw [fill_cons _ _ _ _ hs, h₁] <;> simp [h₀, full]

theorem branch_pair_false (p : V) : branch (pair p) false = left p := by
  funext s
  match s with
  | [] | false :: _ | true :: _ => rfl

theorem branch_pair_true (p : V) : branch (pair p) true = full p := by
  funext s
  match s with
  | [] | false :: _ | true :: _ => rfl

@[simp] theorem fill_pair (p : V) (c : ℕ) : fill c (pair p) = pair (fill c p) := by
  funext s
  have h₀ : branch (full p) false = p := rfl
  have h₁ : branch (full p) true = 0 := rfl
  have h₂ : branch (left p) false = p := rfl
  have h₃ : branch (left p) true = -p := rfl
  match s with
  | [] => rfl
  | [b] => simp [fill, pair]
  | b :: d :: s =>
    rw [fill, branch_pair_true, fill_full]
    cases b <;> cases d <;> by_cases hs : s = [] <;>
      simp [branch_pair_false, branch_pair_true, h₀, h₁, h₂, h₃, hs, fill, full, left, pair, fill_cons]
    split_ifs <;> omega

def weight (a b : Bool) : ℤ :=
  if b then (if a then 0 else -1) else 1

theorem insert_eval (xs ys : List Bool) (a b : Bool) (p : V) :
    insertPair xs.length p (xs ++ a :: b :: ys) =
      weight a b * p (xs ++ ys) := by
  induction xs generalizing p with
  | nil => cases a <;> cases b <;> simp [insertPair, pair, weight]
  | cons d xs ih => exact ih (branch p d)

theorem fill_insert (xs ys : List Bool) (a b : Bool) (p : V) (c : ℕ) (hy : ys ≠ []) :
    fill c (insertPair xs.length p) (xs ++ a :: b :: ys) =
      weight a b * fill c p (xs ++ ys) := by
  induction xs generalizing c p with
  | nil =>
    simp only [List.length_nil, List.nil_append, insertPair, fill_pair]
    cases a <;> cases b <;> simp [pair, weight]
  | cons d xs ih =>
    rw [List.length_cons, List.cons_append, List.cons_append, fill_cons _ _ _ _ (by simp),
      fill_cons p _ _ _ (by simp [hy]), branch_insert, branch_insert, ih, ih, mul_add]
    split <;> simp

theorem step_insert (xs ys : List Bool) (a b : Bool) (p : V) (hy : ys ≠ []) :
    step (insertPair (xs.length+1) p) (xs ++ a :: b :: ys) =
      weight a b * step p (xs ++ ys) := by
  simp only [step, Pi.add_apply, branch_insert, fill_insert _ _ _ _ _ _ hy, mul_add]

theorem vec_congr {R : Type*} (p q : List Bool → R) : vec k p = vec k q ↔ ∀ s, s.length = k → p s = q s := by
  constructor
  · intro h s hs
    subst k
    simpa [vec] using congrFun h s.get
  · exact fun h => funext (fun t => h _ (List.length_ofFn (f := t)))

theorem split_pair (i : ℕ) (s : List Bool) (hs : i+2 ≤ s.length) :
    ∃ xs a b ys, xs.length = i ∧ s = xs ++ a :: b :: ys := by
  induction i generalizing s with
  | zero =>
    match s with
    | [] | [_] => simp at hs
    | a :: b :: s => exact ⟨[], a, b, s, rfl, rfl⟩
  | succ i ih =>
    match s with
    | [] => simp at hs
    | d :: s =>
      obtain ⟨xs, a, b, ys, e, rfl⟩ := ih s (by simp at hs; omega)
      exact ⟨d :: xs, a, b, ys, by simp [e], rfl⟩

theorem vec_insert (p q : V) (h : vec k p = vec k q) {i : ℕ} (hi : i ≤ k) :
    vec (k+2) (insertPair i p) = vec (k+2) (insertPair i q) := by
  apply (vec_congr _ _).mpr
  intro s hs
  obtain ⟨xs, a, b, ys, rfl, rfl⟩ := split_pair i s (by omega)
  simp at hs
  rw [insert_eval, insert_eval, (vec_congr _ _).mp h _ (by simp; omega)]

theorem steps_insert (k i r : ℕ) (p : V) (hr : i+r ≤ k) :
    vec (k+2) (step^[r] (insertPair (i+r) p)) =
      vec (k+2) (insertPair i (step^[r] p)) := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply _ _ p]
    refine Eq.trans ?_ (ih (step p) (by omega))
    rw [vec_steps _ (by omega), vec_steps _ (by omega)]
    congr 1
    apply (vec_congr _ _).mpr
    intro s hs
    obtain ⟨xs, a, b, ys, e, rfl⟩ := split_pair (i+r) s (by omega)
    simp at hs
    have hy : ys ≠ [] := by intro h; simp [h] at hs; omega
    rw [← Nat.add_assoc, ← e, step_insert _ _ _ _ _ hy, insert_eval]

/-! ## The first k−1 preimages -/

def even (j l : ℕ) := pair^[j] (full^[l] empty)
def odd (j l : ℕ) := left (pair^[j] (full^[l] (right empty)))

def back (k i : ℕ) : V :=
  if i%2 = 0 then even (i/2) (k-i) else odd (i/2) (k-i-1)

theorem step_pair (p : V) : step (pair p) = left (fill 2 p) := by
  rw [step, branch_pair_false, branch_pair_true, fill_full]
  funext s
  have h₀ : branch (left p) false = p := rfl
  have h₁ : branch (left p) true = -p := rfl
  match s with
  | [] => simp [full, left]
  | [d] => cases d <;> simp [fill, full, left]
  | d :: b :: s =>
    cases d <;> simp [fill, h₀, h₁, full, left]

@[simp] theorem fill_pairs (j : ℕ) (p : V) (c : ℕ) :
    fill c (pair^[j] p) = pair^[j] (fill c p) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', fill_pair, ih, Function.iterate_succ_apply']

@[simp] theorem fill_singles (l : ℕ) (p : V) (c : ℕ) :
    fill c (full^[l] p) = full^[l] (fill c p) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', fill_full, ih, Function.iterate_succ_apply']

theorem fill_empty : fill 2 empty = right empty := by
  funext s
  have h (b : Bool) : branch empty b = 0 := rfl
  match s with
  | [] => rfl
  | [b] => simp [fill, right]
  | b :: d :: s => simp [fill, right, h, empty]

theorem step_even (j l : ℕ) : step (even (j+1) l) = odd j l := by
  rw [even, Function.iterate_succ_apply', step_pair, fill_pairs, fill_singles, fill_empty, odd]

theorem full_sub (p q : V) : full p - full q = full (p - q) := by
  funext s
  match s with
  | [] | false :: _ | true :: _ => simp [full]

theorem pair_sub (p q : V) : pair p - pair q = pair (p - q) := by
  funext s
  match s with
  | [] | [_] => simp [pair]
  | b :: d :: s => cases b <;> cases d <;> simp [pair, sub_eq_add_neg, add_comm]

theorem sub_iter {f : V → V} (h : ∀ p q, f p - f q = f (p-q)) (j : ℕ) (p q : V) :
    f^[j] p - f^[j] q = f^[j] (p-q) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', h, ih]

theorem fill_right :
    fill 2 (right empty) - fill 1 (right empty) = full (full empty) := by
  funext s
  have h (b : Bool) : branch (right empty) b = empty := rfl
  have g (b : Bool) : branch empty b = 0 := rfl
  match s with
  | [] => simp [full]
  | [d] => cases d <;> simp [fill, full, right]
  | [a,b] => cases a <;> cases b <;> simp [fill, full, h, empty]
  | a :: b :: d :: s => cases a <;> cases b <;> simp [fill, full, h, empty, g]

theorem step_odd (j l : ℕ) : step (odd j l) = even j (l+2) := by
  have h (p : V) : step (left p) = fill 2 p - fill 1 p := by
    change fill 2 p + fill 1 (-p) = _
    rw [fill_neg, sub_eq_add_neg]
  rw [odd, h, fill_pairs, fill_pairs, fill_singles, fill_singles, sub_iter pair_sub,
    sub_iter full_sub, fill_right, even, Function.iterate_add_apply]
  rfl

theorem step_back {i : ℕ} (hi : i+1 < k) : step (back k (i+1)) = back k i := by
  by_cases h : i%2 = 0
  · rw [back, back, ite_eq_left h, ite_eq_right (show (i+1)%2 ≠ 0 by omega), step_odd,
      show (i+1)/2 = i/2 by omega, show k-(i+1)-1+2 = k-i by omega]
  · rw [back, back, ite_eq_right h, ite_eq_left (show (i+1)%2 = 0 by omega),
      show (i+1)/2 = i/2+1 by omega, step_even, show k-(i+1) = k-i-1 by omega]

theorem steps_back {i : ℕ} (hi : i < k) {r : ℕ} (hr : r ≤ i) :
    step^[r] (back k i) = back k (i-r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (by omega),
      show i-r = i-(r+1)+1 by omega, step_back (by omega)]

/-! ## Preimages as far back as the stabilization index -/

/-- Stable images stabilize over the integers as well, since the
constant coefficient of the reduced characteristic polynomial is a unit. -/
private theorem stable_factor (hk : 2 ≤ k) {r : ℕ} (hr : k/2 ≤ r) :
    ∃ B : Matrix (State k) (State k) ℤ, transfer k ^ r = B * transfer k ^ (r+1) := by
  let d := 3 * 2^(k-2)
  let D := ∑ i ∈ range d, recurrenceCoeff k (i+1) • transfer k ^ i
  have h : D * transfer k ^ (r+1) + recurrenceCoeff k 0 • transfer k ^ r = 0 := by
    have he := stable_matrix hk hr
    rw [sum_range_succ', zero_add] at he
    unfold D
    rw [Finset.sum_mul]
    simpa only [d, smul_mul_assoc, ← pow_add, add_assoc, add_comm 1 r] using he
  rcases recurrenceCoeff_unit hk with h₀ | h₀
  · rw [h₀, one_smul] at h
    exact ⟨-D, by rw [neg_mul]; exact (eq_neg_of_add_eq_zero_right h)⟩
  · rw [h₀, neg_smul, one_smul, ← sub_eq_add_neg] at h
    exact ⟨D, (sub_eq_zero.mp h).symm⟩

private theorem one_more (hk : 2 ≤ k) (p : V) :
    ∃ q : V, vec k (step^[k/2] p) = vec k (step^[k/2+1] q) := by
  obtain ⟨B, he⟩ := stable_factor hk le_rfl
  obtain ⟨q, hq⟩ := vec_surjective k (vec k p ᵥ* B)
  refine ⟨q, ?_⟩
  rw [vec_steps _ (by omega), vec_steps _ (by omega), hq, vecMul_vecMul, he]

theorem insert_left (p : V) : insertPair 1 (left p) = left (pair p) := by
  have hn : pair (-p) = -pair p := by
    funext s
    match s with
    | [] | [_] => simp [pair]
    | b :: d :: s => cases b <;> cases d <;> simp [pair]
  funext s
  match s with
  | [] | false :: _ => rfl
  | true :: s =>
    change pair (-p) s = -pair p s
    rw [hn]
    rfl

theorem back_insert (hk : 2 ≤ k) :
    back (k+2) k = insertPair (k%2) (back k (k-2)) := by
  have h : (k-2)%2 = k%2 := by omega
  have e : k/2 = (k-2)/2+1 := by omega
  rw [back, back, h, show k+2-k = 2 by omega, Nat.sub_sub_self hk, e]
  by_cases he : k%2 = 0
  · rw [ite_eq_left he, ite_eq_left he, even, Function.iterate_succ_apply', he]
    rfl
  · rw [ite_eq_right he, ite_eq_right he, odd, Function.iterate_succ_apply',
      show k%2 = 1 by omega, odd, insert_left]

theorem stable_back (hk : 2 ≤ k) :
    ∃ q : V, vec k (back k (k-2)) = vec k (step^[k/2] q) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k < 4
    · refine ⟨back k (k-1), ?_⟩
      rw [steps_back (by omega) (by omega), show k-1-k/2 = k-2 by omega]
    obtain ⟨k, rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
    have hk' : 2 ≤ k := by omega
    obtain ⟨u, hu⟩ := ih k (by omega) hk'
    obtain ⟨p, hp⟩ := one_more hk' u
    refine ⟨insertPair (k%2+(k+2)/2) p, ?_⟩
    rw [Nat.add_sub_cancel, back_insert hk', steps_insert _ _ _ _ (by omega),
      show (k+2)/2 = k/2+1 by omega]
    exact vec_insert _ _ (hu.trans hp) (by omega)

end ConjectureLab.ShiftedArraysTable.Orbit
