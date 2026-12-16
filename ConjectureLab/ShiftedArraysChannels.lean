module

public import ConjectureLab.ShiftedArraysBinary
import Mathlib.Tactic.Ring

/-! # Local coefficient updates for the subset transfer of A250351

At a fixed mask the j-th channel reads the coefficient of eⱼ p.
The update uses only the two masks differing in the outgoing bit.
In characteristic two the first four channels are closed. Reflection
then gives two successive counts from a single forward orbit vector.
At odd widths a witness on the positive even lengths suffices.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable.Channels
open Finset Matrix Window Orbit
open scoped Classical

abbrev Seq := ℕ → ℤ

/-- Multiplication by the series variable. -/
def X (a : Seq) : Seq
  | 0 => 0
  | j+1 => a j

@[simp] theorem X_add (a b : Seq) : X (a+b) = X a + X b := by
  funext j
  cases j <;> simp [X]

@[simp] theorem X_zero : X 0 = 0 := by funext j; cases j <;> rfl

/-- At a filled bit the channel can use that bit as a new factor. -/
def profile (p : V) : List Bool → Seq
  | [] => fun j => if j = 0 then p [] else 0
  | true :: s => profile (branch p true) s
  | false :: s => profile (branch p false) s + X (profile (branch p true) s)

@[simp] theorem channel_zero (p : V) (s : List Bool) : profile p s 0 = p s := by
  induction s generalizing p with
  | nil => simp [profile]
  | cons b s ih => cases b <;> simp [profile, X, ih, branch]

private theorem profile_add (p q : V) (s : List Bool) :
    profile (p+q) s = profile p s + profile q s := by
  induction s generalizing p q with
  | nil => funext j; by_cases h : j = 0 <;> simp [profile, h]
  | cons b s ih =>
    have he (b : Bool) : branch (p+q) b = branch p b + branch q b := rfl
    cases b <;> simp only [profile, he, ih, X_add]; abel

def one (a : Seq) : Seq := fun j => a j + (j+1 : ℕ) * a (j+1)
def two (a : Seq) : Seq := fun j => one a j + ((j+2).choose 2 : ℤ) * a (j+2)

@[simp] theorem one_add (a b : Seq) : one (a+b) = one a + one b := by
  funext j; simp [one]; ring

@[simp] theorem two_add (a b : Seq) : two (a+b) = two a + two b := by
  funext j; simp [two]; ring

theorem one_X (a : Seq) : one (X a) = X (one a) + a := by
  funext j
  cases j <;> simp [one, X]; ring

theorem two_X (a : Seq) : two (X a) = X (two a) + one a := by
  funext j
  cases j with
  | zero => simp [two, one, X]
  | succ j =>
    rw [two, one_X]
    simp only [Pi.add_apply, X, two, one]
    rw [show (j+1+2).choose 2 = (j+2).choose 1 + (j+2).choose 2 from
      Nat.choose_succ_succ (j+2) 1, Nat.choose_one_right]
    push_cast
    ring

def lastBit (p : V) (b : Bool) : V := fun s => p (s ++ [b])

private theorem profile_last (p : V) (s : List Bool) :
    profile p (s ++ [true]) = profile (lastBit p true) s ∧
    profile p (s ++ [false]) = profile (lastBit p false) s + X (profile (lastBit p true) s) := by
  induction s generalizing p with
  | nil => simp [profile, branch, lastBit]
  | cons b s ih =>
    have he (a c : Bool) : branch (lastBit p a) c = lastBit (branch p c) a := rfl
    cases b <;> simp only [List.cons_append, profile, he, (ih _).1, (ih _).2, X_add,
      true_and, and_self]; abel

def fillLast (c : ℕ) (p : V) : V := lastBit (fill c p) true

private theorem fill_zero_last (p : V) : fillLast 0 p = p := by
  funext s
  induction s generalizing p with
  | nil => simp [fillLast, lastBit, fill]
  | cons b s ih =>
    change fill 0 p (b :: (s ++ [true])) = _
    rw [fill_cons _ _ _ _ (by simp), ite_eq_right (by simp), add_zero]
    exact ih (branch p b)

private theorem fill_vacant (p : V) (s : List Bool) : fill 0 p (s ++ [false]) = 0 := by
  induction s generalizing p with
  | nil => simp [fill]
  | cons b s ih =>
    rw [List.cons_append, fill_cons _ _ _ _ (by simp), ite_eq_right (by simp), add_zero, ih]

private theorem fill_last (p : V) (c : ℕ) :
    lastBit (fill (c+1) p) false = fillLast c p := by
  funext s
  induction s generalizing p c with
  | nil => simp [lastBit, fill, fillLast]
  | cons b s ih =>
    simp only [lastBit, fillLast, List.cons_append, fill_cons _ _ _ _ (by simp :
      s ++ [false] ≠ []), fill_cons _ _ _ _ (by simp : s ++ [true] ≠ [])]
    have h (p c) := ih p c
    simp only [lastBit, fillLast] at h
    rw [h]
    cases c with
    | zero => simp [fill_vacant]
    | succ c => simp [h]

private theorem fill_branch (p : V) (b : Bool) (c : ℕ) :
    branch (fillLast (c+1) p) b = fillLast (c+1) (branch p b) +
      if b = false then fillLast c (branch p true) else 0 := by
  funext s
  cases b <;> simp [branch, fillLast, lastBit, fill_cons _ _ _ _ (by simp : s ++ [true] ≠ [])]

private theorem update (p : V) (s : List Bool) :
    profile (fillLast 1 p) s = one (profile p s) ∧
    profile (fillLast 2 p) s = two (profile p s) := by
  induction s generalizing p with
  | nil =>
    constructor <;> funext j <;> cases j <;>
      simp [profile, one, two, fillLast, lastBit, fill]
  | cons b s ih =>
    cases b <;> simp [profile, fill_branch, fill_zero_last, profile_add,
      (ih _).1, (ih _).2, one_X, two_X, add_comm, add_left_comm]

/-- Local rule with channels in increasing order. True denotes a vacant slot. -/
def low (a b : Seq) := two b - X (two a)

def high (a b : Seq) := one b - X (one a) + X (low a b)

/-- A single pair of input profiles determines both output profiles.
This identity is integral, so it works after reduction modulo any integer. -/
theorem transition (p : V) (s : List Bool) :
    profile (step p) (s ++ [true]) = low (profile p (true :: s)) (profile p (false :: s)) ∧
    profile (step p) (s ++ [false]) = high (profile p (true :: s)) (profile p (false :: s)) := by
  have ht : lastBit (step p) true =
      fillLast 2 (branch p false) + fillLast 1 (branch p true) := rfl
  have hf : lastBit (step p) false = fillLast 1 (branch p false) + branch p true := by
    change lastBit (fill (1+1) (branch p false)) false +
      lastBit (fill (0+1) (branch p true)) false = _
    rw [fill_last, fill_last, fill_zero_last]
  have h : profile (lastBit (step p) true) s =
      low (profile p (true :: s)) (profile p (false :: s)) := by
    rw [ht, profile_add, (update _ s).2, (update _ s).1, low, profile, profile,
      two_add, two_X]
    abel
  rw [(profile_last _ _).1, (profile_last _ _).2, h, hf, profile_add, (update _ s).1,
    high, profile, profile, one_add, one_X]
  constructor
  · rfl
  · abel

/-! ## Truncation modulo an integer -/

/-- Agreement on the retained coefficients modulo m. -/
def Agree (m l : ℕ) (a b : Seq) :=
  ∀ i < l, (a i : ZMod m) = (b i : ZMod m)

namespace Agree
variable {m l : ℕ} {a b c d : Seq}

theorem add (ab : Agree m l a b) (cd : Agree m l c d) : Agree m l (a+c) (b+d) := by
  intro i hi
  simp [ab i hi, cd i hi]

theorem sub (ab : Agree m l a b) (cd : Agree m l c d) : Agree m l (a-c) (b-d) := by
  intro i hi
  simp [ab i hi, cd i hi]

theorem shift (ab : Agree m l a b) : Agree m l (X a) (X b) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact ab i (by omega)

theorem first (ab : Agree m l a b) (hl : (l : ZMod m) = 0) :
    Agree m l (one a) (one b) := by
  intro i hi
  by_cases h : i+1 = l
  · simp only [one, Int.cast_add, Int.cast_mul, Int.cast_natCast, h, hl, zero_mul, add_zero,
      ab i hi]
  · simp [one, ab i hi, ab (i+1) (by omega)]

theorem second (ab : Agree m l a b) (hl : (l : ZMod m) = 0)
    (hc : (l.choose 2 : ZMod m) = 0) : Agree m l (two a) (two b) := by
  intro i hi
  simp only [two, Int.cast_add, Int.cast_mul, Int.cast_natCast, ab.first hl i hi]
  by_cases h : i+2 < l
  · rw [ab _ h]
  have hz : ((i+2).choose 2 : ZMod m) = 0 := by
    rcases (show i+2 = l ∨ i+2 = l+1 by omega) with he | he
    · rw [he, hc]
    · rw [he, Nat.choose_succ_succ l 1, Nat.choose_one_right, Nat.cast_add, hl, hc, zero_add]
  rw [hz, zero_mul, zero_mul]

end Agree

/-- Retaining l channels is exact if both l and (l choose 2) vanish modulo m. -/
theorem truncation {m l : ℕ} (hl : (l : ZMod m) = 0) (hc : (l.choose 2 : ZMod m) = 0)
    {a b c d : Seq} (ac : Agree m l a c) (bd : Agree m l b d) :
    Agree m l (low a b) (low c d) ∧ Agree m l (high a b) (high c d) := by
  have h := (bd.second hl hc).sub (ac.second hl hc).shift
  exact ⟨h, ((bd.first hl).sub (ac.first hl).shift).add h.shift⟩

/-! ## Four binary channels -/

abbrev Bit := ZMod 2
abbrev Row := Bit × Bit × Bit × Bit

def firstFour (v : Seq) : Row := (v 0, v 1, v 2, v 3)

def gate (x y : Row) : Row × Row :=
  let (a,c,f,r) := x
  let (b,d,g,v) := y
  let m := b+d
  let n := c+g
  let l := f+v
  ((m+g, a+c+d+l, n+r+v, l+r), (m, a+b+n, a+d+f+g, f+n))

theorem binary_gate (a b : Seq) :
    (firstFour (low a b), firstFour (high a b)) = gate (firstFour a) (firstFour b) := by
  have h2 : (2 : Bit) = 0 := by decide
  have h3 : (3 : Bit) = 1 := by decide
  have h4 : (4 : Bit) = 0 := by decide
  have h6 : (6 : Bit) = 0 := by decide
  have h10 : (10 : Bit) = 0 := by decide
  have hn (x : Bit) : -x = x := neg_eq_iff_add_eq_zero.mpr (Binary.twice _)
  have hh (x y : Bit) : x + (x + y) = y := by rw [← add_assoc, Binary.twice, zero_add]
  norm_num [firstFour, gate, high, low, one, two, X, Nat.choose, sub_eq_add_neg,
    h2, h3, h4, h6, h10, hn]
  simp [h2, h3, h4, h6, h10, hh, add_assoc, add_comm, add_left_comm]

theorem binary_step (p : V) (s : List Bool) :
    (firstFour (profile (step p) (s ++ [true])), firstFour (profile (step p) (s ++ [false]))) =
      gate (firstFour (profile p (true :: s))) (firstFour (profile p (false :: s))) := by
  rw [(transition _ _).1, (transition _ _).2, binary_gate]

/-- One pass on all pairs with a common middle word. -/
def advance (v : List Bool → Row) (s : List Bool) : Row :=
  match s.reverse with
  | [] => 0
  | b :: t =>
    let out := gate (v (true :: t.reverse)) (v (false :: t.reverse))
    if b then out.1 else out.2

def packed (p : V) (s : List Bool) : Row := firstFour (profile p s)

theorem advance_packed (p : V) : advance (packed p) = packed (step p) := by
  funext s
  induction s using List.reverseRecOn with
  | nil => simp [advance, packed, profile, firstFour, step]; rfl
  | append_singleton s b _ =>
    cases b <;> simp [advance, packed, ← binary_step]

private theorem profile_zero (s : List Bool) : profile 0 s = 0 := by
  have he := profile_add 0 0 s
  simpa using he

private theorem profile_initial (k : ℕ) (s : List Bool) :
    profile (full^[k] Orbit.empty) s =
      fun j => if s = List.replicate k false ∧ j = 0 then 1 else 0 := by
  induction k generalizing s with
  | zero =>
    cases s with
    | nil => simp [profile, Orbit.empty]
    | cons b s =>
      have hb (b : Bool) : branch Orbit.empty b = 0 := rfl
      cases b <;> simp [profile, hb, profile_zero] <;> rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', List.replicate_succ]
    cases s with
    | nil => funext j; simp [profile, full]
    | cons b s =>
      have ht (v : V) : branch (full v) true = 0 := rfl
      have hf (v : V) : branch (full v) false = v := rfl
      cases b <;> simp [profile, ht, hf, profile_zero, ih]; rfl

def initial (k : ℕ) (s : List Bool) : Row :=
  if s = List.replicate k false then (1, 0, 0, 0) else 0

theorem orbit (k r : ℕ) :
    advance^[r] (initial k) = packed (step^[r] (back k 0)) := by
  induction r with
  | zero =>
    have hb : back k 0 = full^[k] Orbit.empty := by simp [back, even]
    funext s
    simp only [Function.iterate_zero_apply, hb, packed, profile_initial]
    by_cases h : s = List.replicate k false <;>
      simp [initial, firstFour, h]
    rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, advance_packed, Function.iterate_succ_apply']

variable {k : ℕ}

/-- A symmetric matrix over the binary field contributes only its diagonal. -/
private theorem diag {α : Type} [Fintype α] (a : α → α → Bit) (ha : ∀ i j, a i j = a j i) :
    ∑ i, ∑ j, a i j = ∑ i, a i i := by
  let u : Finset (α × α) := univ.filter (fun p => p.1 ≠ p.2)
  have hu : ∑ p ∈ u, a p.1 p.2 = 0 := by
    refine sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _
      exact (congrArg (a p.1 p.2 + ·) (ha p.2 p.1)).trans (Binary.twice _)
    · intro p hp _ h
      exact (mem_filter.mp hp).2 (congrArg Prod.snd h)
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _, Ne.symm (mem_filter.mp hp).2⟩
    · exact fun _ _ => rfl
  rw [← Fintype.sum_prod_type' a, ← sum_filter_add_sum_filter_not _ (fun p => p.1 ≠ p.2), hu,
    zero_add, sum_filter, Fintype.sum_prod_type]
  simp

private theorem mod_square (x : Bit) : x*x = x := by revert x; decide

def coeff (k r : ℕ) (s : State k) : Bit :=
  (advance^[r] (initial k) (List.ofFn s)).1

theorem coeff_eq (r : ℕ) (s : State k) :
    coeff k r s = (vec k (step^[r] (back k 0)) s : ℤ) := by
  simp [coeff, orbit, packed, firstFour, vec]

private theorem reflected (hk : 0 < k) {n r : ℕ} (h : n+k = r+r) :
    (count n k : Bit) = Binary.form k (Binary.red (step^[r] (back k 0)))
      (Binary.red (step^[r] (back k 0))) := by
  let p := step^[r] (back k 0)
  have he : bracket k p p = ↑(count n k) := by
    rw [← count_bracket n hk, h, Function.iterate_add_apply]
    exact adjoint_pow (back k 0) p hk r
  change (count n k : Bit) = Binary.form k (Binary.red p) (Binary.red p)
  rw [Binary.form_red, he, Int.cast_natCast]

/-- The diagonal of reflection gives the first of the two readouts. -/
theorem fixed (hk : 0 < k) {n r : ℕ} (h : n+k = r+r) :
    (count n k : Bit) =
      ∑ s : State k, if mirror s = s then coeff k r s else 0 := by
  let p := step^[r] (back k 0)
  let a (s t : State k) := if mirror s = t then coeff k r s * coeff k r t else 0
  have hs (s t : State k) : a s t = a t s := by
    have hd : mirror s = t ↔ mirror t = s := by
      constructor <;> rintro rfl <;> simp
    simp only [a, hd, mul_comm]
  rw [reflected hk h, show Binary.form k (Binary.red p) (Binary.red p) =
      ∑ i, ∑ j, a i j by
        simp [a, Binary.form, Binary.view, Binary.red, coeff_eq, vec, p], diag a hs]
  simp [a, mod_square]

/-- The diagonal of one transfer followed by reflection gives the other readout. -/
theorem edge (hk : 0 < k) {n r : ℕ} (h : n+k = r+r+1) :
    (count n k : Bit) =
      ∑ s : State k, if allowed s (mirror s) then coeff k r s else 0 := by
  let p := step^[r] (back k 0)
  have he : bracket k p (step p) = ↑(count n k) := by
    rw [← count_bracket n hk, h, Nat.add_assoc, Function.iterate_add_apply,
      Function.iterate_succ_apply', ← adjoint_pow _ _ hk]
  have he' : (count n k : Bit) = Binary.form k (Binary.red p) (Binary.tick (Binary.red p)) := by
    rw [Binary.tick_red, Binary.form_red, he, Int.cast_natCast]
  let a (s t : State k) := coeff k r s * (coeff k r t * (transfer k t (mirror s) : Bit))
  have hs (s t : State k) : a s t = a t s := by
    have ht := transfer_mirror t (mirror s)
    rw [mirror_mirror] at ht
    simp [a, ht, mul_left_comm]
  rw [he', show Binary.form k (Binary.red p) (Binary.tick (Binary.red p)) =
      ∑ i, ∑ j, a i j by
        rw [Binary.form, Binary.view_tick hk]
        simp [a, Binary.view, Binary.red, vecMul, dotProduct, coeff_eq, vec, p,
          transferOver, mul_sum], diag a hs]
  apply sum_congr rfl
  intro s _
  by_cases h : allowed s (mirror s) <;> simp [a, transfer, h, mod_square]

/-- At odd widths reflection has no fixed mask, so odd lengths give even counts. -/
theorem odd_count_even (hk : k % 2 = 1) (n : ℕ) : count (2*n+1) k % 2 = 0 := by
  have he : (count (2*n+1) k : Bit) = 0 :=
    (reflected (r := n+k/2+1) (by omega) (by omega)).trans (Binary.alternating hk _)
  simpa [Bit, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] using he

private def spread : List ℕ → List ℕ
  | [] => []
  | c :: cs => c :: 0 :: spread cs

private theorem shifted_spread (a : ℕ → ℕ) (cs : List ℕ) (n t : ℕ) :
    shifted a (spread cs) (2*n+t) = shifted (fun i => a (2*i+t)) cs n := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    simp only [spread, shifted, zero_mul, zero_add]
    rw [show 2*n+t+1+1 = 2*(n+1)+t by omega, ih]

/-- A binary witness for the sequence T(2,k), T(4,k), ... gives twice its
order over the rationals. The initial zero shifts the nonzero residue
to index 2*d-1. -/
theorem order_of_half_witness {d : ℕ} (hk : 2 ≤ k) (ho : k % 2 = 1) (hd : 0 < d)
    (cs : List ℕ)
    (hz : ∀ i < d-1, shifted (fun n => count (2*n+2) k) cs i % 2 = 0)
    (hn : shifted (fun n => count (2*n+2) k) cs (d-1) % 2 ≠ 0) :
    OrderAtLeast k (2*d) := by
  have he (cs : List ℕ) (i : ℕ) : shifted (fun n => count (2*n+1) k) cs i % 2 = 0 := by
    induction cs generalizing i with
    | nil => rfl
    | cons c cs ih =>
      rw [shifted, Nat.add_mod, Nat.mul_mod, odd_count_even ho, ih]
      simp
  apply order_of_witness (p := 2) hk (0 :: spread cs)
  · intro i hi
    rw [shifted, zero_mul, zero_add]
    by_cases h : i % 2 = 0
    · rw [show i+1 = 2*(i/2)+1 by omega, shifted_spread]
      exact he cs _
    · rw [show i+1 = 2*(i/2)+2 by omega, shifted_spread]
      exact hz _ (by omega)
  · rw [shifted, zero_mul, zero_add, show 2*d-1+1 = 2*(d-1)+2 by omega, shifted_spread]
    exact hn

end ConjectureLab.ShiftedArraysTable.Channels
