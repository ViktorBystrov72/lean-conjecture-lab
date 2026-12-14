module

public import ConjectureLab.ShiftedArraysRank

/-! # The extreme coefficient in the kernel of the A250351 transfer

At the bottom degree of a path to zero it suffices to follow one
coefficient, together with its sums over deletions. This file proves
the arithmetic nonvanishing statements for that recurrence.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable.RankIndex

/-- Integer recurrence for the sum over `m` successive deletions after `r` steps. -/
def weight : ℕ → ℕ → ℤ
  | 0, m => m.factorial
  | r+1, m => (1-(m : ℤ)) * weight r (m+2) + m * ((m : ℤ)-2) * weight r (m+1)

private def diff (f : ℕ → ℤ) (x : ℕ) := f (x+1) - f x

/-- All forward differences, including the function itself, are nonnegative. -/
private def Good (f : ℕ → ℤ) : Prop := ∀ j x, 0 ≤ (diff^[j] f) x

variable {f g : ℕ → ℤ}

private theorem diff_add (f g : ℕ → ℤ) (j x : ℕ) :
    (diff^[j] (fun i => f i + g i)) x = (diff^[j] f) x + (diff^[j] g) x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply', diff, ih]
    ring

private theorem good_const (a : ℕ) : Good (fun _ => (a : ℤ)) := by
  intro j x
  cases j with
  | zero => exact Int.natCast_nonneg a
  | succ j =>
    have e (i : ℕ) : diff^[i] (fun _ => (0 : ℤ)) = fun _ => 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih]; ext; simp [diff]
    have h : diff (fun _ => (a : ℤ)) = fun _ => 0 := by ext; simp [diff]
    rw [Function.iterate_succ_apply, h, e]

private theorem Good.add (hf : Good f) (hg : Good g) : Good (fun x => f x + g x) := by
  intro j x
  rw [diff_add]
  exact add_nonneg (hf j x) (hg j x)

private theorem Good.shift (hf : Good f) (a : ℕ) : Good (fun x => f (x+a)) := by
  have e (j x : ℕ) : (diff^[j] (fun i => f (i+a))) x = (diff^[j] f) (x+a) := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', diff, ih]
      rw [show x+1+a = x+a+1 by omega]
  intro j x
  rw [e]
  apply hf

private theorem Good.const_mul (hf : Good f) (a : ℕ) : Good (fun x => a * f x) := by
  induction a with
  | zero => simpa using good_const 0
  | succ a ih => simpa only [Nat.cast_succ, add_mul, one_mul] using ih.add hf

private theorem Good.delta (hf : Good f) : Good (diff f) := fun j x => hf (j+1) x

private theorem Good.mul_index (hf : Good f) : Good (fun x => x * f x) := by
  intro j x
  induction j generalizing f x with
  | zero => exact mul_nonneg (Int.natCast_nonneg x) (hf 0 x)
  | succ j ih =>
    have e : diff (fun i => i * f i) = fun i => i * diff f i + f (i+1) := by
      ext i
      simp only [diff, Nat.cast_succ]
      ring
    rw [Function.iterate_succ_apply, e]
    rw [diff_add]
    exact add_nonneg (ih hf.delta x) (hf.shift 1 j x)

private def aux : ℕ → ℕ → ℤ
  | 0, _ => 1
  | r+1, x => (r+4 : ℕ) * aux r (x+2) + (r+3 : ℕ) * (x * aux r (x+2)) +
      x * ((x+2 : ℕ) * diff (aux r) (x+1))

private theorem aux_good (r : ℕ) : Good (aux r) := by
  induction r with
  | zero => simpa [aux] using good_const 1
  | succ r ih =>
    have a := ih.shift 2
    have b := ih.delta.shift 1
    have h : Good (fun x => (x+2 : ℕ) * diff (aux r) (x+1)) := by
      simpa only [Nat.cast_add, add_mul] using b.mul_index.add (b.const_mul 2)
    exact ((a.const_mul (r+4)).add (a.mul_index.const_mul (r+3))).add h.mul_index

private theorem aux_pos (r x : ℕ) : 0 < aux r x := by
  induction r generalizing x with
  | zero => exact zero_lt_one
  | succ r ih =>
    rw [aux]
    have h : 0 ≤ diff (aux r) (x+1) := aux_good r 1 (x+1)
    have := ih (x+2)
    positivity

private theorem weight_factor (r x : ℕ) :
    weight r (x+2) = (-1)^r * ((x+2+r).factorial : ℤ) * aux r x := by
  induction r generalizing x with
  | zero => simp [weight, aux]
  | succ r ih =>
    rw [weight, show x+2+1 = x+1+2 by omega, ih (x+2), ih (x+1), aux, diff, pow_succ]
    rw [show x+2+2+r = (x+2+r.succ)+1 by omega, Nat.factorial_succ,
      show x+1+2+r = x+2+r.succ by omega]
    push_cast
    ring

theorem weight_ne_zero (r : ℕ) : weight r 0 ≠ 0 := by
  cases r with
  | zero => simp [weight]
  | succ r =>
    have he : weight (r+1) 0 = weight r (0+2) := by simp [weight]
    rw [he, weight_factor r 0]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (by exact_mod_cast Nat.factorial_ne_zero _)) (aux_pos _ _).ne'

section PositiveCharacteristic

variable (F : Type*) [Field F] {p : ℕ} [CharP F p]

private theorem small_cast {n : ℕ} (hn : 0 < n) (hu : n < p) : (n : F) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff F p]
  exact fun h => hu.not_ge (Nat.le_of_dvd hn h)

private theorem weight_vanish (hp : 0 < p) {r m : ℕ} (h : p ≤ r+m) :
    (weight r m : F) = 0 := by
  induction r generalizing m with
  | zero =>
    rw [weight, Int.cast_natCast, CharP.cast_eq_zero_iff F p]
    exact Nat.dvd_factorial hp (by omega)
  | succ r ih =>
    rw [weight]
    push_cast
    rw [ih (m := m+2) (by omega), ih (m := m+1) (by omega)]
    ring

/-- At the last possible nonzero level only increments of one survive. -/
private theorem weight_edge {r m : ℕ} (h : r+m+1 = p) (hm : 4 ≤ m) :
    (weight r m : F) ≠ 0 := by
  induction r generalizing m with
  | zero =>
    rw [weight, Int.cast_natCast]
    have nz (i : ℕ) (hi : i < p) : (i.factorial : F) ≠ 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.factorial_succ, Nat.cast_mul]
        exact mul_ne_zero (small_cast F (by omega) hi) (ih (by omega))
    exact nz m (by omega)
  | succ r ih =>
    rw [weight]
    push_cast
    rw [weight_vanish F (p := p) (r := r) (m := m+2) (by omega) (by omega), mul_zero,
      zero_add, show (2 : F) = ((2 : ℕ) : F) by simp, ← Nat.cast_sub (show 2 ≤ m by omega)]
    exact mul_ne_zero (mul_ne_zero (small_cast F (p := p) (by omega) (by omega))
      (small_cast F (p := p) (by omega) (by omega))) (ih (by omega) (by omega))

theorem weight_prime (hp : 5 ≤ p) : (weight (p-3) 0 : F) ≠ 0 := by
  have e (r : ℕ) : weight (r+2) 0 = -weight r 4 := by
    rw [weight, weight]
    norm_num
  rw [show p-3 = p-5+2 by omega, e, Int.cast_neg, neg_ne_zero]
  exact weight_edge F (p := p) (by omega) le_rfl

end PositiveCharacteristic

end ConjectureLab.ShiftedArraysTable.RankIndex
