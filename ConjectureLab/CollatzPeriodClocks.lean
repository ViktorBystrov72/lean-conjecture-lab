module

public import ConjectureLab.CollatzPeriodWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Shortcut, odd and ordinary cycle lengths

The family a p + b u includes the shortcut period p, the number u of
odd inputs per lap, and the ordinary period p + u. Each clock has an
irrational rotation whose displacement is bounded by twice the log gap.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

def Reading (a b w : ℕ) : Prop :=
  ∃ n p, Lap n p ∧ w = a*p + b*oddSteps p n

def Aligned (a b : ℕ) (α : ℝ) : Prop :=
  Nonresonant α ∧ ∀ p u : ℕ, 0 ≤ gap p u →
    ∃ m : ℕ, |((a*p + b*u : ℕ) : ℝ)*α-m| ≤ 2*gap p u

theorem Lap.same_counts {n p y : ℕ} (h : Lap n p) (hy : y ∈ vertices n p) :
    oddSteps p y = oddSteps p n := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  have eq : oddSteps (i+p) n = oddSteps (p+i) n := by rw [Nat.add_comm]
  rw [oddSteps_add, oddSteps_add p, h.loop] at eq
  omega

theorem Lap.exclusive {n p m q a b : ℕ} (c : Lap n p) (d : Lap m q)
    (ne : a*p+b*oddSteps p n ≠ a*q+b*oddSteps q m) :
    Disjoint (vertices n p) (vertices m q) := by
  by_cases eq : p = q
  · subst q
    apply disjoint_left.mpr
    intro x hx hy
    exact ne (by rw [← c.same_counts hx, ← d.same_counts hy])
  exact c.disjoint d eq

private theorem half_log : (1:ℝ)/2 ≤ Real.log 2 := by
  have aux := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at aux
  linarith

private theorem no_equal_powers (d : ℕ) (pos : 0 < d) (m : ℕ) :
    d * Real.log 2 ≠ m * Real.log 3 := by
  intro eq
  rw [← Real.log_pow, ← Real.log_pow] at eq
  have same : (2:ℝ)^d = 3^m :=
    Real.strictMonoOn_log.injOn (by exact (by positivity : (0:ℝ) < 2^d))
      (by exact (by positivity : (0:ℝ) < 3^m)) eq
  have nat : (2:ℕ)^d = 3^m := by exact_mod_cast same
  have even : 2 ∣ 2^d := Nat.pow_dvd_pow 2 (show 1 ≤ d from pos)
  have odd : 3^m % 2 = 1 := by rw [Nat.pow_mod]; simp
  omega

private theorem scaled_rotation {a : ℕ} (b : ℕ) (ha : 0 < a)
    {w z : ℝ} (hw : 1/2 ≤ w) (hz : 1/2 ≤ z)
    (irr : ∀ d : ℕ, 0 < d → ∀ m : ℕ, d*w ≠ m*z) :
    Nonresonant (w / (a*z+b*w)) ∧ ∀ p u : ℕ,
      |((a*p+b*u : ℕ) : ℝ)*(w / (a*z+b*w))-u| ≤ 2*|p*w-u*z| := by
  have wp : 0 < w := by linarith
  have zp : 0 < z := by linarith
  have den : 0 < (a:ℝ)*z+b*w := by positivity
  constructor
  · refine ⟨by positivity, fun d hd m eq => ?_⟩
    rw [← mul_div_assoc, div_eq_iff den.ne'] at eq
    have mp : 0 < m := by
      by_contra! h
      rw [show m = 0 by omega, Nat.cast_zero, zero_mul] at eq
      exact (by positivity : (0:ℝ) < d*w).ne eq.symm
    have gt : m*b < d := by
      have aux : (0:ℝ) < m * a * z := by positivity
      have le : (m:ℝ) * b * w < d*w := by linarith only [eq, aux]
      exact_mod_cast lt_of_mul_lt_mul_right le wp.le
    apply irr (d-m*b) (by omega) (m*a)
    rw [Nat.cast_sub gt.le, Nat.cast_mul, Nat.cast_mul]
    linarith only [eq]
  · intro p u
    have le : (a:ℝ) ≤ 2*(a*z+b*w) := by
      nlinarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg a : (0:ℝ) ≤ a),
        show (0:ℝ) ≤ b*w by positivity]
    push_cast
    rw [← mul_div_assoc, div_sub' den.ne',
      show ((a:ℝ)*p+b*u)*w-(a*z+b*w)*(u:ℝ) = a*(p*w-u*z) by ring,
      abs_div, abs_mul, abs_of_pos den, abs_of_pos (by positivity : (0:ℝ) < a),
      div_le_iff₀ den]
    linarith only [mul_le_mul_of_nonneg_right le (abs_nonneg (p*w-u*z))]

theorem aligned_clock {a b : ℕ} (pos : 0 < a+b) : ∃ α, Aligned a b α := by
  have h3 := half_log.trans (Real.log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 3))
  by_cases ha : 0 < a
  · obtain ⟨h, e⟩ := scaled_rotation b ha half_log h3 no_equal_powers
    refine ⟨_, h, fun p u ge => ⟨u, ?_⟩⟩
    have q := e p u
    rw [← gap, abs_of_nonneg ge] at q
    exact q
  · have rev : ∀ d : ℕ, 0 < d → ∀ m : ℕ, d * Real.log 3 ≠ m * Real.log 2 := by
      intro d hd m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have lt : 0 < Real.log 3 := by linarith
        simpa using (by positivity : (0:ℝ) < d * Real.log 3).ne'
      exact (no_equal_powers _ hm _).symm
    obtain ⟨h, e⟩ := scaled_rotation (a := b) a (by omega) h3 half_log rev
    refine ⟨_, h, fun p u ge => ⟨p, ?_⟩⟩
    have q := e u p
    rw [Nat.add_comm, abs_sub_comm ((u:ℝ) * Real.log 3), ← gap, abs_of_nonneg ge] at q
    exact q

end Periods
end ConjectureLab.Collatz
