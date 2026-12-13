module

public import ConjectureLab.CollatzRecordStepInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The record step under an irrationality exponent hypothesis

Here Sharp refers to the irrationality exponent of log 2 / log 3.
We do not assume the stronger gap margin of an individual record.
In particular the exponent hypothesis acts on both signs of the gap.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordSteps

noncomputable section

open Periods Filter
open Markers (Record Near)

variable {p u q v r w n m j i k l x y : ℕ}

variable {δ : ℝ}

theorem Neighbor.large (h : Neighbor p u q v) (a : 32*k^15 ≤ p) : k ≤ p-q := by
  by_contra! bad
  exact (a.trans_lt h.universal).not_ge
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad.le _))

theorem short_steps (s : CurveBounds.Sharp) (hd : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ∀ u q v, Neighbor p u q v →
      (p:ℝ) < 2*((p-q:ℕ):ℝ)^(1+δ) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (s.gap_lower hd)
  filter_upwards [eventually_ge_atTop (32*K^15)] with p t
  intro u q v h
  exact h.bound (hK (p-q) (h.large t) (u-v))

theorem large_first (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p u, First n p u → k ≤ p := by
  filter_upwards [eventually_ge_atTop (3^k)] with n t
  intro p u f
  exact ((f.near.deep t).trans (Markers.binary_longer f.recd.gap)).le

theorem first_period (s : CurveBounds.Sharp) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p u, First n p u →
      (p:ℝ) < 2*(2*(3*(n:ℝ)+1))^(1+δ) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (short_steps s hd)
  filter_upwards [large_first K] with n t
  intro p u f
  obtain ⟨q,v,h⟩ := f.neighbor
  apply (hK p (t p u f) u q v h).trans_le
  have w : ((p-q:ℕ):ℝ) ≤ 2*(3*n+1) := by exact_mod_cast (f.width h).le
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) w (by positivity))
    (by norm_num)

theorem minimum_bounds (s : CurveBounds.Sharp) (hd : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ∀ u m, Record p u → Markers.Band p u m →
      (p:ℝ) < 2*(3*((m:ℝ)+1))^(1+δ) ∧ 3*(m:ℝ) ≤ 2*(p:ℝ)^(2+δ) := by
  filter_upwards [short_steps s hd,s.caps hd,eventually_gt_atTop 1] with p t c hp
  intro u m h b
  obtain ⟨q,v,a⟩ := neighbor h hp
  have r : p-q ≤ 3*(m+1) := by have := a.minimum b; omega
  have l : ((p-q:ℕ):ℝ) ≤ 3*(m+1) := by exact_mod_cast r
  exact ⟨(t u q v a).trans_le (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) l (by positivity)) (by norm_num)),
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (b.upper h.gap))
      (by norm_num : (0:ℝ) ≤ 3)).trans (c u h.gap)⟩

end
end RecordSteps
end ConjectureLab.Collatz
