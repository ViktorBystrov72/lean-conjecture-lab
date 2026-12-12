module

public import ConjectureLab.CollatzTrack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Parity weights in translated intervals

A tilt slightly above 1.7 and a rational threshold make the
exponent 19/20 available with a linear time budget. All numerical
comparisons reduce to inequalities between integers.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

namespace Intervals

noncomputable def tilt : ℝ := 41/24
noncomputable def rate : ℝ := 772749/400000

def cutoff (k : ℕ) := 94*k/149
def reduced (k : ℕ) := (485*cutoff k + 305)/306

theorem tilt_ge : 1 ≤ tilt := by norm_num [tilt]
theorem rate_ge : 1 ≤ rate := by norm_num [rate]
theorem rate_pos : 0 < rate := zero_lt_one.trans_le rate_ge

theorem rate_power : rate^20 ≤ 2^19 := by norm_num [rate]

set_option exponentiation.threshold 512 in
theorem size_reduced (k : ℕ) : 3^cutoff k ≤ 2^reduced k := by
  apply (Nat.pow_le_pow_iff_left (n := 306) (by decide)).mp
  rw [← pow_mul, ← pow_mul, Nat.mul_comm (cutoff k), pow_mul]
  have ctrl : 485 * cutoff k ≤ reduced k * 306 := by unfold reduced; omega
  have base : 3^306 ≤ 2^485 := by decide +kernel
  exact (Nat.pow_le_pow_left base (cutoff k)).trans
    ((pow_mul 2 485 (cutoff k)).symm.le.trans (Nat.pow_le_pow_right (by decide) ctrl))

theorem drop_reduced (k : ℕ) :
    reduced k ≤ k ∧ 11400*(reduced k+1) + (k+4) ≤ 11400*(k+4) := by
  unfold reduced cutoff
  omega

private theorem weight_rate : (1+tilt)^149 ≤ rate^149 * tilt^94 := by
  norm_num [tilt, rate]

private theorem weight_bound (k : ℕ) : (1+tilt)^k ≤ rate^k * tilt^(cutoff k+1) := by
  have ht := zero_lt_one.trans_le tilt_ge
  have hr := rate_pos
  have ctrl : 94*k ≤ (cutoff k + 1)*149 := by unfold cutoff; omega
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 149 ≠ 0)).mp
  rw [← pow_mul, Nat.mul_comm k, pow_mul, mul_pow, ← pow_mul rate, Nat.mul_comm k,
    pow_mul, ← pow_mul tilt]
  have le := pow_le_pow_left₀ (by positivity) weight_rate k
  rw [mul_pow, ← pow_mul tilt] at le
  exact le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ tilt_ge ctrl) (by positivity))

private theorem pair (k x : ℕ) :
    tilt^oddSteps (k+1) x + tilt^oddSteps (k+1) (2^k+x) =
      (1+tilt) * tilt^oddSteps k x := by
  have odd : 3^oddSteps k x % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [oddSteps_add k 1, oddSteps_add k 1, ← Nat.mul_one (2^k), oddSteps_affine,
    orbit_shortcut_affine, Nat.mul_one (3^_)]
  simp only [oddSteps, Nat.zero_add, pow_add]
  split <;> split <;> first | ring1 | omega

theorem parity_sum (k : ℕ) :
    ∑ x ∈ range (2^k), tilt^oddSteps k x = (1+tilt)^k := by
  induction k with
  | zero => simp [oddSteps]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two, sum_range_add, ← sum_add_distrib]
    simp_rw [pair]
    rw [← mul_sum, ih, pow_succ']

variable {k B : ℕ} {s : Finset ℕ}

theorem translated_sum (inside : ∀ x ∈ s, B ≤ x ∧ x < B+2^k) :
    ∑ x ∈ s, tilt^oddSteps k x ≤ (1+tilt)^k := by
  let f (x : ℕ) := x % 2^k
  have sep (x : ℕ) (hx : x ∈ s) (y : ℕ) (hy : y ∈ s) (lt : x < y) : f x ≠ f y := by
    intro eq
    have dv := (Nat.modEq_iff_dvd' lt.le).mp (show x ≡ y [MOD 2^k] from eq)
    have := Nat.le_of_dvd (by omega : 0 < y-x) dv
    have := inside x hx
    have := inside y hy
    omega
  have inj : Set.InjOn f ↑s := by
    intro x hx y hy eq
    rcases lt_trichotomy x y with lt | same | gt
    · exact (sep x hx y hy lt eq).elim
    · exact same
    exact (sep y hy x hx gt eq.symm).elim
  have ht := zero_lt_one.trans_le tilt_ge
  rw [← parity_sum]
  calc
    _ = ∑ y ∈ s.image f, tilt^oddSteps k y := by
      rw [sum_image inj]
      exact sum_congr rfl fun x _ => by rw [show oddSteps k (f x) = oddSteps k x from
        (shortcut_digit_split k x).1]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro y hy
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))

theorem heavy (inside : ∀ x ∈ s, B ≤ x ∧ x < B+2^(k+4))
    (many : ∀ x ∈ s, cutoff k < oddSteps (k+4) x) :
    (s.card : ℝ) ≤ (1+tilt)^4 * rate^k := by
  have ht := zero_lt_one.trans_le tilt_ge
  apply le_of_mul_le_mul_right _ (by positivity : 0 < tilt^(cutoff k+1))
  calc
    _ = ∑ _x ∈ s, tilt^(cutoff k+1) := by simp
    _ ≤ ∑ x ∈ s, tilt^oddSteps (k+4) x :=
      sum_le_sum fun x hx => pow_le_pow_right₀ tilt_ge (many x hx)
    _ ≤ (1+tilt)^(k+4) := translated_sum inside
    _ ≤ _ := by
      rw [Nat.add_comm k, pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (weight_bound k) (by positivity)

end Intervals
end Periods
end ConjectureLab.Collatz
