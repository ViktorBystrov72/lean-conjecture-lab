module

public import ConjectureLab.CollatzMinimumBounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Converting prefixes of either clock to the other

Rounding down loses at most a factor of two once the input
exceeds the divisor.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem width_bound (p : 0 < s) (l : s ≤ D) :
    s * (D/s) ≤ D ∧ D ≤ 2*s*(D/s) := by
  have a := Nat.mul_div_le D s
  have b : 1 ≤ D/s := (Nat.le_div_iff_mul_le p).mpr (by simpa)
  have g := Nat.mul_le_mul_left s b
  have e := Nat.mod_add_div D s
  have t := Nat.mod_lt D p
  rw [mul_assoc]
  omega

theorem entry_scale (pc : 0 < c) :
    ∃ s : ℕ, 0 < s ∧ ∀ {D k : ℕ}, s*k ≤ D → D ≤ 2*s*k →
      c*D ≤ log (normalized D) → Hit s k ((4*s+1)*k) := by
  obtain ⟨s,e⟩ := exists_nat_gt (2/c)
  have p : 0 < s := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < 2/c) e
  refine ⟨s,p,fun {D k} l u v => ?_⟩
  have w : (2:ℝ)*k ≤ c*D := by
    have h := (div_lt_iff₀ pc).mp e
    have a : (s:ℝ)*k ≤ D := by exact_mod_cast l
    linarith only [mul_le_mul_of_nonneg_left a pc.le,
      mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg k)]
  have t : (D:ℝ)/(3*s) ≤ k := by
    rw [div_le_iff₀ (by positivity)]
    have z : (D:ℝ) ≤ 2*s*k := by exact_mod_cast u
    linarith only [z,show 0 ≤ (s:ℝ)*k by positivity]
  have b : (k:ℝ)*log 2 ≤ k :=
    mul_le_of_le_one_right (by positivity) (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have h : 2*D+k ≤ (4*s+1)*k := by
    rw [add_mul,one_mul,mul_assoc]
    rw [mul_assoc] at u
    omega
  exact (hit_of_minimum p (by linarith only [b,t,v,w] :
    (k:ℝ)*log 2+D/(3*(s:ℝ)) ≤ log (normalized D))).weaken le_rfl h

theorem growth_scale (p : 0 < B) (a : After L B) (s : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {D k : ℕ}, (s+1)*k ≤ D → D ≤ 2*(s+1)*k →
      Hit L k (s*k) → c*D ≤ log (normalized D) := by
  let b := min (log 2) (log (factor B))
  have g : 0 < b := lt_min (log_pos (by norm_num)) (log_pos (factor_gt p))
  refine ⟨b/(2*(s+1:ℝ)),by positivity,fun {D k} l u h => ?_⟩
  have v := h.growth a k
  rw [add_mul,one_mul] at l
  apply le_trans _ (v.trans (log_le_log (normalized_pos _) (normalized_strict.monotone l)))
  have e : (D:ℝ) ≤ 2*((s:ℝ)+1)*k := by exact_mod_cast u
  have t := mul_le_mul_of_nonneg_left e g.le
  apply le_trans (b := (k:ℝ)*b)
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [t]
  exact le_min (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg k))
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg k))

end
end Minima
end ConjectureLab.Collatz
