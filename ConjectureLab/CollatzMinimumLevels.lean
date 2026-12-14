module

public import ConjectureLab.CollatzMinimumImage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Monotonicity of the normalized minimum and the cost of one step

The old source still competes at the next depth. Thus each
logarithmic increase costs at most one third of the reciprocal
of the present odd target.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def normalized (d : ℕ) : ℝ := (bottom d : ℝ) / 3^d

theorem normalized_pos (d : ℕ) : 0 < normalized d := by
  have := bottom_pos d
  unfold normalized
  positivity

theorem normalized_zero : normalized 0 = 1 := by simp [normalized,bottom_zero]

theorem normalized_strict : StrictMono normalized := by
  apply strictMono_nat_of_lt_succ
  intro d
  have e : (3:ℝ)*bottom d < bottom (d+1) := by exact_mod_cast bottom_next d
  rw [normalized,normalized,div_lt_div_iff₀ (by positivity) (by positivity),pow_succ']
  rw [← mul_assoc,mul_comm (bottom d:ℝ)]
  exact mul_lt_mul_of_pos_right e (by positivity)

theorem source_bound (e : orbit grow d x = bottom d) : (x:ℝ) ≤ normalized d := by
  rw [normalized,le_div_iff₀ (by positivity),mul_comm,← e]
  exact_mod_cast grow_lower x d

theorem normalized_ge (d : ℕ) : 1 ≤ normalized d :=
  normalized_zero.ge.trans (normalized_strict.monotone (Nat.zero_le d))

theorem normalized_le (p : 0 < x) (d : ℕ) : normalized d ≤ level d x :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (bottom_le p d)) (by positivity)

theorem weight_attained (e : orbit grow d x = bottom d) :
    weight d x = (normalized d)⁻¹ := by rw [weight,level,e,normalized]

theorem peak_normalized (p : 0 < d) : peak d = (normalized d)⁻¹ := by
  obtain ⟨x,h,e⟩ := attained d
  apply le_antisymm _ ((weight_attained e).symm.le.trans (weight_peak h p))
  obtain ⟨z,⟨_,a⟩,b⟩ := peak_source p
  rw [← b,weight]
  simpa only [one_div] using
    one_div_le_one_div_of_le (normalized_pos d) (normalized_le a.leader.pos d)

theorem upper_factor (d : ℕ) :
    normalized (d+1) ≤ normalized d * (1+1/(3*target d)) := by
  have c := target_odd d
  have p := target_pos d
  have l := bottom_grow d
  rw [bottom_eq d,show grow (2^time d * target d) = 2^time d * (3*target d+1) by
    change orbit grow 1 _ = _
    rw [grow_scale]
    exact congrArg (2^time d * ·) (grow_odd (by omega))] at l
  rw [normalized,normalized,bottom_eq d]
  apply (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr l) (by positivity)).trans_eq
  push_cast
  rw [pow_succ]
  field_simp

theorem log_increment (d : ℕ) :
    log (normalized (d+1)) - log (normalized d) ≤ 1/3 * (1/(target d:ℝ)) := by
  have p := target_pos d
  have h := log_le_log (normalized_pos _) (upper_factor d)
  rw [log_mul (normalized_pos _).ne' (by positivity)] at h
  linarith only [h,log_le_sub_one_of_pos (by positivity : (0:ℝ)<1+1/(3*target d)),
    show (1:ℝ)/(3*target d) = 1/3*(1/(target d:ℝ)) by ring]

theorem log_budget (D : ℕ) :
    3 * log (normalized D) ≤ ∑ d ∈ range D, 1/(target d:ℝ) := by
  induction D with
  | zero => simp [normalized_zero]
  | succ d ih => rw [sum_range_succ]; linarith only [ih,log_increment d]

end
end Minima
end ConjectureLab.Collatz
