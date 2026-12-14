module

public import ConjectureLab.CollatzDescentRapid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The normalized deficit and escape

The critical power of the least crossing start times the finite
minimum tends to zero exactly when every positive orbit repeats.
The same scaling bounds the limiting deficit by a single residual
at any previously certified cutoff.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

open Flux

def scaled (B : ℕ) : ℝ := (least B:ℝ)^saving * optimum B

theorem optimum_nonneg (B : ℕ) : 0 ≤ optimum B := le_trans (by positivity) (tail_lower B)

theorem least_factor (B : ℕ) : 1 ≤ (least B:ℝ)^saving :=
  Real.one_le_rpow (by exact_mod_cast least_pos B) saving_pos.le

theorem scaled_lower (B : ℕ) : optimum B ≤ scaled B :=
  le_mul_of_one_le_left (optimum_nonneg _) (least_factor _)

theorem scaled_upper (B : ℕ) :
    scaled B ≤ (least B:ℝ)^saving * rapid B + residual (least B) := by
  have a := least_pos B
  refine (mul_le_mul_of_nonneg_left (least_estimate B) (by positivity :
    0 ≤ (least B:ℝ)^saving)).trans_eq ?_
  rw [mul_add,mul_div_cancel₀ _ (by positivity)]

theorem scaled_iff : NoEscape ↔ Tendsto scaled atTop (nhds 0) := by
  constructor
  · intro no
    have t := rapid_limit.add (residual_limit.comp (least_limit no))
    rw [add_zero] at t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun B => (optimum_nonneg B).trans (scaled_lower B)) scaled_upper
  intro a
  exact optimum_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
    optimum_nonneg scaled_lower)

theorem rapid_vanish : Tendsto rapid atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds rapid_limit rapid_nonneg
    (fun B => le_mul_of_one_le_left (rapid_nonneg B) (least_factor B))

theorem rate_bound (p : 0 < M) (h : M ≤ least B) :
    Flux.rate ≤ residual M / (M:ℝ)^saving := by
  have t := rapid_vanish.add_const (residual M / (M:ℝ)^saving)
  rw [zero_add] at t
  exact le_of_tendsto_of_tendsto optimum_limit t
    ((eventually_ge_atTop B).mono fun _ l => exit_estimate p (h.trans (least_mono l)))

end
end Descent
end ConjectureLab.Collatz
