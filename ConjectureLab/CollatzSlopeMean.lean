module

public import ConjectureLab.CollatzSlopeMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The first moment and the sum over depths

The first moment over a full period is exponentially small.
The depth sums of these moments converge, despite the strictly
positive limiting second moment.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace SlopeLaw
open Finset

noncomputable section

open InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def mean (d : ℕ) : ℝ := avg d id

theorem mean_nonneg (d : ℕ) : 0 ≤ mean d :=
  div_nonneg (sum_nonneg fun _ _ => (best_pos _ _).le) (by positivity)

theorem split_mean {a c : ℝ} (pa : 0 < a) (pc : 0 < c) :
    c*a ≤ c^3 + rootWeight a := by
  have h := Real.sq_sqrt pa.le
  rcases le_total c (Real.sqrt a) with l|l
  · rw [rootWeight,mul_comm a]
    exact (mul_le_mul_of_nonneg_right l pa.le).trans
      (le_add_of_nonneg_left (by positivity))
  have b := (sq_le_sq₀ (Real.sqrt_nonneg a) pc.le).mpr l
  rw [h] at b
  rw [pow_succ,mul_comm c a]
  exact (mul_le_mul_of_nonneg_right b pc.le).trans
    (le_add_of_nonneg_right (by unfold rootWeight; positivity))

theorem mean_bound (pos : 0 < d) : mean d ≤ 2*((99/100:ℝ)^2)^d := by
  let c : ℝ := (99/100:ℝ)^d
  have hc : 0 < c := by unfold c; positivity
  have h : c * mean d ≤ c^3 + avg d rootWeight := by
    rw [mean,← avg_scale]
    refine le_trans (avg_le d (g := fun a => c^3+rootWeight a) (fun _ p => split_mean p hc)) ?_
    rw [avg_add d (fun _ => c^3) rootWeight]
    exact add_le_add (avg_const d (by positivity)) le_rfl
  have b : (24/25:ℝ)^d ≤ c^3 := by
    rw [show c^3 = ((99/100:ℝ)^3)^d by unfold c; rw [← pow_mul,← pow_mul,Nat.mul_comm]]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [show ((99/100:ℝ)^2)^d = c^2 by unfold c; rw [← pow_mul,← pow_mul,Nat.mul_comm]]
  linarith only [h,(fraction_bound pos).trans b]

theorem mean_summable : Summable mean := by
  apply Summable.of_nonneg_of_le mean_nonneg _
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (99/100)^2)
      (by norm_num)).mul_left 2)
  intro d
  cases d with
  | zero =>
    have e : units 0 = ∅ := by unfold units; decide +kernel
    norm_num [mean,avg,e]
  | succ d => exact mean_bound (Nat.succ_pos d)

theorem mean_zero : Tendsto mean atTop (nhds 0) :=
  mean_summable.tendsto_atTop_zero

end
end SlopeLaw
end ConjectureLab.Collatz
