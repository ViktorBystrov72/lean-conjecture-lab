module

public import ConjectureLab.CollatzDescentComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Divergence on the decreasing side of the growth factor

If the series converged there, a mixed moment would force
a lower bound on its sum. Taking the auxiliary exponent up
to the original one makes that lower bound unbounded.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

theorem lower_bill (p : 0 ≤ s) (h : s < q) (f : factor q ≤ factor s)
    (a : Summable (cost q (factor q))) :
    1/2 ≤ (2^(q-s)-1) * ∑' k, cost q (factor q) k := by
  obtain ⟨L,v,b⟩ := large_split h
  have g := sub_nonneg.mpr (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (sub_nonneg.mpr h.le))
  have e (n : ℕ) : 1 ≤ 1/2 + L^s * cost q (factor q) n +
      (2^(q-s)-1) * ∑' k, cost q (factor q) k := by
    refine (joint_start h.le f n).trans (add_le_add (joint_split p h.le v b n)
      (mul_le_mul_of_nonneg_left ?_ g))
    refine le_trans ?_ (a.sum_le_tsum (range (n+1)) (fun k _ => (cost_pos (factor_pos _) _ _).le))
    rw [sum_range_succ']
    exact le_add_of_nonneg_right (cost_pos (factor_pos _) _ _).le
  have lim := ((a.tendsto_atTop_zero.const_mul (L^s)).const_add (1/2)).add_const
    ((2^(q-s)-1) * ∑' k, cost q (factor q) k)
  linarith only [ge_of_tendsto' lim e]

theorem diverges_pos (p : 0 < q) (f : ∀ s, 0 ≤ s → s < q → factor q ≤ factor s) :
    ¬ Summable (cost q (factor q)) := by
  intro a
  let g (s : ℝ) := (2^(q-s)-1) * ∑' k, cost q (factor q) k
  have h : Continuous g :=
    (((Real.continuous_const_rpow (a := 2) (by norm_num)).comp
      (continuous_const.sub continuous_id)).sub continuous_const).mul continuous_const
  have e : ∀ᶠ s in nhdsWithin q (Set.Iio q), 1/2 ≤ g s := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds p)]
      with s l b
    exact lower_bill (le_of_lt b) l (f s (le_of_lt b) l) a
  have j := ge_of_tendsto ((h.tendsto q).mono_left nhdsWithin_le_nhds) e
  norm_num [g] at j

theorem diverges_zero : ¬ Summable (cost 0 (factor 0)) := by
  have h : cost 0 (factor 0) = fun _ => 1 := by
    funext k
    simp [cost,mass,total,factor,show (1:ℝ)+1 = 2 by norm_num]
  rw [h,summable_const_iff]
  exact one_ne_zero

theorem cost_mono (p : 0 < L) (h : L ≤ R) (a : Summable (cost q L)) :
    Summable (cost q R) := by
  refine Summable.of_nonneg_of_le (fun k => (cost_pos (p.trans_le h) _ k).le) ?_ a
  exact fun k => div_le_div_of_nonneg_left (mass_pos _ _).le (by positivity)
    (pow_le_pow_left₀ p.le h _)

end
end Descent
end ConjectureLab.Collatz
