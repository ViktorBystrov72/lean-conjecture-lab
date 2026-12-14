module

public import ConjectureLab.CollatzDescentFrequency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A moving cutoff for the minimum

Below a moving cutoff, the critical moment is controlled by
a smaller free moment. Above it, a larger minimum moment pays
for the critical one at a slightly reduced growth factor.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

open Real

theorem cut (a : 0 ≤ s) (b : s ≤ p) (c : p ≤ q)
    (h : 0 < r) (g : 0 < m) (l : m ≤ w) :
    m^p ≤ w^s * r^(p-s) + m^q / r^(q-p) := by
  rcases le_total m r with e|e
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have t := mul_le_mul (rpow_le_rpow g.le l a)
      (rpow_le_rpow g.le e (sub_nonneg.mpr b)) (by positivity) (rpow_nonneg (g.le.trans l) _)
    rwa [← rpow_add g,add_sub_cancel] at t
  apply le_add_of_nonneg_of_le (mul_nonneg (rpow_nonneg (g.le.trans l) _) (by positivity))
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow h.le e (sub_nonneg.mpr c))
    (rpow_nonneg g.le p)).trans_eq ?_
  rw [← rpow_add g,add_sub_cancel]

theorem mass_cut (a : 0 ≤ s) (b : s ≤ p) (c : p ≤ q) (h : 0 < r) (k : ℕ) :
    mass p k ≤ (factor s * r^(p-s))^k + mass q k / (r^(q-p))^k := by
  rw [mul_pow,← free_total,rpow_pow_comm h.le,rpow_pow_comm h.le,mass,mass,
    total,total,total,sum_mul,sum_div,← sum_add_distrib]
  exact sum_le_sum fun x _ => cut a b c (by positivity) (low_pos k x) (low_le le_rfl)

theorem cost_cut (a : 0 ≤ s) (b : s ≤ critical) (c : critical ≤ q)
    (h : 0 < r) (k : ℕ) :
    cost critical rate k ≤ (factor s * r^(critical-s) / rate)^k +
      cost q (rate * r^(q-critical)) k := by
  refine (div_le_div_of_nonneg_right (mass_cut a b c h k)
    (pow_nonneg rate_pos.le k)).trans_eq ?_
  rw [cost,add_div,div_pow,mul_pow rate]
  ring

theorem cut_factor (l : L < rate) (q : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ L < rate * r^(q-critical) := by
  have h : ContinuousAt (fun r : ℝ => rate * r^(q-critical)) 1 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl one_ne_zero))
  have e := h.eventually (lt_mem_nhds (show L < rate * (1:ℝ)^(q-critical) by simpa))
  exact (show ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1),
      0 < r ∧ r < 1 ∧ L < rate * r^(q-critical) from by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one),
      self_mem_nhdsWithin,e.filter_mono nhdsWithin_le_nhds] with r a b c using ⟨a,b,c⟩).exists

theorem below (p : 0 < L) (l : L < rate) (c : critical ≤ q) : ¬ Summable (cost q L) := by
  intro d
  obtain ⟨r,h,u,t⟩ := cut_factor l q
  obtain ⟨s,a,b,g⟩ := factor_bend h u
  have k := summable_geometric_of_lt_one
    (div_nonneg (mul_nonneg (factor_pos s).le (rpow_nonneg h.le _)) rate_pos.le)
    ((div_lt_one rate_pos).mpr g)
  exact cost_diverges critical_pos.le le_rfl
    (Summable.of_nonneg_of_le (fun j => (cost_pos rate_pos _ j).le)
      (cost_cut a.le b.le c h) (k.add (cost_mono p t.le d)))

end
end Descent
end ConjectureLab.Collatz
