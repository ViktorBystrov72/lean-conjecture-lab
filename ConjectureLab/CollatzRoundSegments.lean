module

public import ConjectureLab.CollatzRoundTotal
public import ConjectureLab.CollatzRoundSuffix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging all the inputs except a short terminal segment
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

variable {t x : ℕ}

theorem long_input (p : 16384 ≤ x) (l : 256 ≤ t) :
    debit t x ≤ costAt x + exception x + late t := by
  by_cases a : 3145728 ≤ x
  · rw [costAt,ite_eq_left a,add_right_comm]
    exact debit_bound p t
  rw [debit,vanishing (show x < 3145728 by omega) l,zero_div]
  exact add_nonneg (add_nonneg (costAt_nonneg _) (exception_nonneg _)) (late_nonneg _)

theorem half (l : 256 ≤ t) : 2*late (t+1) = late t := by
  rw [late,late,show t+1-255=t-255+1 by omega,pow_succ]
  ring

theorem all_inputs (h : ∀ i < t, 16384 ≤ orbit shortcut i x) :
    bill t x + 2*late t ≤
      (∑ i ∈ range t, (costAt (orbit shortcut i x)+exception (orbit shortcut i x))) +
        90/16382 := by
  have short {j y : ℕ} (l : j ≤ 256) (g : ∀ i < j, 16384 ≤ orbit shortcut i y) :
      bill j y + 2*late j ≤
        (∑ i ∈ range j, (costAt (orbit shortcut i y)+exception (orbit shortcut i y))) +
          90/16382 := by
    have a : late j ≤ 1/16382 := by
      rw [late]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))
    apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ =>
      add_nonneg (costAt_nonneg _) (exception_nonneg _))
    have c : (j:ℝ) ≤ 256 := by exact_mod_cast l
    linarith only [bill_cap g,min_le_right (relative j y) 2,a,c]
  induction t generalizing x with
  | zero => exact short (by omega) h
  | succ t ih =>
    rcases lt_or_ge t 256 with a|a
    · exact short a h
    have u := ih (x:=shortcut x) (fun i l => h (i+1) (by omega))
    have e := long_input (show 16384 ≤ x from h 0 (by omega)) a
    rw [bill_step,half a,sum_range_succ']
    simp only [orbit]
    linarith only [u,e]

theorem bill_total (h : ∀ i < t, 16384 ≤ orbit shortcut i x)
    (s : Set.InjOn (fun i => orbit shortcut i x) ↑(range t)) :
    bill t x ≤ (∑ z ∈ Periods.vertices x t, costAt z) + 91/16382 := by
  have v := all_inputs h
  rw [sum_add_distrib] at v
  rw [Periods.vertices,sum_image s]
  linarith only [v,late_nonneg t,exception_total x t]

end
end ConjectureLab.Collatz.Rounding
