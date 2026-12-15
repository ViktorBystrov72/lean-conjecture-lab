module

public import ConjectureLab.CollatzProfileShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The largest limiting correction at a fixed signed offset
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {c : ℤ}

theorem mark_path (h : Path t d x z) :
    mark x = 1 - ((z:ℝ) - score d t x z) * survival z := by
  rw [score_gain,sub_sub_cancel,mark,← gain_balance h]
  ring

theorem Source.maximal (h : Source n c x) (g : Aligned n c y) :
    mark y ≤ mark x := by
  have m := h.align.symm.trans g
  rw [neg_add_cancel] at m
  obtain ⟨i,t,e,l⟩ := m
  have a := forward h.odd h.bottom
    (show Path i (oddSteps i x) x (orbit shortcut i x) from ⟨rfl,rfl⟩)
  have r : Path t (oddSteps i x) y (orbit shortcut i x) := ⟨e,by omega⟩
  rw [mark_path r,mark_path a.path]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (score_order.mpr (a.least r)) _) (survival_bounds _).1) _

theorem mark_ge (p : 0 < z) (h : Optimal d t x z) :
    correction d z / (z:ℝ) ≤ mark x := by
  have f : 0 ≤ (z:ℝ) - correction d z := by
    rw [correction_eq h,score_gain,sub_sub_cancel]
    exact mul_nonneg (gain_pos _ _).le (by positivity)
  have g := (survival_bounds z).2
  rw [le_div_iff₀ (by positivity)] at g
  have l : survival z * z ≤ 1 := by linarith only [g,(survival_bounds z).1]
  rw [mark_eq h,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left l f]

theorem portion_le_profile (p : 0 < n) (i d : ℕ) :
    portion d (orbit shortcut i n) ≤ profile n ((d:ℤ) - oddSteps i n) := by
  by_cases u : 3 ∣ orbit shortcut i n
  · rw [portion,ite_eq_left u]
    exact (profile_pos _ _).le
  rw [portion_eq d u]
  rcases Nat.eq_zero_or_pos d with rfl|l
  · rw [correction,ite_eq_left rfl,zero_div]
    exact (profile_pos _ _).le
  obtain ⟨x,a⟩ := opt_at l u
  exact (mark_ge (shortcut_positive p i) a).trans ((source_spec p _).maximal
    ⟨i,_,a.path.1,by rw [a.path.2]; omega⟩)

end
end ConjectureLab.Collatz.Profiles
