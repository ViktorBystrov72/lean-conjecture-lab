module

public import ConjectureLab.CollatzQueryCountError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An explicit choice of the truncation order

Up to 3^(m choose 2) steps, a ratio of at most 1/(16*3^m) makes
the last residual small. All earlier terms decrease geometrically.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

variable {k d m y : ℕ} {r : ℝ}

theorem triangular (m : ℕ) :
    (3:ℝ)^(m.choose 2) * budget m = (8*3^m)^m := by
  induction m with
  | zero => simp [budget]
  | succ m ih =>
    rw [Nat.choose_succ_succ' m 1,Nat.choose_one_right,pow_add,budget]
    calc
      _ = 3^m * (3^(m.choose 2)*budget m) * (8*3^(m+1)) := by ring
      _ = _ := by
        rw [ih,← mul_pow,show (3:ℝ)*(8*3^m)=8*3^(m+1) by ring,← pow_succ]

theorem mass_bound_aux (a : 0 ≤ r) (b : 16*3^(m+1)*r ≤ 1) :
    mass (m+1) r + budget (m+1)*r^(m+1) ≤ 48*r := by
  induction m with
  | zero => rw [mass_next,mass_zero,budget,budget]; norm_num; linarith
  | succ m ih =>
    have c : 16*3^(m+1)*r ≤ 1 := by
      rw [pow_succ (3:ℝ) (m+1)] at b
      linarith only [b]
    have v := mul_le_mul_of_nonneg_right b
      (mul_nonneg (budget_pos (m+1)).le (pow_nonneg a (m+1)))
    rw [mass_next (m+1),show budget (m+2) = 8*3^(m+2)*budget (m+1) from rfl,
      pow_succ r (m+1)]
    linarith only [v,ih c]

theorem mass_bound (a : 0 ≤ r) (b : 16*3^m*r ≤ 1) : mass m r ≤ 48*r := by
  cases m with
  | zero => rw [mass_zero]; positivity
  | succ m =>
    exact (le_add_of_nonneg_right (mul_nonneg (budget_pos _).le
      (pow_nonneg a _))).trans (mass_bound_aux a b)

theorem budget_bound (a : 0 ≤ r) (b : 16*3^m*r ≤ 1) (t : k ≤ 3^(m.choose 2)) :
    k*budget m*r^m ≤ 1 := by
  have z := budget_pos m
  have l : (k:ℝ) ≤ 3^(m.choose 2) := by exact_mod_cast t
  calc
    _ ≤ 3^(m.choose 2)*budget m*r^m := by gcongr
    _ = (8*3^m*r)^m := by rw [triangular,← mul_pow]
    _ ≤ 1 := pow_le_one₀ (by positivity) (by linarith only [b])

theorem envelope (a : 0 ≤ r) (b : 16*3^m*r ≤ 1) (t : k ≤ 3^(m.choose 2)) :
    errorBound k m r ≤ 200*r := by
  have c := mul_le_mul_of_nonneg_right (budget_bound a b t) a
  rw [errorBound,pow_succ]
  linarith only [mass_bound a b,c]

/-- A uniform, finite relative bound. No convergence hypothesis on
forward trajectories is used. -/
theorem uniform (h : Ratio k d r) (s : 200*r ≤ 1)
    (b : 16*3^m*r ≤ 1) (t : k ≤ 3^(m.choose 2)) (p : 0 < d) (u : ¬3 ∣ y) :
    |relative k d y - 1| ≤ 204*r := by
  have a := envelope h.nonneg b t
  exact (count_error h (a.trans s) p u).trans (by linarith only [a])

end
end ConjectureLab.Collatz.Census
