module

public import ConjectureLab.CollatzRoundGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite comparison bounds all subsequent inverse steps
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

theorem grid_bound {p : ℕ → ℕ} (c : check p 1728 = true) (n : ℕ)
    {i : ℕ} (l : i < 1728) {r : ℝ} (h : 2 ≤ r) (a : (node i : ℝ) ≤ 216*r) :
    1000000*budget n r ≤ (p i : ℝ) := by
  induction n generalizing i r with
  | zero => rw [budget_zero,mul_zero]; positivity
  | succ n ih =>
    have v := checked c l
    rw [valid,decide_eq_true_eq] at v
    obtain ⟨u,g,b,s⟩ := v
    have o := ih g (back_floor r) (child_bound b a)
    have e : 1000000*budget n (2*r) ≤ (up p i : ℝ) := by
      rw [up]
      split
      · rename_i k
        apply ih k (by linarith only [h])
        rw [u,Nat.cast_mul,Nat.cast_ofNat]
        linarith only [a]
      exact (mul_le_mul_of_nonneg_left (budget_cap (by linarith only [h]) n)
        (by norm_num : (0:ℝ) ≤ 1000000)).trans (top_bound i h a)
    have z : 648*((up p i : ℝ)+p (child i)) + 1000000*(↑(1512-2*node i : ℕ) : ℝ) ≤
        1296*(p i : ℝ) := by exact_mod_cast s
    linarith only [budget_succ n r,e,o,z,charge_bound a]

theorem initial_bound {p : ℕ → ℕ} (h : check p 1728 = true)
    (c : p 0 ≤ 2910000) (n : ℕ) : budget n 2 ≤ 291/100 := by
  have b := grid_bound h n (i:=0) (by decide) le_rfl (by norm_num [node])
  have a : (p 0 : ℝ) ≤ 2910000 := by exact_mod_cast c
  linarith only [b,a]

end
end ConjectureLab.Collatz.Rounding
