module

public import ConjectureLab.CollatzIncrementCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every normalized minimum eventually exceeds every earlier restored height
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem late_minimum (pn : 0 < n) :
    ∀ᶠ j in atTop, ∀ d, (3:ℝ)^j*n ≤ value d (orbit grow j n) := by
  filter_upwards [late_scaled pn (local_below pn)] with j h d
  have e := h _ _ (low_same (orbit grow j n) d)
  rw [value,le_div_iff₀ (by positivity),mul_comm, mul_comm ((3:ℝ)^j)]
  exact_mod_cast e

/-- The meeting depth may vary arbitrarily with j. -/
theorem compare_height (pn : 0 < n) (i : ℕ) :
    ∀ᶠ j in atTop, ∀ d,
      (3:ℝ)^j * orbit grow i n ≤ 3^i * value d (orbit grow j n) := by
  obtain ⟨D,h⟩ := eventually_atTop.mp (late_minimum (positive pn i))
  filter_upwards [eventually_ge_atTop (i+D)] with j l d
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le
    (show i ≤ j by omega)
  rw [grow_add i r,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h r (by omega) d) (by positivity)

/-- There is a strict increase over the starting height. -/
theorem above_start (pn : 0 < n) :
    ∀ᶠ j in atTop, ∀ d, (3:ℝ)^j * n < value d (orbit grow j n) := by
  filter_upwards [compare_height pn 1] with j h d
  have u : 3 * (n:ℝ) < orbit grow 1 n := by
    exact_mod_cast increases pn 0
  have a := mul_lt_mul_of_pos_left u (show 0 < (3:ℝ)^j by positivity)
  linarith only [a,h d]

end
end ConjectureLab.Collatz.Increments
