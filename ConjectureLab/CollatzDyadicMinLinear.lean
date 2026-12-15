module

public import ConjectureLab.CollatzDyadicMinUniformCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp exponent for uniform denominators grows linearly
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

theorem read_one (d : ℕ) : Read d 1 (2*d) 1 := by
  refine ⟨?_,by decide⟩
  simpa only [pow_zero,zero_add,mul_one] using grow_powers 0 d

theorem one_optimal (d : ℕ) : Optimal d (2*d) 1 1 := by
  rw [optimal_iff (by decide) (read_one d)]
  exact bottom_no_drop.mp (by simpa using power_bottom 0) d

theorem one_clock (h : 0 < d) : clock d 1 = 2*d := by
  have e := clock_eq h (one_optimal d)
  rwa [Nat.mod_eq_of_lt (Nat.one_lt_pow h.ne' (by decide))] at e

theorem linear_lower (h : 0 < d) : 2*d ≤ precision d + Savings.cost d 1 := by
  have p : 1 ∈ units d :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.one_lt_pow h.ne' (by decide)),by decide⟩
  have e : clock d 1 - Savings.cost d 1 ≤ precision d :=
    le_sup (f := fun v => clock d v - Savings.cost d v) p
  rw [one_clock h] at e
  omega

theorem linear : ∀ᶠ d in atTop, d ≤ 210*precision d ∧ precision d ≤ 3*d := by
  obtain ⟨D,h,w⟩ := Savings.coverage
  filter_upwards [eventually_ge_atTop D] with d l
  have p := h.trans_le l
  have a := linear_lower p
  have b := cost_bound d (show ¬3 ∣ 1 by decide)
  have := w d l
  exact ⟨by omega,precision_le p⟩

end
end ConjectureLab.Collatz.DyadicMin
