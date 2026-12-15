module

public import ConjectureLab.CollatzProfileRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the balance weights of all optimal origins in one component
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

def price (n : ℕ) (c : ℤ) : ℝ := survival (source n c)

theorem price_nonneg (n : ℕ) : 0 ≤ price n := fun _ => (survival_bounds _).1

theorem price_path (p : 0 < n) (c : ℤ) :
    ∀ᶠ i in atTop, (depth n i c : ℤ) = (oddSteps i n:ℤ) + c ∧
      price n c ≤ best (orbit shortcut i n) (depth n i c) * survival (orbit shortcut i n) := by
  filter_upwards [(source_spec p c).late,(odd_tends p).eventually
    (eventually_ge_atTop c.natAbs)] with i h l
  obtain ⟨_,r⟩ := h
  refine ⟨by unfold depth; omega,?_⟩
  rw [price,← gain_balance r.path]
  exact mul_le_mul_of_nonneg_right (gain_le r.path) (survival_bounds _).1

theorem price_sum (u : ¬3 ∣ n) (a : InjectiveOrbit n) (s : Finset ℤ) :
    ∑ c ∈ s, price n c ≤ InverseMass.limit n := by
  have p : 0 < n := by omega
  obtain ⟨i,h⟩ := ((eventually_all_finset s).mpr (fun c _ => price_path p c)).exists
  have f : Set.InjOn (depth n i) ↑s := by
    intro c r e v b
    have l := (h c r).1
    have m := (h e v).1
    omega
  apply le_trans _ (mass_le u a i)
  have m := unit_orbit u i
  have r := (converges m).sum_le_tsum (s.image (depth n i)) (fun d _ => (best_pos _ d).le)
  rw [sum_image f] at r
  apply le_trans _ (mul_le_mul_of_nonneg_right r (survival_bounds _).1)
  rw [sum_mul]
  exact sum_le_sum fun c w => (h c w).2

theorem price_summable (u : ¬3 ∣ n) (a : InjectiveOrbit n) : Summable (price n) :=
  summable_of_sum_le (price_nonneg n) (price_sum u a)

theorem price_bound (u : ¬3 ∣ n) (a : InjectiveOrbit n) :
    ∑' c, price n c ≤ InverseMass.limit n :=
  Real.tsum_le_of_sum_le (price_nonneg n) (price_sum u a)

end
end ConjectureLab.Collatz.Profiles
