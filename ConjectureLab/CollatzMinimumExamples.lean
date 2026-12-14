module

public import ConjectureLab.CollatzMinimumCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A reversal before either trajectory reaches one

The paired images and their strict ordering are checked here.
Their global minimality at depths 212 and 213 is a separate
finite calculation in the accompanying report.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem first_images (d : ℕ) (l : d ≤ 11) : bottom d = 2^(2*d) := by
  have step (i : ℕ) (e : bottom (i+1) = 2^(2*(i+1))) : bottom i = 2^(2*i) := by
    have t := bottom_grow i
    rw [e] at t
    have w := four_bound (bottom_pos i) 1
    have z : bottom i ≤ 2^(2*i) := by
      simpa using (bottom_le (by decide : 0 < (2:ℕ)^0) i).trans_eq (grow_powers 0 i)
    have a : 4 * 2^(2*i) ≤ 4*bottom i := by
      rw [show 4 * 2^(2*i) = 2^(2*(i+1)) by
        rw [show 2*(i+1) = 2 + 2*i by omega,pow_add]; rfl]
      exact t.trans w
    exact z.antisymm (Nat.le_of_mul_le_mul_left a (by decide))
  induction l using Nat.decreasingInduction with
  | self => exact before_switch
  | of_succ i _ ih => exact step i ih

theorem first_change : bottom 12 < grow (bottom 11) := by
  rw [before_switch,after_switch]
  change _ < orbit grow 1 (2^22)
  rw [grow_powers]
  decide +kernel

set_option maxRecDepth 4096 in
theorem earlier_source : orbit grow 212 3542887 = 2^355*7 :=
  image_at 355 212 3542887 7 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem later_source : orbit grow 213 3732423 = 2^352*173 :=
  image_at 352 213 3732423 173 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem later_previous : orbit grow 212 3732423 = 2^345*7381 :=
  image_at 345 212 3732423 7381 (by decide +kernel) (by decide +kernel)

theorem reversal : orbit grow 212 3542887 < orbit grow 212 3732423 ∧
    orbit grow 213 3732423 < orbit grow 213 3542887 := by
  constructor
  · rw [earlier_source,later_previous]
    decide +kernel
  rw [later_source,read_step (d := 212) (t := 355) (y := 7) ⟨earlier_source,by decide⟩]
  decide +kernel

end
end Minima
end ConjectureLab.Collatz
