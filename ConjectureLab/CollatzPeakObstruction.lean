module

public import ConjectureLab.CollatzPeakCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Failure at the next depth for the modified rule

For the cycle of length 27 and odd count 17 in the modified map,
no single source entering it within 20 steps realizes both maxima.
The original shortcut map still has its usual odd increment one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

variable {a b c d e f i j k n p q s t u v w x y z : ℕ}

open Finset

def BestFromPool (x y : ℕ) : Prop :=
  ∃ t, orbit modified t x = y ∧ ∀ z i, InPool z → orbit modified i z = y →
    3^countOdd i z * 2^t ≤ 3^countOdd t x * 2^i

theorem base_in : InPool base := ⟨20,by decide,rfl⟩

theorem side_in : InPool side := ⟨1,by decide,modified_side.2.1⟩

theorem base_best : BestFromPool base base := by
  exact ⟨0,rfl,fun z i a e => by simpa [countOdd] using all_returns a e⟩

theorem unique_base (a : InPool x) (h : BestFromPool x base) : x = base := by
  obtain ⟨t,e,b⟩ := h
  have f := b base 0 base_in rfl
  simp only [countOdd,pow_zero,one_mul,mul_one] at f
  obtain ⟨rfl,_⟩ := Midpoints.powers_eq (f.antisymm (all_returns a e))
  exact e

theorem to_successor (e : orbit modified t base = modified base) :
    2*3^countOdd t base ≤ 3*2^t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t < 27
    · have c : ∀ i ∈ range 27, orbit modified i base = modified base → i = 1 := by
        decide +kernel
      obtain rfl := c _ (mem_range.mpr h) e
      decide +kernel
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [modified_add,modified_lap.1] at e
    rw [count_add,modified_lap.1,modified_lap.2.1,pow_add,pow_add,
      mul_left_comm 2,mul_left_comm 3 (2^27)]
    exact Nat.mul_le_mul (by decide : 3^17 ≤ 2^27) (ih i (by omega) e)

theorem no_common_modified :
    ¬∃ x, InPool x ∧ BestFromPool x base ∧ BestFromPool x (modified base) := by
  rintro ⟨x,a,b,h⟩
  obtain rfl := unique_base a b
  obtain ⟨t,e,m⟩ := h
  have f := m side 20 side_in modified_side.2.1
  rw [modified_side.2.2.1] at f
  have d := Nat.mul_le_mul_right (2^20) (to_successor e)
  have g := Nat.mul_lt_mul_of_pos_right (by decide : 3*2^20 < 2*3^13) (Nat.two_pow_pos t)
  linarith only [f,d,g]

end
end Peaks
end ConjectureLab.Collatz
