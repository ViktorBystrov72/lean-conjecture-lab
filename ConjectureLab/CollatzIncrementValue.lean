module

public import ConjectureLab.CollatzDyadicMinCopies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The least dyadic partner, as a real number
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


/-- The least normalized source at a fixed odd depth. -/
def value (d n : ℕ) : ℝ := low d n / (2:ℝ)^(3*d)

theorem value_pos (pn : 0 < n) (d : ℕ) : 0 < value d n :=
  div_pos (by exact_mod_cast low_pos pn d) (by positivity)

theorem value_upper (d n : ℕ) : value d n ≤ n := by
  rw [value,div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast (show low d n ≤ 2^(3*d)*n from left_self _ _)

theorem unchanged : value d n = n ↔ ¬Drop d n := by
  rw [← (value_upper d n).ge_iff_eq,value,le_div_iff₀ (by positivity),mul_comm,Drop,not_lt]
  exact_mod_cast Iff.rfl

theorem value_steps (pn : 0 < n) : Antitone (fun d => value d n) := by
  apply antitone_nat_of_succ_le
  intro d
  rw [value,value,mul_add,add_comm (3*d),pow_add,div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast DyadicMin.monotone pn d

theorem value_scale (pn : 0 < n) (d i : ℕ) : value d (2^i*n) = 2^i*value d n := by
  simp only [value,low_scale pn,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_assoc]

theorem value_compares (pn : 0 < n) (e : orbit grow d y = 2^k*orbit grow d n) :
    2^k * value d n ≤ y := by
  rw [value,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (y:ℝ)]
  exact_mod_cast low_le pn e

theorem value_stable (pn : 0 < n) :
    ∃ D, ∀ d ≥ D, value d n = value D n := by
  obtain ⟨D,h⟩ := (attain pn).exists
  refine ⟨D,fun d l => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [value,value,h.fixed pn,mul_add,pow_add]
  push_cast
  field_simp

end
end ConjectureLab.Collatz.Increments
