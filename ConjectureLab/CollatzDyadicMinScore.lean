module

public import ConjectureLab.CollatzDyadicMinBellman
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A last-gap recurrence for the maximum affine correction
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


/-- The correction in units of the target. -/
def score (d t x y : ℕ) : ℝ := y - 3^d * x / 2^t

theorem score_order :
    score d s w y ≤ score d t x y ↔ 2^s*x ≤ 2^t*w := by
  rw [score,score,sub_le_sub_iff_left,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_assoc,mul_assoc,mul_comm (x:ℝ),mul_comm (w:ℝ),mul_le_mul_iff_right₀ (by positivity)]
  exact_mod_cast Iff.rfl

theorem score_step (e : 3*z+1 = 2^k*y) :
    score (d+1) (t+k) x y = (1+3*score d t x z)/2^k := by
  have h : 3*(z:ℝ)+1 = 2^k*y := by exact_mod_cast e
  rw [score,score,pow_add (2:ℝ) t k,pow_succ' (3:ℝ) d]
  field_simp
  linarith only [congrArg (fun a => a * (2:ℝ)^t) h]

theorem score_shift (d t x y i : ℕ) :
    score d t (2^t*i+x) (3^d*i+y) = score d t x y := by
  simp only [score,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

theorem score_mod (a : Optimal d t x y) :
    score d t x y = score d t (x%2^t) (y%3^d) := by
  have e := score_shift d t (x%2^t) (y%3^d) (x/2^t)
  rwa [Nat.div_add_mod,a.block,Nat.div_add_mod] at e

theorem score_test (o : ¬2 ∣ y) (u : ¬3 ∣ y) :
    Optimal (d+1) t x y ↔ OptionAt d y t x ∧
      ∀ ⦃s w⦄, OptionAt d y s w → score (d+1) s w y ≤ score (d+1) t x y := by
  simp only [bellman o u,score_order]

end
end ConjectureLab.Collatz.DyadicMin
