module

public import ConjectureLab.CollatzTiltNecessary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bounds on both parity counts for a synchronized interval
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

open Fusion (Run)

variable {D : ℕ}

theorem odd_member (x n : ℕ) : ∃ i < 2^n, 2^n ∣ x+i+1 := by
  have b := Nat.mod_lt x (Nat.two_pow_pos n)
  refine ⟨2^n-1-x%2^n,by omega,x/2^n+1,?_⟩
  rw [mul_add,mul_one]
  have := Nat.mod_add_div x (2^n)
  omega

theorem counts_lower (g : Run t x D) (v : 2^n ≤ D+1) :
    n ≤ oddSteps t x ∧ n ≤ t-oddSteps t x := by
  have a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (v.trans (even_length g))
  refine ⟨?_,a⟩
  obtain ⟨i,p,d⟩ := odd_member x n
  have h := oddSteps_add n (t-n) (x+i)
  rw [Nat.add_sub_of_le (by omega : n ≤ t),← (g i (by omega)).2,oddSteps_run d] at h
  omega

theorem even_bound (g : Run t x D) (v : 2^n ≤ D+1) :
    3^n * (D+1-2^n) + 2^n ≤ 2^n * 2^(t-oddSteps t x) := by
  have w := counts_lower g v
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ t)
  obtain ⟨i,p,d⟩ := odd_member x n
  refine le_trans ?_ (odd_restriction g (by omega : i ≤ D) d)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

theorem lower (g : Run t x D) (v : 2^(n+1) ≤ D+1) :
    n+1 ≤ oddSteps t x ∧ 3^n < 2^(t-oddSteps t x) := by
  refine ⟨(counts_lower g v).1,?_⟩
  rw [pow_succ] at v
  have w := even_bound g (by omega : 2^n ≤ D+1)
  have l := Nat.mul_le_mul_left (3^n) (show 2^n ≤ D+1-2^n by omega)
  rw [mul_comm] at l
  exact Nat.lt_of_mul_lt_mul_left (l.trans_lt
    ((Nat.lt_add_of_pos_right (Nat.two_pow_pos n)).trans_le w))

end
end ConjectureLab.Collatz.Tilt
