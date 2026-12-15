module

public import ConjectureLab.CollatzLinearSyncReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit sufficient precision for the linear schedule
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

set_option exponentiation.threshold 1024

theorem fourth (l : 768 ≤ k) : (k+1+4)^4 ≤ 2*(k+4)^4 := by
  have e := Nat.pow_le_pow_left (by omega : 10*(k+1+4) ≤ 11*(k+4)) 4
  rw [mul_pow,mul_pow] at e
  omega

theorem enough (l : 768 ≤ k) : (2^400*10^92)*(k+4)^4 ≤ 2^k := by
  induction k,l using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    apply (Nat.mul_le_mul_left (2^400*10^92) (fourth h)).trans
    rw [mul_left_comm,pow_succ' 2 k]
    exact Nat.mul_le_mul_left 2 ih

theorem available (p : 2^768 ≤ n) :
    (2^200*(10^42*width n^2))^2 ≤ n := by
  have e : n ≠ 0 := by omega
  have l := enough ((Nat.le_log2 e).mpr p)
  calc
    _ = 2^400*10^92*(n.log2+4)^4 := by unfold width Route.readout; ring
    _ ≤ n := l.trans (Nat.log2_self_le e)

theorem ready (p : 2^768 ≤ n) : 1024 ≤ n ∧ width n ≤ n := by
  have a := (wide n).1
  have e : width n ≤ 2^200*(10^42*width n^2) := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (width n)
    omega
  exact ⟨by omega,e.trans ((Nat.le_self_pow (by decide) _).trans (available p))⟩

end
end ConjectureLab.Collatz.LinearSync
