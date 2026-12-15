module

public import ConjectureLab.CollatzLinearSyncIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing a logarithmic bound for the waiting times
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

def width (n : ℕ) := 100*Route.readout n

def horizon (n : ℕ) := 10^22*n

theorem wide (n : ℕ) : 1 ≤ width n ∧ n < 2^width n := by
  have := Route.readout_min n
  unfold width
  exact ⟨by omega,(Route.readout_pow n).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem limits (n : ℕ) : Limits (horizon n) (width n) := by
  refine ⟨(wide n).1,?_⟩
  intro j l
  have g : j < 2^(100+Route.readout n) := by
    rw [pow_add]
    unfold horizon at l
    have := Route.readout_pow n
    omega
  have b : Nat.log 2 j ≤ 100+Route.readout n := by
    rcases Nat.eq_zero_or_pos j with r|r
    · simp [r]
    exact le_of_not_gt fun u => g.not_ge ((Nat.pow_le_pow_right (by decide) u.le).trans
      (Nat.pow_log_le_self 2 r.ne'))
  have := bits_log j
  have := Route.readout_min n
  rw [lag]
  exact_mod_cast (show Fusion.delay j ≤ width n by unfold width Fusion.delay; split <;> omega)

def Small (n J m : ℕ) : Prop := 10^42*J^2*m ≤ n

theorem Small.mono (h : Small n J m) (e : k ≤ m) : Small n J k :=
  (Nat.mul_le_mul_left _ e).trans h

theorem Small.bounds (h : Small n J m) (a : 1 ≤ J) :
    m ≤ n ∧ duration J*m ≤ n ∧ allowance J*m ≤ n ∧ 10^25*bill J*m ≤ n := by
  have g : m ≤ J*m := Nat.le_mul_of_pos_left _ a
  have e : J*m ≤ J^2*m := Nat.mul_le_mul_right m (Nat.le_self_pow (by decide) _)
  unfold Small at h
  unfold duration allowance bill
  rw [mul_assoc] at h
  rw [add_mul,mul_assoc,mul_assoc,mul_assoc (17:ℕ),mul_assoc (10^12:ℕ)]
  rw [show 10^25*(10^16*J^2)*m = 10^41*(J^2*m) by ring]
  omega

end
end ConjectureLab.Collatz.LinearSync
