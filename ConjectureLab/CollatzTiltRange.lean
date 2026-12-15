module

public import ConjectureLab.CollatzTiltSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit near-linear family of synchronization times
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

open Fusion (Run)

theorem room_for_time (p : 1000 ≤ j) (q : n ≤ j^(j^2)) :
    time n j < 2^(j^4-2) := by
  have g : 0 < j := by omega
  have c : j*(j^2+17*j) + 2 < j^4 := by
    linarith only [Nat.mul_le_mul_right (j^3) p,Nat.mul_le_mul_right (j^2) p,
      Nat.mul_le_mul_right j p,p]
  refine (Nat.mul_le_mul_right _ q).trans_lt ?_
  rw [← pow_add]
  have b := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := j)).le (j^2+17*j)
  rw [← pow_mul] at b
  exact b.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

set_option exponentiation.threshold 512 in
theorem scaled_run {D : ℕ} (a : 2^500 ≤ j) (w : j^(10*j) ≤ n) (q : n ≤ j^(j^2))
    (u : b ≤ n) (l : r < 2^b) (v : D+1 ≤ 2^n) :
    ∃ y < 2^time n j, y%2^b = r ∧ Run (time n j) y D := by
  have c : 2580000 ≤ j := le_trans (by decide) a
  have p : 0 < j := by omega
  have g : 1000 ≤ j := by omega
  have h : 0 < n := (pow_pos p _).trans_le w
  have z : (j^j)^10 ≤ j*n := by
    rw [← pow_mul,mul_comm j 10]
    exact w.trans (Nat.le_mul_of_pos_left _ p)
  have e : j*n ≤ (j^j)^(j+1) := by
    rw [pow_succ,mul_comm j n,← pow_mul,← sq]
    exact Nat.mul_le_mul q (Nat.le_self_pow p.ne' _)
  have b' := schedule g n
  exact timed h u l v (Nat.mul_le_mul_right _ c)
    (a.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _))
    (Nat.pow_le_pow_right p (by omega : 4 ≤ j)) z e
    (b'.1.trans_lt (room_for_time g q)) b'.2

end
end ConjectureLab.Collatz.Tilt
