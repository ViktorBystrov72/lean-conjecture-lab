module

public import ConjectureLab.CollatzJointHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reading the update from the ternary length of a single endpoint
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def endpoint (x j : ℕ) := orbit shortcut (slot x j) x

theorem upper_factor (p : 0 < x) (r : errorTerm t x < log 3 - log 2) :
    2*(2^t*orbit shortcut t x) < 3*(x*3^oddSteps t x) := by
  have a := shortcut_positive p t
  rw [errorTerm,Peaks.slope,InverseMass.gain,log_div (by positivity) (by positivity)] at r
  have q : (2:ℝ)*(2^t*orbit shortcut t x) < 3*(x*(3:ℝ)^oddSteps t x) := by
    rw [← log_lt_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity)]
    linarith only [r]
  exact_mod_cast q

theorem lower_factor (x t : ℕ) : x*3^oddSteps t x ≤ 2^t*orbit shortcut t x := by
  have b := Peaks.slope_bound (t:=t) (x:=x) rfl
  rw [Peaks.slope,InverseMass.gain,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm,
    mul_comm (orbit shortcut t x:ℝ)] at b
  exact_mod_cast b

theorem endpoint_lower (p : 0 < x) (j : ℕ) :
    3^update x j < 3^j * (2*endpoint x j) := by
  have a : 0 < endpoint x j := shortcut_positive p _
  apply lt_of_mul_lt_mul_left' (a:=x)
  rw [update]
  apply (lower_factor x (slot x j)).trans_lt
  have b := Nat.mul_lt_mul_of_pos_right (slot_upper p j) a
  rw [mul_assoc,mul_assoc x,mul_left_comm 2 x,mul_left_comm 2 (3^j)] at b
  exact b

theorem endpoint_upper (p : 0 < x) (r : errorTerm (slot x j) x < log 3 - log 2) :
    3^j * (2*endpoint x j) < 3^(update x j+1) := by
  apply lt_of_mul_lt_mul_left' (a:=x)
  rw [update,pow_succ',mul_left_comm x 3,← mul_assoc x (3^j),mul_left_comm (x*3^j) 2]
  apply lt_of_le_of_lt _ (upper_factor p r)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (slot_lower x j))

theorem read_count (p : 0 < x) (r : errorTerm (slot x j) x < log 3 - log 2) :
    update x j = j + Nat.log 3 (2*endpoint x j) := by
  have a := endpoint_lower p j
  have b := endpoint_upper p r
  have z : 0 < endpoint x j := shortcut_positive p _
  have q : Nat.log 3 (3^j*(2*endpoint x j)) = update x j :=
    Nat.log_eq_of_pow_le_of_lt_pow a.le b
  rw [← q]
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 3 (by positivity))
  rw [Nat.add_assoc,pow_add]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) _) (by positivity)

theorem read_high (p : 0 < x)
    (h : ∀ i < slot x j, 16384 ≤ orbit shortcut i x)
    (s : Set.InjOn (fun i => orbit shortcut i x) ↑(range (slot x j))) :
    update x j = j + Nat.log 3 (2*endpoint x j) :=
  read_count p (high_error h s)

end
end Joint
end ConjectureLab.Collatz
