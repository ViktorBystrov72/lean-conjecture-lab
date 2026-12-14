module

public import ConjectureLab.CollatzQueryAdvance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An endpoint estimate within one of the actual odd count
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Query

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds Joint Delays

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem update_le (p : 0 < x) (j : ℕ) : update x j ≤ jump x j + 1 := by
  have z : 0 < endpoint x j := shortcut_positive p _
  have a : 2*endpoint x j < 3^(advance (endpoint x j)+2) := by
    rw [pow_add]
    have := advance_upper z
    norm_num
    omega
  have b := (endpoint_lower p j).trans (Nat.mul_lt_mul_of_pos_left a
    (by positivity : 0 < 3^j))
  rw [← pow_add,← Nat.add_assoc] at b
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp b)

theorem factor_two (p : 0 < x) (r : errorTerm s x < log 2) :
    2^s*orbit shortcut s x < 2*(x*3^oddSteps s x) := by
  have a := shortcut_positive p s
  rw [errorTerm,Peaks.slope,InverseMass.gain,log_div (by positivity) (by positivity)] at r
  have q : (2:ℝ)^s*orbit shortcut s x < 2*(x*(3:ℝ)^oddSteps s x) := by
    rw [← log_lt_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_mul (by positivity) (by positivity)]
    linarith only [r]
  exact_mod_cast q

theorem jump_le (p : 0 < x) (r : errorTerm (slot x j) x < log 2) :
    jump x j ≤ update x j := by
  have a : 3^j*endpoint x j < 2*3^update x j := by
    apply lt_of_mul_lt_mul_left' (a:=x)
    rw [← mul_assoc,mul_left_comm x 2]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (slot_lower x j)) (factor_two p r)
  have b := advance_lower (show 0 < endpoint x j from shortcut_positive p _)
  have l : 2*3^jump x j < 2*3^(update x j+1) := calc
    _ = 3^j*(2*3^advance (endpoint x j)) := by rw [jump,pow_add,mul_left_comm]
    _ ≤ 3^j*(3*endpoint x j) := Nat.mul_le_mul_left _ b
    _ = 3*(3^j*endpoint x j) := mul_left_comm _ _ _
    _ < 3*(2*3^update x j) := Nat.mul_lt_mul_of_pos_left a (by decide)
    _ = _ := by rw [pow_succ',mul_left_comm]
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
    (lt_of_mul_lt_mul_left' l))

theorem jump_before (c : Clock x t d) (l : j ≤ d) :
    jump x j ≤ update x j ∧ update x j ≤ d := by
  have v := ((slot_strict c.pos).monotone l).trans_eq (slot_time c)
  exact ⟨jump_le c.pos ((error_mono c.pos v).trans_lt ((first_error c).trans_lt log_gap)),
    ((update_mono _ l).trans_eq (clock_fixed c))⟩

theorem jump_escape (p : 0 < x) (e : InjectiveOrbit x) (j : ℕ) :
    jump x j ≤ update x j := by
  have h (i : ℕ) (_ : i < slot x j) := miss_large p (escapes_miss p e) i
  apply jump_le p
  have a := high_error h (Function.Injective.injOn e)
  have l := trivial_gap
  rw [Periods.gap] at l
  push_cast at l
  linarith only [a,l]

end
end Query
end ConjectureLab.Collatz
