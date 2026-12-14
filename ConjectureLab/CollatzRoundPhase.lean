module

public import ConjectureLab.CollatzRoundLater
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact ternary positions under a bounded logarithmic shift
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

open Real Delays Periods InverseMass Savings

variable {x t d k s a b : ℕ}
variable {j m : ℕ}

theorem position (p : 0 < a) (q : 0 < b)
    (l : m*log 3 ≤ 2*(log b + t*log 2 - log a))
    (h : 2*(log b + t*log 2 - log a) < (m+1)*log 3) :
    index a t b = m := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [Nat.le_div_iff_mul_le (by positivity)]
    have u : (3:ℝ)^m*(a:ℝ)^2 ≤ (2^t*(b:ℝ))^2 := by
      rw [← log_le_log_iff (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
        log_mul (by positivity) (by positivity),log_pow]
      push_cast
      linarith only [l]
    exact_mod_cast u
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have u : (2^t*(b:ℝ))^2 < 3^(m+1)*(a:ℝ)^2 := by
    rw [← log_lt_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
      log_mul (by positivity) (by positivity),log_pow]
    push_cast
    linarith only [h]
  exact_mod_cast u

def reading (x t : ℕ) := index x t (orbit shortcut t x)

theorem phase (p : 0 < x) (l : j*log 3 ≤ 2*errorTerm t x)
    (h : 2*errorTerm t x < (j+1)*log 3) :
    reading x t = 2*oddSteps t x + j := by
  rw [error_gap,gap] at l h
  apply position p (shortcut_positive p _)
  · push_cast
    linarith only [l]
  push_cast
  linarith only [h]

theorem below (p : 0 < x) (h : 2*errorTerm t x < log 3) :
    reading x t = 2*oddSteps t x :=
  (phase (j:=0) p (by simpa using error_nonneg p t) (by simpa using h)).trans (Nat.add_zero _)

/-- The parity of the leading position can be computed without the odd count. -/
def signal (x t : ℕ) := reading x t % 2 = 1

theorem quiet (p : 0 < x) (h : 2*errorTerm t x < log 3) : ¬signal x t := by
  rw [signal,below p h]
  omega

theorem active (p : 0 < x) (l : log 3 ≤ 2*errorTerm t x)
    (h : 2*errorTerm t x < 2*log 3) : signal x t := by
  have e := phase (j:=1) p (by simpa using l) (by norm_num; linarith only [h])
  rw [signal,e]
  omega

theorem silent (p : 0 < x) (l : 2*log 3 ≤ 2*errorTerm t x)
    (h : 2*errorTerm t x < 3*log 3) : ¬signal x t := by
  have e := phase (j:=2) p (by simpa using l) (by norm_num; linarith only [h])
  rw [signal,e]
  omega

end
end ConjectureLab.Collatz.Rounding
