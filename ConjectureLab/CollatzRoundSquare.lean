module

public import ConjectureLab.CollatzRoundBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extracting odd counts from the leading ternary position of a square
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

open Real Delays Periods InverseMass Savings

variable {x t d k s a b : ℕ}

theorem square_interval (p : 0 < a) (q : 0 < b)
    (l : 0 ≤ log b + gap t d - log a)
    (h : 2*(log b + gap t d - log a) < log 3) :
    (a*3^d)^2 ≤ (2^t*b)^2 ∧ (2^t*b)^2 < 3*(a*3^d)^2 := by
  unfold gap at l h
  have r : ((a:ℝ)*3^d)^2 ≤ (2^t*b)^2 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    push_cast
    linarith only [l]
  have s : ((2:ℝ)^t*b)^2 < 3*(a*3^d)^2 := by
    rw [← log_lt_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    push_cast
    linarith only [h]
  exact_mod_cast And.intro r s

/-- The leading ternary position of the squared, rescaled endpoint ratio. -/
def index (a t b : ℕ) := Nat.log 3 ((2^t*b)^2 / a^2)

theorem read_index (p : 0 < a) (l : (a*3^d)^2 ≤ (2^t*b)^2)
    (h : (2^t*b)^2 < 3*(a*3^d)^2) : index a t b = 2*d := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [Nat.le_div_iff_mul_le (by positivity),Nat.mul_comm 2 d,pow_mul,mul_comm]
    rwa [mul_pow] at l
  rw [Nat.div_lt_iff_lt_mul (by positivity),pow_succ 3,Nat.mul_comm 2 d,pow_mul]
  rw [mul_pow a] at h
  rwa [mul_comm _ 3,mul_assoc,mul_comm _ (a^2)]

theorem prefix_index (p : 0 < x) (e : ∀ i < t, 1 < orbit shortcut i x)
    (s : Set.InjOn (fun i => orbit shortcut i x) ↑(range t)) :
    index x t (orbit shortcut t x) = 2*oddSteps t x := by
  have h := simple_bound p e s
  have l := error_nonneg p t
  rw [error_gap] at h l
  exact (square_interval p (shortcut_positive p t) l h).elim (read_index p)

theorem clock_square (c : Clock x t d) :
    (x*3^d)^2 ≤ (2^t)^2 ∧ (2^t)^2 < 3*(x*3^d)^2 := by
  have h := first_bound c
  have l := error_nonneg c.pos t
  rw [error_gap,c.path.1,c.path.2] at h l
  simpa only [mul_one] using square_interval c.pos (by decide : 0 < 1) l h

theorem clock_index (c : Clock x t d) : index x t 1 = 2*d := by
  have u := prefix_index c.pos (fun _ a => c.before a) c.simple
  rwa [c.path.1,c.path.2] at u

end
end ConjectureLab.Collatz.Rounding
