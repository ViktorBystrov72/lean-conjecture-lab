module

public import ConjectureLab.CollatzDelaySpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Forecasting with the observed imbalance and isolating the exact error
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- Twice the odd count minus the number of shortcuts. The subtraction is signed. -/
def skew (t d : ℕ) : ℝ := 2*d-(t:ℝ)

def observed (s x : ℕ) := skew s (oddSteps s x)

def residue (x t d : ℕ) : ℝ := 2^t / (x * (3:ℝ)^d)

/-- Raw forecast, before replacing the answer by a known earlier hit. -/
def forecast (s x : ℕ) := (3*log x+observed s x*log 6)/log (4/3)

theorem base_pos : 0 < log (4/3) := log_pos (by norm_num)

theorem base_log : log (4/3) = 2*log 2-log 3 := by
  rw [log_div (by norm_num) (by norm_num),show (4:ℝ)=2*2 by norm_num,
    log_mul (by norm_num) (by norm_num)]
  ring

theorem six_log : log 6 = log 2+log 3 := by
  rw [show (6:ℝ)=2*3 by norm_num, log_mul (by norm_num) (by norm_num)]

theorem residue_log (p : 0 < x) (t d : ℕ) :
    log (residue x t d) = t*log 2-d*log 3-log x := by
  unfold residue
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  ring

theorem Clock.lower (c : Clock x t d) : 1 ≤ residue x t d := by
  have p := c.pos
  have a := grow_lower x d
  rw [c.hit,mul_comm] at a
  exact (one_le_div (by positivity)).mpr (by exact_mod_cast a)

theorem forecast_mul (s x : ℕ) :
    forecast s x * log (4/3) = 3*log x+observed s x*log 6 :=
  div_mul_cancel₀ _ base_pos.ne'

theorem Clock.error (c : Clock x t d) (s : ℕ) :
    ((t:ℝ)+d-forecast s x)*log (4/3) =
      (skew t d-observed s x)*log 6+3*log (residue x t d) := by
  rw [sub_mul,forecast_mul,residue_log c.pos,base_log,six_log,skew]
  ring

theorem Clock.skew_time (c : Clock x t d) :
    (d:ℝ)*log (4/3) = log x+skew t d*log 2+log (residue x t d) := by
  rw [residue_log c.pos,base_log,skew]
  ring

theorem Clock.odd_time (c : Clock x t d) :
    ((t:ℝ)+d)*log 2 = log x+d*log 6+log (residue x t d) := by
  rw [residue_log c.pos,six_log]
  ring

end
end Delays
end ConjectureLab.Collatz
