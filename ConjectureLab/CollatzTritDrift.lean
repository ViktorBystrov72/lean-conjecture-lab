module

public import ConjectureLab.CollatzTritWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrepancy of the sequence of leading digits
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Real Periods Joint Savings InverseMass ResidueBounds

def phaseOf (x : ℕ) : ℝ := log x - Nat.log 3 x * log 3

def drift (t x : ℕ) : ℝ := t*log 2 + count t x*log 3 - t*log 3

theorem phase_bounds (p : 0 < x) : 0 ≤ phaseOf x ∧ phaseOf x < log 3 := by
  obtain ⟨a,b⟩ := place_bounds p
  unfold phaseOf
  have l := log_le_log (by positivity : (0:ℝ) < 3^Nat.log 3 x)
    (show (3:ℝ)^Nat.log 3 x ≤ x by exact_mod_cast a)
  have u := log_lt_log (by positivity : (0:ℝ) < x)
    (show (x:ℝ) < 3*3^Nat.log 3 x by exact_mod_cast b)
  rw [log_pow] at l
  rw [log_mul (by positivity) (by positivity),log_pow] at u
  constructor <;> linarith only [l,u]

theorem drift_eq (p : 0 < x) (t : ℕ) :
    drift t x = errorTerm t x + phaseOf x - phaseOf (orbit shortcut t x) := by
  have e := congrArg (fun a : ℕ => (a:ℝ)*log 3) (count_identity p t)
  push_cast at e
  rw [drift,error_gap,gap,phaseOf,phaseOf]
  linarith only [e]

theorem drift_bounds (p : 0 < x) (t : ℕ) :
    errorTerm t x - log 3 < drift t x ∧ drift t x < errorTerm t x + log 3 := by
  obtain ⟨l,r⟩ := phase_bounds p
  obtain ⟨v,w⟩ := phase_bounds (shortcut_positive p t)
  rw [drift_eq p]
  constructor <;> linarith only [l,r,v,w]

theorem drift_add (s t x : ℕ) : drift (s+t) x = drift s x + drift t (orbit shortcut s x) := by
  have e : count (s+t) x = count s x + count t (orbit shortcut s x) := by
    simp only [count,sum_range_add,shortcut_orbit_add]
  rw [drift,drift,drift,e]
  push_cast
  ring

theorem positive_loop (p : 0 < x) (l : 0 < k) (h : orbit shortcut k x = x) :
    0 < drift k x := by
  have u := log_lt_log (by positivity : (0:ℝ) < 3^oddSteps k x)
    (show (3:ℝ)^oddSteps k x < 2^k by exact_mod_cast cycle_strict_slope p l h)
  rw [log_pow,log_pow] at u
  rw [drift_eq p,error_gap,gap,h]
  linarith only [u]

theorem repeat_laps (h : orbit shortcut k x = x) (n : ℕ) :
    drift (k*n) x = n * drift k x := by
  induction n with
  | zero => simp [drift,count]
  | succ n ih =>
    rw [Nat.mul_succ,add_comm,drift_add,h,ih,Nat.cast_succ]
    ring

theorem unbounded (p : 0 < x) (r : ¬InjectiveOrbit x) (B : ℝ) : ∃ t, B < drift t x := by
  obtain ⟨i,k,l,h⟩ := (repeated_iff_cycle x).mp r
  have v := positive_loop (shortcut_positive p i) l h
  obtain ⟨n,u⟩ := exists_nat_gt ((B-drift i x)/drift k (orbit shortcut i x))
  refine ⟨i+k*n,?_⟩
  rw [drift_add,repeat_laps h]
  linarith only [(div_lt_iff₀ v).mp u]

end
end ConjectureLab.Collatz.LeadTrit
