module

public import ConjectureLab.CollatzDelayForecast
public import ConjectureLab.CollatzOccupancyGaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform control of the non-parity part of the prediction error
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Occupancy

theorem Clock.before (c : Clock x t d) (l : i < t) :
    1 < orbit shortcut i x := by
  have a := (oddSteps_mono l.le x).trans_eq c.path.2
  rw [← Periods.expand]
  exact c.first.2.2 _ (by omega)

theorem Clock.distinct (c : Clock x t d) (l : i < j) (u : j ≤ t) :
    orbit shortcut i x ≠ orbit shortcut j x := by
  intro eq
  have h := c.before (show i+(t-j) < t by omega)
  rw [shortcut_orbit_add,eq,← shortcut_orbit_add,Nat.add_sub_of_le u,c.path.1] at h
  omega

theorem Clock.simple (c : Clock x t d) :
    Set.InjOn (fun i => orbit shortcut i x) ↑(range t) := by
  intro i hi j hj eq
  rcases lt_trichotomy i j with u|u|u
  · exact (c.distinct u (mem_range.mp hj).le eq).elim
  · exact u
  exact (c.distinct u (mem_range.mp hi).le eq.symm).elim

def ceilingCost := Occupancy.envelope 0 / scale 0

theorem Clock.control (c : Clock x t d) :
    log (residue x t d) ≤ ceilingCost := by
  have p := c.pos
  have b := adjustment (k:=0) c.simple (fun i _ => shortcut_positive p i)
  rw [mul_comm] at b
  apply le_trans _ ((le_div_iff₀ (scale_pos _)).mpr b)
  apply log_le_log (by linarith only [c.lower])
  rw [adjusted,c.path.1,c.path.2,residue]
  have u : (1:ℝ) ≤ x := by exact_mod_cast p
  push_cast
  field_simp
  linarith only [u]

theorem Clock.bracket (c : Clock x t d) (s : ℕ) :
    (skew t d-observed s x)*log 6 ≤ ((t:ℝ)+d-forecast s x)*log (4/3) ∧
    ((t:ℝ)+d-forecast s x)*log (4/3) ≤ (skew t d-observed s x)*log 6+3*ceilingCost := by
  rw [c.error]
  constructor <;> linarith only [c.control,log_nonneg c.lower]

theorem Clock.predict_depth (c : Clock x t d) :
    log x+skew t d*log 2 ≤ (d:ℝ)*log (4/3) ∧
    (d:ℝ)*log (4/3) ≤ log x+skew t d*log 2+ceilingCost := by
  rw [c.skew_time]
  constructor <;> linarith only [c.control,log_nonneg c.lower]

end
end Delays
end ConjectureLab.Collatz
