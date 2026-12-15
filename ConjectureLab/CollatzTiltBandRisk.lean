module

public import ConjectureLab.CollatzTiltSurvival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging a departure from the next common band
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

def origin (a t B : ℕ) := a + (t/2-4*B)

def outside (t B V : ℕ) (a : ℕ) (ξ : ℝ) (P : Row) (z : ℕ) :=
  mark (¬ Inside (origin a t B) V (centre ξ t z) (branch t z P))

variable {P : Row} {ξ : ℝ} {B V J U : ℕ}

theorem Inside.propagate (g : Inside a W ξ P) (b : W+8*B+1 ≤ V)
    (f : ¬ t+8*B ≤ 2*tally true P t z) (l : ¬ t+8*B ≤ 2*tally false P t z)
    (r : ¬ 2^V < residual (centre ξ t z) (branch t z P)) :
    Inside (origin a t B) V (centre ξ t z) (branch t z P) := by
  rw [tally_true] at f
  rw [tally_false] at l
  have := g.lo
  have := g.hi
  refine ⟨?_,?_,rest_nonneg g.start t z,le_of_not_gt r⟩ <;>
    simp only [branch,label,origin] <;> omega

theorem Inside.outside_le (g : Inside a W ξ P) (b : W+8*B+1 ≤ V) (t z : ℕ) :
    outside t B V a ξ P z ≤
      deviates t B true P z + deviates t B false P z + overflow ξ P t V z := by
  rw [outside,deviates,deviates,overflow]
  by_cases f : t+8*B ≤ 2*tally true P t z
  · rw [yes f]
    exact (mark_le _).trans ((le_add_of_nonneg_right (mark_nonneg _)).trans
      (le_add_of_nonneg_right (mark_nonneg _)))
  by_cases l : t+8*B ≤ 2*tally false P t z
  · rw [no f,yes l,zero_add]
    exact (mark_le _).trans (le_add_of_nonneg_right (mark_nonneg _))
  rw [no f,no l,zero_add,zero_add]
  exact mark_mono (fun d => by by_contra r; exact d (g.propagate b f l r))

theorem Ready.band_risk (h : Ready J U W) (g : Inside a W ξ P) (R : Row) :
    512*(W:ℝ)^3 * digits h.bias (duration J U W) R
      (outside (duration J U W) (spread J W) (wider J W) a ξ P) ≤ 3 := by
  have e := (digits h.bias (duration J U W) R).mono (g.outside_le h.widen (duration J U W))
  rw [Mass.plus,Mass.plus] at e
  linarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 512*(W:ℝ)^3),
    h.counts_small R P true,h.counts_small R P false,h.overflow_small g R (duration J U W)]

end
end ConjectureLab.Collatz.Tilt
