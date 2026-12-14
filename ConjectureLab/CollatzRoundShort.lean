module

public import ConjectureLab.CollatzRoundPulse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first odd position on a path reaching one
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

open Real Delays Periods InverseMass Savings

variable {x t d k s a b : ℕ}

theorem through_one (c : Clock x t d) :
    (∀ i ≤ t, ¬signal x i) ∧
    errorTerm (t+1) x = errorTerm t x + gap 2 1 ∧
    errorTerm (t+2) x = errorTerm (t+1) x ∧
    errorTerm (t+3) x = errorTerm t x + 2*gap 2 1 := by
  refine ⟨fun i h => quiet c.pos ?_,?_⟩
  · have e : errorTerm i x ≤ errorTerm t x := error_mono c.pos h
    linarith only [e,first_bound c]
  have a : errorTerm 1 1 = gap 2 1 := by
    rw [error_gap,show orbit shortcut 1 1 = 2 by rfl,show oddSteps 1 1 = 1 by rfl,gap,gap]
    norm_num
    ring
  have b : errorTerm 2 1 = gap 2 1 := by
    rw [error_gap,show orbit shortcut 2 1 = 1 by rfl,show oddSteps 2 1 = 1 by rfl]
    norm_num
  have g : errorTerm 3 1 = 2*gap 2 1 := by
    rw [show 3 = 2+1 by rfl,error_step,show orbit shortcut 2 1 = 1 by rfl,b,a,two_mul]
  rw [error_step t 1,error_step t 2,error_step t 3,c.path.1,a,b,g]
  exact ⟨rfl,rfl,rfl⟩

theorem size_of_lap : (287:ℝ)/1000 < gap 2 1 ∧ gap 2 1 < 288/1000 := by
  rw [gap]
  push_cast
  constructor <;> linarith only [log_three_gt_d9,log_three_lt_d9,log_two_gt_d9,log_two_lt_d9]

theorem short_run (c : Clock x t d) :
    ∃ s, Onset x s ∧ (s = t+1 ∨ s = t+3) ∧ orbit shortcut s x = 2 ∧
      log 3 ≤ 2*errorTerm s x ∧ 2*errorTerm s x < log 3 + 2*gap 2 1 := by
  obtain ⟨q,a,b,g⟩ := through_one c
  rcases lt_or_ge (2*errorTerm (t+1) x) (log 3) with h|h
  · have l : log 3 ≤ 2*errorTerm (t+3) x := by
      linarith only [g,size_of_lap.1,error_nonneg c.pos t,log_three_lt_d9]
    have u : 2*errorTerm (t+3) x < log 3+2*gap 2 1 := by linarith only [h,g,a]
    refine ⟨t+3,⟨active c.pos l ?_,?_⟩,Or.inr rfl,?_,l,u⟩
    · linarith only [u,size_of_lap.2,log_three_gt_d9]
    · intro i e
      apply quiet c.pos
      have w : errorTerm i x ≤ errorTerm (t+2) x := error_mono c.pos (by omega)
      linarith only [w,b,h]
    rw [shortcut_orbit_add,c.path.1]
    rfl
  have u : 2*errorTerm (t+1) x < log 3+2*gap 2 1 := by linarith only [a,first_bound c]
  refine ⟨t+1,⟨active c.pos h ?_,fun i e => q i (by omega)⟩,Or.inl rfl,?_,h,u⟩
  · linarith only [u,size_of_lap.2,log_three_gt_d9]
  rw [shortcut_orbit_add,c.path.1]
  rfl

theorem four_later (c : Clock x t d) (w : Onset x s) : ¬signal x (s+4) := by
  obtain ⟨i,h,_,e,l,u⟩ := short_run c
  rw [w.unique h]
  have a : errorTerm 4 2 = 2*gap 2 1 := by
    rw [error_gap,show orbit shortcut 4 2 = 2 by rfl,show oddSteps 4 2 = 2 by rfl,gap,gap]
    push_cast
    ring
  apply silent c.pos <;> rw [error_step,e,a] <;>
    linarith only [l,u,size_of_lap.1,size_of_lap.2,log_three_gt_d9,log_three_lt_d9]

end
end ConjectureLab.Collatz.Rounding
