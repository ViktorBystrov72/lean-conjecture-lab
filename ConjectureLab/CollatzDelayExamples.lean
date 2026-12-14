module

public import ConjectureLab.CollatzDelayPositions
public import ConjectureLab.CollatzDelayDeadline
public import ConjectureLab.CollatzDelayRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Three exact clocks and a certified forecast interval
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem from_four (p : 0 < x) (q : Path t d x 4) : Clock x (t+2) d := by
  obtain ⟨w,a,b⟩ := Positions.of_path q
  apply (clock_iff_sum p).mpr
  exact ⟨w,by rwa [Nat.add_sub_cancel],by rwa [pow_add]⟩

set_option maxRecDepth 4096 in
theorem twenty_seven : Clock 27 70 41 := by
  apply from_four (t:=68) (by decide)
  unfold Partners.Path
  decide +kernel

set_option maxRecDepth 4096 in
theorem cutoff_sharp : Clock 6171 165 96 := by
  apply from_four (t:=163) (by decide)
  unfold Partners.Path
  decide +kernel

set_option maxRecDepth 4096 in
theorem long_example : Clock 1723519 349 207 := by
  apply from_four (t:=347) (by decide)
  unfold Partners.Path
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem early_counts : ∀ i : Fin 279,
    147*(i.val+13) ≤ 233*oddSteps i.val 1723519+3045 := by decide +kernel

set_option maxRecDepth 4096 in
theorem first_alarm : Alarm 279 1723519 := by
  constructor
  · unfold Cross
    decide +kernel
  intro i l e
  have a : 147*(i+13) ≤ 233*oddSteps i 1723519+3045 := early_counts ⟨i,l⟩
  have b := Nat.pow_le_pow_right (n:=2) (by decide) a
  rw [pow_add] at b
  exact e.not_ge (b.trans (Nat.mul_le_mul_left _ (by decide +kernel : 2^3045 ≤ 1723519^147)))

set_option maxRecDepth 4096 in
theorem interval_example : ∃ D, Arrival 1723519 D ∧ 450 ≤ D ∧ D ≤ 711 := by
  obtain ⟨D,a,l,h⟩ := first_alarm.interval (by decide)
  rw [show oddSteps 279 1723519=171 by decide +kernel] at l h
  exact ⟨D,a,by omega,by omega⟩

end
end Delays
end ConjectureLab.Collatz
