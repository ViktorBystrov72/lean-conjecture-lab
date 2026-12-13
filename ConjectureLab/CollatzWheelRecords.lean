module

public import ConjectureLab.CollatzWheelArcs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Changing the record parameters

The two columns (19,12) and (27,17) have determinant -1.
In these coordinates a strict upper record for the original
logarithms gives a strict upper record for the rotation angle.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {p u n w h b : ℕ}

def excess (n w : ℕ) : ℝ := w-n*angle

structure Schedule (n w : ℕ) : Prop where
  pos : 0 < n
  above : 0 < excess n w
  small : excess n w < 1
  best : ∀ h < n, ∀ b ≤ w, 0 < excess h b → excess n w < excess h b

theorem drift_change (n w : ℕ) :
    Separation.drift (19*n+27*w) (↑(12*n+17*w : ℕ)) = excess n w * width := by
  unfold Separation.drift excess
  push_cast
  have z : (19+27*angle)*width = Real.log 3 := mean_identity
  linarith only [congrArg ((n:ℝ) * ·) z,congrArg ((n:ℝ) * ·) two_log,
    congrArg ((w:ℝ) * ·) two_log]

theorem drift_size (r : Record p u) (lp : 27 < p) :
    0 < Separation.drift p u ∧ Separation.drift p u < width := by
  have e : Separation.drift 27 17 = width := by rw [two_log]; norm_num [Separation.drift]
  exact ⟨above_iff.mpr r.gap,e ▸ compare_iff.mpr (r.best 27 lp 17 (by decide))⟩

theorem count_relation (t : p*17+n=27*u) :
    (p:ℝ)*width = n*Real.log 3 + 27*Separation.drift p u := by
  have a := congrArg (Nat.cast : ℕ → ℝ) t
  push_cast at a
  rw [two_log,Separation.drift]
  push_cast
  linarith only [congrArg (· * Real.log 3) a]

theorem parameters (r : Record p u) (lp : 27 < p) (t : p*17+n=27*u) :
    ∃ w, p=19*n+27*w ∧ u=12*n+17*w ∧ Schedule n w := by
  obtain ⟨a,c⟩ := drift_size r lp
  have f := count_relation t
  have pn : 0 < n := by
    by_contra! bad
    rw [Nat.le_zero.mp bad,Nat.cast_zero,zero_mul,zero_add] at f
    have z : (27:ℝ) < p := by exact_mod_cast lp
    linarith only [f,mul_lt_mul_of_pos_right z width_pos,c]
  have big : 19*n < p := by
    have e : (19:ℝ)*n < p := by
      apply lt_of_mul_lt_mul_right _ width_pos.le
      have g := mul_lt_mul_of_pos_right (show 19 < meanTime by linarith only [mean_bounds.1])
        width_pos
      rw [mean_identity] at g
      linarith only [f,a,mul_lt_mul_of_pos_right g (show (0:ℝ) < n by positivity)]
    exact_mod_cast e
  let w := 12*p-19*u
  have e : p=19*n+27*w := by unfold w; omega
  have g : u=12*n+17*w := by unfold w; omega
  have d : Separation.drift p u = excess n w*width := by
    simpa only [← e,← g] using drift_change n w
  rw [d] at a c
  refine ⟨w,e,g,pn,pos_of_mul_pos_left a width_pos.le,
    (mul_lt_iff_lt_one_left width_pos).mp c,?_⟩
  intro h lt b le lo
  have q : 0 < Separation.drift (19*h+27*b) (↑(12*h+17*b : ℕ)) := by
    rw [drift_change]; exact mul_pos lo width_pos
  have z := compare_iff.mpr (r.best _ (show 19*h+27*b < p by omega) _ (above_iff.mp q))
  rw [d,drift_change] at z
  exact lt_of_mul_lt_mul_right z width_pos.le

end
end RecordWheel
end ConjectureLab.Collatz
