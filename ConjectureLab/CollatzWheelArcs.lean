module

public import ConjectureLab.CollatzWheelCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An integer count on any arc between visits

Use only the potential identity and a bound on the right endpoints.
Neither a shortest return nor a choice of the next branch is needed.
The segment includes its first visit and excludes its last.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {x y t d h b : ℕ}

structure Arc (x y t d h : ℕ) : Prop where
  first : Visit x
  last : Visit y
  lo : 297 ≤ x
  hi : 297 ≤ y
  tally : potential ref 27 y + t*17 + h = potential ref 27 x + 27*d
  growth : 3^d*(x+1) ≤ 2^t*(y+1)

def gainLog (x y t d : ℕ) : ℝ :=
  (Separation.drift t d + Real.log ((y:ℝ)+1) - Real.log ((x:ℝ)+1)) / width

theorem Arc.nonneg (s : Arc x y t d h) : 0 ≤ gainLog x y t d := by
  have a : (3:ℝ)^d*(x+1) ≤ 2^t*(y+1) := by exact_mod_cast s.growth
  have e := Real.log_le_log (by positivity) a
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at e
  unfold gainLog Separation.drift
  push_cast
  exact div_nonneg (by linarith only [e]) width_pos.le

theorem phase_residue (m : Visit x) (hi : 297 ≤ x) :
    ∃ k : ℕ, 19*potential ref 27 x = 19*base+19+position x+27*k := by
  obtain ⟨i,a,f⟩ := visit_mark.mp m
  rw [f.value hi,(at_mark f).2,base]
  have e := (scale_table i).2
  exact ⟨19*phase i/27+19*a,by omega⟩

theorem Arc.integral (s : Arc x y t d h) :
    ∃ k : ℤ, (t:ℤ)+position x=19*h+27*k+position y := by
  obtain ⟨j,f⟩ := phase_residue s.first s.lo
  obtain ⟨r,g⟩ := phase_residue s.last s.hi
  have l := s.tally
  exact ⟨(r:ℤ)-j+12*t-19*d,by omega⟩

theorem two_log : width = 27*Real.log 2 - 17*Real.log 3 := by
  rw [width,radix]
  push_cast
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  norm_num

theorem Arc.equation (s : Arc x y t d h) {k : ℤ}
    (e : (t:ℤ)+position x=19*h+27*k+position y) :
    (k:ℝ) + theta y = h*angle + theta x + gainLog x y t d := by
  have a := congrArg (Int.cast : ℤ → ℝ) e
  have l := congrArg (Nat.cast : ℕ → ℝ) s.tally
  push_cast at a l
  have z : (19+27*angle)*width = Real.log 3 := mean_identity
  apply mul_right_cancel₀ width_pos.ne'
  rw [add_mul _ (gainLog ..),gainLog,div_mul_cancel₀ _ width_pos.ne',Separation.drift]
  push_cast
  linarith only [calibrated s.first s.lo,calibrated s.last s.hi,
    congrArg (· * width) a,congrArg (· * Real.log 3) l,
    congrArg ((t:ℝ) * ·) two_log,congrArg ((h:ℝ) * ·) z]

theorem Arc.count (s : Arc x y t d h) :
    ∃ b : ℕ, t+position x=19*h+27*b+position y ∧
      (b:ℝ)+theta y=h*angle+theta x+gainLog x y t d := by
  obtain ⟨k,e⟩ := s.integral
  have q := s.equation e
  have z : 0 ≤ k := by
    by_contra! lt
    have le : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith only [q,le,(bounds s.last).2,(bounds s.first).1,s.nonneg,
      mul_nonneg (Nat.cast_nonneg h) angle_pos.le]
  obtain ⟨b,rfl⟩ := Int.eq_ofNat_of_zero_le z
  exact ⟨b,by omega,by simpa using q⟩

end
end RecordWheel
end ConjectureLab.Collatz
