module

public import ConjectureLab.CollatzCurveReturns
public import ConjectureLab.CollatzSeparationSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Coprimality and logarithmic gaps at one-sided records

Compare fractions with positive gap p log 2 - u log 3.
The numerator is maximal at its denominator, and a common
divisor would yield a shorter candidate with a smaller gap.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordSteps

noncomputable section

open Periods Filter
open Markers (Record Near)

variable {p u q v r w n m j i k l x y : ℕ}

theorem positive : 0 < gap p u ↔ 3^u < 2^p := by
  simpa only [Separation.drift,Int.cast_natCast,gap] using
    (Separation.above_iff (p:=p) (u:=u))

theorem smaller : gap p u < gap q v ↔ 2^p*3^v < 2^q*3^u := by
  simpa only [Separation.drift,Int.cast_natCast,gap] using
    (Separation.compare_iff (p:=p) (q:=q) (u:=u) (v:=v))

theorem good (h : Record p u) : 0 < gap p u := positive.mpr h.gap

theorem best (h : Record p u) (lt : q < p) (a : 0 < gap q v) :
    gap p u < gap q v := smaller.mpr (h.best q lt v (positive.mp a))

theorem sharp_best (h : Separation.Sharp p u) (lt : q < p) (a : 0 < gap q v) :
    2*gap p u < gap q v := by
  have e : gap (p+p) (u+u) = 2*gap p u := by
    unfold gap
    push_cast
    ring
  rw [← e]
  exact smaller.mpr (h.margin q lt v (positive.mp a))

theorem coprime (h : Record p u) : Nat.Coprime p u := by
  have pp := Nat.zero_lt_of_lt (Markers.binary_longer h.gap)
  have g := good h
  apply Nat.coprime_of_dvd
  rintro d hd ⟨b,rfl⟩ ⟨c,rfl⟩
  have pb := Nat.pos_of_mul_pos_left pp
  have lt : b < d*b := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hd.one_lt pb
  have e : gap (d*b) (d*c) = d * gap b c := by
    unfold gap
    push_cast
    ring
  rw [e] at g
  have r : 0 < gap b c := pos_of_mul_pos_right g (by positivity)
  have z := best h lt r
  rw [e] at z
  exact z.not_ge (le_mul_of_one_le_left r.le (by exact_mod_cast hd.pos))

theorem gap_sub (a : q ≤ p) (b : v ≤ u) :
    gap (p-q) (u-v) = gap p u - gap q v := by
  rw [gap,Nat.cast_sub a,Nat.cast_sub b,gap,gap]
  ring

end
end RecordSteps
end ConjectureLab.Collatz
