module

public import ConjectureLab.CollatzWheelRecords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The order of two visits at a record

A proper arc uses at most the total drift of the circuit. Any
positive error at a smaller number of visits exceeds that budget.
The order is therefore the same for both the irrational angle and
the rational slope of the circuit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {x y h b n w : ℕ}

structure Crossing (n w x y h b : ℕ) : Prop where
  rules : Schedule n w
  first : Visit x
  last : Visit y
  pos : 0 < h
  short : h < n
  cap : b ≤ w
  low : 0 ≤ excess h b + theta y - theta x
  high : excess h b + theta y - theta x ≤ excess n w

theorem Schedule.test (s : Schedule n w) (pos : 0 < h) (lt : h < n) (le : b ≤ w) :
    (excess h b < 0 ∧ n*b < h*w) ∨ (excess n w < excess h b ∧ h*w < n*b) := by
  have nn : (0:ℝ) < n := by exact_mod_cast s.pos
  have hh : (0:ℝ) < h := by exact_mod_cast pos
  have a := s.above
  rcases lt_or_gt_of_ne (angle_ne pos b) with l|l
  · have high := s.best _ lt _ le (show 0 < excess h b by unfold excess; linarith)
    refine .inr ⟨high,?_⟩
    have g : (h:ℝ) < n := by exact_mod_cast lt
    have r := mul_lt_mul_of_pos_left high nn
    have e := mul_lt_mul_of_pos_right g a
    unfold excess at r e
    have q : (h:ℝ)*w < n*b := by linarith only [r,e]
    exact_mod_cast q
  · unfold excess at a ⊢
    have q : (n:ℝ)*b < h*w := by
      linarith only [mul_lt_mul_of_pos_left l nn,mul_pos hh a]
    exact .inl ⟨by linarith only [l],by exact_mod_cast q⟩

theorem Crossing.order (c : Crossing n w x y h b) :
    (theta x < theta y ∧ n*b < h*w ∧ (b:ℝ) < h*angle) ∨
    (theta y < theta x ∧ h*w < n*b ∧ (h:ℝ)*angle < b) := by
  rcases c.rules.test c.pos c.short c.cap with ⟨l,p⟩|⟨l,p⟩
  · exact .inl ⟨by linarith only [l,c.low],p,sub_neg.mp l⟩
  · exact .inr ⟨by linarith only [l,c.high],p,sub_pos.mp (c.rules.above.trans l)⟩

theorem Crossing.tight (c : Crossing n w x y h b) :
    (h:ℝ)*angle < b+1 ∧ (b:ℝ) < h*angle+1 := by
  have l := c.low
  have u := c.high
  unfold excess at l u
  constructor
  · linarith only [l,(bounds c.first).1,(bounds c.last).2]
  · rcases Nat.eq_zero_or_pos b with e|p
    · rw [e,Nat.cast_zero]
      have := angle_pos
      positivity
    by_contra! bad
    have k : 0 < excess h (b-1) := by
      unfold excess
      rw [Nat.cast_sub p,Nat.cast_one]
      have ne := angle_ne c.pos (b-1)
      rw [Nat.cast_sub p,Nat.cast_one] at ne
      exact sub_pos.mpr (lt_of_le_of_ne (by linarith only [bad]) ne)
    have e := c.rules.best _ c.short _ ((Nat.sub_le _ _).trans c.cap) k
    unfold excess at e
    rw [Nat.cast_sub p,Nat.cast_one] at e
    linarith only [u,e,(bounds c.last).1,(bounds c.first).2]

theorem Crossing.adjust (c : Crossing n w x y h b) :
    (theta x < theta y ∧ b=⌊h*angle⌋₊) ∨ (theta y < theta x ∧ b=⌊h*angle⌋₊+1) := by
  rcases c.order with ⟨l,_,a⟩|⟨l,_,a⟩
  · exact .inl ⟨l,(Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg h) angle_pos.le)).mpr
      ⟨a.le,c.tight.1⟩ |>.symm⟩
  · have u := Nat.floor_lt (mul_nonneg (Nat.cast_nonneg h) angle_pos.le) |>.mpr a
    have z : b < ⌊h*angle⌋₊+2 := by
      have e : (b:ℝ) < ⌊h*angle⌋₊+2 := by linarith only [c.tight.2,Nat.lt_floor_add_one (h*angle)]
      exact_mod_cast e
    exact .inr ⟨l,by omega⟩

end
end RecordWheel
end ConjectureLab.Collatz
