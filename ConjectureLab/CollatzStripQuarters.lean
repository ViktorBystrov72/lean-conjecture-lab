module

public import ConjectureLab.CollatzStripOdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The quarter and half thresholds

Odd inputs in the bottom quarter exit the strip. An odd step that
stays in it takes the lower half strictly below one quarter and the
upper half strictly above one quarter.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

theorem Strip.digit_half (h : Strip p u x) (f : Read u x k y)
    (l : 2*excess p u x < 2^p) : 2*(2^k + excess p u x) ≤ 2^p := by
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le (h.shorter f)
  have d : 2*2^k ∣ 2^p := by
    rw [e,pow_add,pow_succ']
    exact dvd_mul_right _ _
  have g := Nat.mul_dvd_mul_left 2 (h.digit f).1
  have r := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub d g)
  omega

theorem Strip.odd_quarter (h : Strip p u x) (o : x%2=1)
    (g : Strip p u (shortcut x)) : 2^p < 4*excess p u x := by
  obtain ⟨k,y,f⟩ := read_exists h.pos u
  have e := h.odd_step o f
  have b := (h.small_digit f).1
  have l := g.1
  omega

theorem Strip.below (h : Strip p u x) (o : x%2=1)
    (g : Strip p u (shortcut x)) (l : 2*excess p u x < 2^p) :
    4 * excess p u (shortcut x) < 2^p := by
  obtain ⟨k,y,f⟩ := read_exists h.pos u
  have e := h.odd_step o f
  have b := h.digit_half f l
  rw [g.eq] at e
  omega

theorem Strip.above (h : Strip p u x) (o : x%2=1)
    (l : 2^p ≤ 2*excess p u x) :
    Strip p u (shortcut x) ∧ 2^p < 4 * excess p u (shortcut x) := by
  obtain ⟨k,y,f⟩ := read_exists h.pos u
  have e := h.odd_step o f
  have b := Nat.two_pow_pos k
  have a : Strip p u (shortcut x) := ⟨by omega,h.odd_cap o⟩
  rw [a.eq] at e
  exact ⟨a,by omega⟩

theorem Strip.back_half (h : Strip p u (shortcut x)) (o : x%2=1) :
    2*excess p u x < 2^p ↔ 4*excess p u (shortcut x) < 2^p := by
  have g := h.back_odd o
  exact ⟨g.below o h,fun l => lt_of_not_ge fun e => (g.above o e).2.not_ge l.le⟩

theorem Strip.back_high (h : Strip p u (shortcut x)) (o : x%2=1) :
    2^p < 4*excess p u x :=
  (h.back_odd o).odd_quarter o h

end
end PrefixForest
end ConjectureLab.Collatz
