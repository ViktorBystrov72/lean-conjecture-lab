module

public import ConjectureLab.CollatzSeparationShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# No earlier head from the interior

Keep an arbitrary number of final binary deletions after a true
subsegment. If the two endpoint comparisons close with the remaining
powers, no such prefix can return to its start before the record.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {p u x k l y t j i b : ℕ}

theorem mixed_window (w : Window p u x t) (r : Record p u)
    (px : 0 < x) (pos : 0 < t+b) (short : t+b < p) (a : ℕ) :
    orbit shortcut t x / (2^b*3^a) ≠ x := by
  intro eq
  obtain ⟨v,num,gap,_⟩ := short_over pos px eq
  let d := oddSteps t x
  let e := u-d
  let f := p-(t+b)
  have h : 2^b*3^a*x ≤ orbit shortcut t x := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp eq.ge
  have dwn : 3^(e+a) < 2^f := by
    apply lt_of_le_of_ne _ (powers_ne (show 0 < f by unfold f; omega) _)
    apply Nat.le_of_mul_le_mul_right _ px
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
    have s := (Nat.mul_le_mul_left (3^e) h).trans w.close.lower
    rw [show p-t = b+f by unfold f; omega,pow_add] at s
    rw [pow_add]
    nlinarith only [s]
  have best := r.best (t+b) short v gap
  have n : u = e+a+v := by
    have le := w.count
    unfold e d
    omega
  rw [show p = t+b+f by unfold f; omega,n,pow_add 2,pow_add 3 (e+a),mul_assoc] at best
  exact not_lt_of_ge (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ dwn.le)) best

theorem interior (h : Return p u x k l y) (r : Record p u) (pos : 0 < i)
    (le : i ≤ k) (lo : i < j) (hi : j ≤ p) (a : ℕ) : track x k j / 3^a ≠ track x k i := by
  let m := min j k
  have im : i ≤ m := le_min lo.le le
  have mj : m ≤ j := min_le_left _ _
  have mk : m ≤ k := min_le_right _ _
  have w := h.window.slice (j := i-1) (q := m-1) (by omega) (by omega)
  rw [show m-1-(i-1)=m-i by omega,show orbit shortcut (i-1) (shortcut x) =
      orbit shortcut i x by
    change orbit shortcut (i-1+1) x = _
    rw [Nat.sub_add_cancel pos]] at w
  have eq : track x k j = orbit shortcut (m-i) (orbit shortcut i x) / 2^(j-m) := by
    rw [← shortcut_orbit_add,Nat.add_sub_of_le im]
    unfold m
    rcases le_or_gt j k with a|a
    · rw [min_eq_left a,track_first _ _ a,Nat.sub_self,pow_zero,Nat.div_one]
    · rw [min_eq_right a.le,track,ite_eq_right (by omega)]
  rw [eq,Nat.div_div_eq_div_mul,track_first _ _ le]
  exact mixed_window w r (shortcut_positive (show 0 < x by have := h.odd; omega) i)
    (by omega) (by omega) a

end
end Separation
end ConjectureLab.Collatz
