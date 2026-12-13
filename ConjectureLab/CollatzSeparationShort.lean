module

public import ConjectureLab.CollatzSeparationRim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Closing an earlier segment by prefix deletion

If a mixed truncation of a shortcut iterate recovers the input,
replace the ternary truncations by undoing as many final rises.
The resulting pure binary closure meets a restored-image threshold
at exactly the original binary length.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {x t k r a q v p u i j : ℕ}

def Fresh (p x : ℕ) : Prop :=
  ∀ q < p, ∀ v, 3^v < 2^q → ¬ Over q v x

theorem head_over (pos : 0 < t+r) (eq : orbit shortcut t x / 2^r = x) :
    3^oddSteps t x < 2^(t+r) ∧ Over (t+r) (oddSteps t x) x := by
  have up : orbit shortcut t x + 1 ≤ 2^r*(x+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mp (by omega)
  have lo : 2^r*x ≤ orbit shortcut t x := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos r)).mp eq.ge
  constructor
  · apply lt_of_le_of_ne _ (powers_ne pos _)
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos x)
    rw [pow_add,Nat.mul_assoc]
    exact (Markers.transfer x t).upper.trans (Nat.mul_le_mul_left _ up)
  · unfold Over
    rw [restore,pow_add,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ lo

theorem enough (px : 0 < x) (eq : orbit shortcut t x / (2^r*3^a) = x) :
    a ≤ oddSteps t x := by
  have lo : 3^a*x ≤ orbit shortcut t x := by
    rw [← Nat.div_div_eq_div_mul] at eq
    have h := (Nat.le_div_iff_mul_le (show 0 < 3^a by positivity)).mp eq.ge
    rw [Nat.mul_comm]
    exact h.trans (Nat.div_le_self _ _)
  by_contra! lt
  have bad := (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0 < 3) lt)).trans lo
  rw [pow_succ,Nat.mul_assoc,Nat.mul_comm (3^oddSteps t x)] at bad
  have bound := (Nat.le_div_iff_mul_le (by positivity)).mpr bad
  rw [← (shortcut_digit_split t x).2.2] at bound
  have := Nat.div_le_self x (2^t)
  omega

theorem short_over (pos : 0 < t+r) (px : 0 < x)
    (eq : orbit shortcut t x / (2^r*3^a) = x) :
    ∃ v, v+a = oddSteps t x ∧ 3^v < 2^(t+r) ∧ Over (t+r) v x := by
  obtain ⟨j,s,len,odd⟩ := oddSteps_suffix (enough px eq)
  have d := (shortcut_digit_split s (orbit shortcut j x)).2.2
  rw [odd,← shortcut_orbit_add,← len] at d
  rw [Nat.mul_comm,← Nat.div_div_eq_div_mul,← d,Nat.div_div_eq_div_mul,← pow_add] at eq
  have joined : j+(s+r) = t+r := by omega
  have h := head_over (by omega : 0 < j+(s+r)) eq
  rw [joined] at h
  exact ⟨_,by rw [len,oddSteps_add,odd],h⟩

theorem Fresh.excludes (f : Fresh p x) (px : 0 < x)
    (pos : 0 < t+r) (lt : t+r < p) (a : ℕ) : orbit shortcut t x / (2^r*3^a) ≠ x := by
  intro eq
  obtain ⟨v,_,lo,o⟩ := short_over pos px eq
  exact f _ lt v lo o

theorem Fresh.track (f : Fresh p x) (px : 0 < x) (k r a : ℕ)
    (pos : 0 < i+r) (lt : i+r < p) : Markers.track x k i / (2^r*3^a) ≠ x := by
  rcases le_or_gt i k with le|gt
  · rw [track_first _ _ le]
    exact f.excludes px pos lt a
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le gt.le
    rw [track_last,Nat.div_div_eq_div_mul,← Nat.mul_assoc,← pow_add]
    exact f.excludes px (by omega) (by omega) a

end
end Separation
end ConjectureLab.Collatz
