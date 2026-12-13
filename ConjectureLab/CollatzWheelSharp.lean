module

public import ConjectureLab.CollatzWheelRanks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A uniform bound for the total drift at sharp records

Read the visit of largest rank. The rational slope gives a
competitor with determinant one. The sharp margin at that
competitor bounds the drift by less than one grid spacing.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {X T : ℕ → ℕ} {p u n w i j h b : ℕ}

theorem Grid.margin (g : Grid X p u n w) (s : Sharp p u) (lt : h < n) (le : b ≤ w)
    (pos : 0 < excess h b) : 2*excess n w < excess h b := by
  have f : 0 < Separation.drift (19*h+27*b) (↑(12*h+17*b : ℕ)) := by
    rw [drift_change]; exact mul_pos pos width_pos
  have a : 19*h+27*b < p := by have := g.elapsed; omega
  have q := compare_iff.mpr (s.margin _ a _ (above_iff.mp f))
  have z : Separation.drift (p+p) (↑(u+u : ℕ)) = 2*Separation.drift p u := by
    unfold Separation.drift
    push_cast
    ring
  rw [z,g.elapsed,g.rises,drift_change,drift_change,← mul_assoc] at q
  exact lt_of_mul_lt_mul_right q width_pos.le

theorem Listing.neighbor (l : Listing X p u n w T) :
    ∃ i < n, ∃ b ≤ w, n*b=i*w+1 := by
  have pn := l.rules.pos
  obtain ⟨i,q,m⟩ := l.full (Nat.sub_lt pn (show 0 < 1 by decide))
  let b := i*w/n+1
  have k : n*b=i*w+1 := by
    have a := slot_eq i w n
    rw [m] at a
    unfold b
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have wp : 0 < w := by
    have e := l.rules.above
    have u : (0:ℝ) < w := (mul_pos (show (0:ℝ)<n by positivity) angle_pos).trans (sub_pos.mp e)
    exact_mod_cast u
  have d := Nat.mul_lt_mul_of_pos_right q wp
  exact ⟨i,q,b,Nat.le_of_mul_le_mul_left (by omega) pn,k⟩

theorem Listing.sharp_size (l : Listing X p u n w T) (s : Sharp p u) :
    (n:ℝ)*excess n w < 1 := by
  obtain ⟨i,q,b,le,h⟩ := l.neighbor
  have nn : (0:ℝ) < n := by exact_mod_cast l.rules.pos
  have hh := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at hh
  have e : (n:ℝ)*excess i b = 1 + i*excess n w := by
    unfold excess; linarith only [hh]
  have a := l.rules.above
  have pos : 0 < excess i b :=
    pos_of_mul_pos_right (e.symm ▸ (show (0:ℝ)<1+i*excess n w by positivity)) nn.le
  have z := mul_lt_mul_of_pos_left (l.margin s q le pos) nn
  have k := mul_lt_mul_of_pos_right (show (i:ℝ) < n by exact_mod_cast q) a
  linarith only [k,z,e]

def error (X T : ℕ → ℕ) (n w i : ℕ) := (n:ℝ)*reading X T i-slot n w i

theorem Listing.variation (l : Listing X p u n w T) (lt : i < j) (hi : j < n) :
    |error X T n w j - error X T n w i| < n*excess n w := by
  obtain ⟨b,a,c⟩ := l.pair lt hi
  have v := slot_eq j w n
  rw [← a,Nat.mul_add] at v
  have f := congrArg (Nat.cast : ℕ → ℝ) v
  have g := congrArg (Nat.cast : ℕ → ℝ) (slot_eq i w n)
  push_cast at f g
  have e : error X T n w j - error X T n w i =
      n*(excess (j-i) b + theta (X (T j)) - theta (X (T i))) - (j-i:ℕ)*excess n w := by
    unfold error reading excess
    rw [Nat.cast_sub lt.le]
    linarith only [f,g]
  have pn := l.rules.pos
  have hi' : (↑(j-i:ℕ):ℝ) < n := by exact_mod_cast c.short
  have lo' : (0:ℝ) < ↑(j-i:ℕ) := by exact_mod_cast c.pos
  have q := l.rules.above
  rw [e,abs_lt]
  constructor
  · linarith only [mul_lt_mul_of_pos_right hi' q,mul_nonneg (Nat.cast_nonneg n) c.low]
  · linarith only [mul_pos lo' q,mul_le_mul_of_nonneg_left c.high (Nat.cast_nonneg n)]

end
end RecordWheel
end ConjectureLab.Collatz
