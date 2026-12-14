module

public import ConjectureLab.CollatzMarkerWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Ternary prefixes inside a record return

Two endpoint bounds exclude a ternary prefix in either direction.
This applies to the entire ordinary part after the first rise, as
well as to every pair of distinct positions on a true record cycle.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {x y q d t e p u a i j k l : ℕ}

theorem Record.no_prefix (r : Record p u) (left : Bounds x y q d) (right : Bounds y x t e)
    (len : q+t=p) (num : d+e=u) (pq : 0 < q) (pt : 0 < t) (px : 0 < x) (a : ℕ) :
    y/3^a ≠ x := by
  intro eq
  have lower : 3^a*x ≤ y := by rw [← eq]; exact Nat.mul_div_le _ _
  have upper : y+1 ≤ 3^a*(x+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  have down : 3^(e+a) < 2^t := by
    apply lt_of_le_of_ne _ (powers_ne pt _)
    apply Nat.le_of_mul_le_mul_right _ px
    rw [pow_add,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ lower).trans right.lower
  have up : 3^d ≤ 2^q*3^a := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos x)
    rw [Nat.mul_assoc]
    exact left.upper.trans (Nat.mul_le_mul_left _ upper)
  have step := r.best t (by omega) _ down
  apply not_lt_of_ge _ step
  rw [← len,← num,pow_add,pow_add,pow_add]
  have b := Nat.mul_le_mul_left (2^t*3^e) up
  nlinarith only [b]

theorem Window.no_prefix (w : Window p u x k) (r : Record p u) (px : 0 < x)
    (pos : 0 < k) (lt : k < p) (a : ℕ) :
    orbit shortcut k x / 3^a ≠ x ∧ x / 3^a ≠ orbit shortcut k x := by
  have step := transfer x k
  have t := w.count
  exact ⟨r.no_prefix step w.close (by omega) (by omega) pos (by omega) px a,
    r.no_prefix w.close step (by omega) (by omega) (by omega) pos (shortcut_positive px k) a⟩

theorem Window.antichain (w : Window p u x k) (r : Record p u) (px : 0 < x)
    (lo : i < j) (hi : j ≤ k) (short : j-i < p) (a : ℕ) :
    orbit shortcut j x / 3^a ≠ orbit shortcut i x ∧
    orbit shortcut i x / 3^a ≠ orbit shortcut j x := by
  have h := (w.slice lo.le hi).no_prefix r (shortcut_positive px i) (by omega) short a
  rwa [← shortcut_orbit_add,Nat.add_sub_of_le lo.le] at h

theorem Return.antichain (w : Return p u x k l y) (r : Record p u)
    (pos : 0 < i) (lo : i < j) (hi : j ≤ k) (a : ℕ) :
    orbit shortcut j x / 3^a ≠ orbit shortcut i x ∧
    orbit shortcut i x / 3^a ≠ orbit shortcut j x := by
  have px : 0 < x := by have := w.odd; omega
  have h := w.window.antichain (i := i-1) (j := j-1) r (shortcut_positive px 1)
    (by omega) (by omega) (by have := w.length; omega) a
  have eq (v : ℕ) (pv : 0 < v) : orbit shortcut (v-1) (shortcut x) = orbit shortcut v x := by
    change orbit shortcut (v-1+1) x = _
    rw [Nat.sub_add_cancel pv]
  rwa [eq i pos,eq j (by omega)] at h

theorem cycle_antichain (back : orbit shortcut p x = x) (r : Record p (oddSteps p x))
    (px : 0 < x) (lo : i < j) (hi : j < p) (a : ℕ) :
    orbit shortcut j x / 3^a ≠ orbit shortcut i x ∧
    orbit shortcut i x / 3^a ≠ orbit shortcut j x :=
  (cycle_window back).antichain r px lo hi.le (by omega) a


end
end Markers
end ConjectureLab.Collatz
