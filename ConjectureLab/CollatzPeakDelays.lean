module

public import ConjectureLab.CollatzPeakEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Separation of first entry times

At two distinct breaks, compare the ages of the vertices immediately
after them. The extra time exceeds q-p, even if the two vertices are
adjacent. No upper bound on the ages is assumed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {S : Set ℕ}

open Markers (Record)
open RecordSteps (Neighbor)

theorem break_end (c : Lap n p) (s : ∀ x ∈ vertices n p, x ∈ S)
    (hx : x ∈ vertices n p) (hy : y ∈ vertices n p) (b : Break S y)
    (l : 0 < k) (a : orbit shortcut k x = shortcut y) : 0 < slack S x k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [Nat.succ_eq_add_one] at a ⊢
  rw [shortcut_orbit_add] at a
  have e : orbit shortcut t x = y :=
    periodic_track.2 (c.sub (c.forward hx t)) (c.sub hy)
      (show shortcut (orbit shortcut t x) = shortcut y from a)
  rw [slack_add,e]
  exact add_pos_of_nonneg_of_pos (cycle_slack c s hx _) b

theorem RecordLap.entry_gap (c : RecordLap S n p q v) (hx : x ∈ vertices n p)
    (hy : y ∈ vertices n p) (b : Break S y) (ne : x ≠ y)
    (a : age S (shortcut x) ≤ age S (shortcut y)) :
    age S (shortcut x) + (q-p) < age S (shortcut y) := by
  have m : shortcut x ≠ shortcut y := fun e =>
    ne (periodic_track.2 (c.lap.sub hx) (c.lap.sub hy) e)
  obtain ⟨k,l,w,e⟩ := cycle_arc c.lap (c.lap.after hx) (c.lap.after hy) m
  have r := break_end c.lap c.sources (c.lap.after hx) hy b l e
  rcases c.rise (c.lap.after hx) w e a with t | t
  · exact (r.ne' t.1).elim
  omega

theorem entry_ages (c : Lap n p) (s : ∀ x ∈ vertices n p, x ∈ S)
    (hx : x ∈ vertices n p) (b : Break S x) :
    Entry n p (origin S (shortcut x)) (age S (shortcut x)) :=
  fresh_after c s hx b (selected (c.vertex_pos (c.after hx)) (s _ (c.after hx))).toPeak

theorem first_break (c : Lap n p) (s : ∀ x ∈ vertices n p, x ∈ S)
    (hx : x ∈ vertices n p) (l : age S (shortcut x) ≤ age S x) : Break S x := by
  have a := cycle_slack c s hx 1
  apply lt_of_le_of_ne a
  intro eq
  have b := slack_time (c.vertex_pos hx) (s _ hx) (s _ (c.after hx))
    (show orbit shortcut 1 x = shortcut x from rfl) eq.symm
  omega

theorem RecordLap.single (c : RecordLap S n p q v)
    (h : ∀ x ∈ vertices n p, Break S x →
      ∀ y ∈ vertices n p, Break S y → age S (shortcut y) ≤ age S (shortcut x)+(q-p)) :
    ∃ z ∈ vertices n p, Break S z ∧ ∀ x ∈ vertices n p, Break S x → z = x := by
  obtain ⟨w,hw,a⟩ := exists_min_image (vertices n p) (age S) ⟨_,c.lap.start⟩
  obtain ⟨z,hz,rfl⟩ := c.lap.parent hw
  have b := first_break c.lap c.sources hz (a _ hz)
  refine ⟨z,hz,b,?_⟩
  intro x hx f
  by_contra ne
  exact (c.entry_gap hz hx f ne (a _ (c.lap.after hx))).not_ge (h z hz b x hx f)

end
end Peaks
end ConjectureLab.Collatz
