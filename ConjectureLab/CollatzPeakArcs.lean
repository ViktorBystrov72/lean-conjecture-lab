module

public import ConjectureLab.CollatzPeakSlack
public import ConjectureLab.CollatzPhaseRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two complementary arcs of a record cycle

For every chosen set of sources containing the cycle, the slack
of each arc lies between zero and the one-lap gap. A break at its
initial vertex makes this inequality strict at the lower endpoint.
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

structure RecordLap (S : Set ℕ) (n p q v : ℕ) : Prop where
  lap : Lap n p
  next : Neighbor q v p (oddSteps p n)
  sources : ∀ x ∈ vertices n p, x ∈ S

theorem cycle_loop (c : Lap n p) (hx : x ∈ vertices n p) : orbit shortcut p x = x := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact returns_after c.loop i

theorem cycle_arc (c : Lap n p) (hx : x ∈ vertices n p) (hy : y ∈ vertices n p)
    (ne : x ≠ y) : ∃ k, 0 < k ∧ k < p ∧ orbit shortcut k x = y := by
  obtain ⟨i,a⟩ := c.back hx
  obtain ⟨j,_,e⟩ := mem_image.mp hy
  have h : orbit shortcut (i+j) x = y := by rw [shortcut_orbit_add,a,e]
  have b := shortcut_orbit_add (p*((i+j)/p)) ((i+j)%p) x
  rw [Nat.div_add_mod,returns_mul (cycle_loop c hx),h] at b
  refine ⟨_,?_,Nat.mod_lt _ c.long,b.symm⟩
  by_contra! z
  rw [show (i+j)%p = 0 by omega] at b
  exact ne b.symm

theorem cycle_slack (c : Lap n p) (s : ∀ x ∈ vertices n p, x ∈ S)
    (hx : x ∈ vertices n p) (k : ℕ) : 0 ≤ slack S x k :=
  slack_nonneg (c.vertex_pos hx) (s _ hx) (s _ (c.forward hx k)) rfl

theorem break_start (c : Lap n p) (s : ∀ x ∈ vertices n p, x ∈ S)
    (hx : x ∈ vertices n p) (l : 0 < k) (b : Break S x) :
    0 < slack S x k := by
  rw [show k = 1+(k-1) by omega,slack_add]
  exact add_pos_of_pos_of_nonneg b (cycle_slack c s (c.forward hx 1) _)

theorem split_slack (c : Lap n p) (hx : x ∈ vertices n p)
    (e : orbit shortcut k x = y) (l : k ≤ p) (S : Set ℕ) :
    slack S x k + slack S y (p-k) = gap p (oddSteps p n) := by
  rw [← e,← slack_add,Nat.add_sub_of_le l,slack_lap S (cycle_loop c hx),
    c.same_counts hx]

theorem reverse_arc (c : Lap n p) (hx : x ∈ vertices n p)
    (e : orbit shortcut k x = y) (l : k ≤ p) : orbit shortcut (p-k) y = x := by
  rw [← e,← shortcut_orbit_add,Nat.add_sub_of_le l,cycle_loop c hx]

theorem slack_time (px : 0 < x) (hx : x ∈ S) (hy : y ∈ S)
    (e : orbit shortcut k x = y) (z : slack S x k = 0) :
    age S y = age S x + k := by
  have py := shortcut_positive px k
  rw [e] at py
  exact ((selected px hx).keep (selected py hy) e ((slack_zero S e).mp z)).2

end
end Peaks
end ConjectureLab.Collatz
