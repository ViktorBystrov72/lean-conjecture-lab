module

public import ConjectureLab.CollatzPeakArcs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Time spacing at a record lap

If the second vertex has at least the age of the first, then
its age increases by the arc length. Any strict gain on the arc
requires at least the distance to the next record in extra time.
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

theorem RecordLap.rise (c : RecordLap S n p q v) (hx : x ∈ vertices n p)
    (b : k < p) (e : orbit shortcut k x = y) (o : age S x ≤ age S y) :
    (slack S x k = 0 ∧ age S y = age S x+k) ∨
    age S x+k+(q-p) ≤ age S y := by
  have hy : y ∈ vertices n p := e ▸ c.lap.forward hx k
  have rev := reverse_arc c.lap hx e b.le
  have f := split_slack c.lap hx e b.le S
  have a := cycle_slack c.lap c.sources hx k
  have t := cycle_slack c.lap c.sources hy (p-k)
  have t' : 0 < slack S y (p-k) := by
    apply lt_of_le_of_ne t
    intro z
    have := slack_time (c.lap.vertex_pos hy) (c.sources _ hy) (c.sources _ hx) rev z.symm
    omega
  by_cases h : age S x+k+(q-p) ≤ age S y
  · exact Or.inr h
  have z := c.next.short
  rw [slack_labels rev] at t' f
  obtain ⟨m,tm,_⟩ := short_difference c.next (show age S x ≤ age S y+(p-k) by omega)
    (by omega) t' (by linarith only [a,f])
  exact Or.inl ⟨by linarith only [m,f],by omega⟩

theorem RecordLap.ages (c : RecordLap S n p q v) :
    Set.InjOn (age S) ↑(vertices n p) := by
  intro x hx y hy o
  by_contra ne
  obtain ⟨k,l,b,e⟩ := cycle_arc c.lap hx hy ne
  rcases c.rise hx b e o.le with h | h <;> omega

theorem RecordLap.after_break (c : RecordLap S n p q v) (hx : x ∈ vertices n p)
    (hy : y ∈ vertices n p) (l : age S x < age S y) (h : Break S x) :
    age S x+(q-p) < age S y := by
  have ne : x ≠ y := fun e => l.ne (congrArg _ e)
  obtain ⟨k,a,b,e⟩ := cycle_arc c.lap hx hy ne
  have t := break_start c.lap c.sources hx a h
  rcases c.rise hx b e l.le with s | s
  · exact (t.ne' s.1).elim
  omega

theorem final_break (c : Lap n p) (s : ∀ x ∈ vertices n p, x ∈ S)
    (hx : x ∈ vertices n p) (h : ∀ y ∈ vertices n p, age S y ≤ age S x) :
    Break S x := by
  have a := cycle_slack c s hx 1
  apply lt_of_le_of_ne a
  intro eq
  have b := slack_time (c.vertex_pos hx) (s _ hx) (s _ (c.after hx))
    (show orbit shortcut 1 x = shortcut x from rfl) eq.symm
  have := h _ (c.after hx)
  omega

end
end Peaks
end ConjectureLab.Collatz
