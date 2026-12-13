module

public import ConjectureLab.CollatzPeakPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# What happens immediately after a break

Every maximizing arrival just after a strict improvement enters the
cycle for the first time at that vertex. This includes the empty
path from the vertex itself. Every earlier prefix lies off the cycle.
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

def Entry (n p z t : ℕ) : Prop :=
  orbit shortcut t z ∈ vertices n p ∧ ∀ i < t, orbit shortcut i z ∉ vertices n p

theorem Entry.le (a : Entry n p z t) (h : orbit shortcut i z ∈ vertices n p) :
    t ≤ i := le_of_not_gt fun l => a.2 _ l h

theorem Entry.unique (a : Entry n p z t) (b : Entry n p z i) : t = i :=
  (a.le b.1).antisymm (b.le a.1)

theorem Entry.at (c : Lap n p) (a : Entry n p z t) (l : t ≤ i) :
    orbit shortcut i z ∈ vertices n p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [shortcut_orbit_add]
  exact c.forward a.1 _

theorem entry_exists (h : orbit shortcut i z ∈ vertices n p) :
    ∃ t ≤ i, Entry n p z t := by
  classical
  have a : ∃ j, orbit shortcut j z ∈ vertices n p := ⟨_,h⟩
  exact ⟨Nat.find a,Nat.find_min' a h,Nat.find_spec a,fun _ l => Nat.find_min a l⟩

theorem from_cycle (c : Lap n p) (s : ∀ x ∈ vertices n p, x ∈ S)
    (hx : x ∈ vertices n p) (a : Peak S (shortcut x) z (t+1))
    (h : orbit shortcut t z ∈ vertices n p) : ¬Break S x := by
  have e : shortcut (orbit shortcut t z) = shortcut x := by
    have q := a.hit
    rw [shortcut_orbit_add] at q
    exact q
  have f := periodic_track.2 (c.sub h) (c.sub hx) e
  have b := a.prefix
  rw [f] at b
  rw [break_iff,value_eq (c.vertex_pos hx) (s _ hx) b,
    value_eq (c.vertex_pos (c.after hx)) (s _ (c.after hx)) a,slope_add,f]
  exact lt_irrefl _

theorem fresh_after (c : Lap n p) (s : ∀ x ∈ vertices n p, x ∈ S)
    (hx : x ∈ vertices n p) (b : Break S x) (a : Peak S (shortcut x) z t) :
    Entry n p z t := by
  refine ⟨a.hit.symm ▸ c.after hx,?_⟩
  intro i l hi
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show i ≤ t by omega)
    apply from_cycle c s hx a _ b
    rw [e,shortcut_orbit_add]
    exact c.forward hi k

theorem first_bound (c : Lap n p) (b : First y t z)
    (h : orbit shortcut i z ∈ vertices n p) : t < i+p := by
  by_contra! l
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le l
  have a := b.1
  rw [e,shortcut_orbit_add,shortcut_orbit_add i p,cycle_loop c h,
    ← shortcut_orbit_add] at a
  exact b.2 _ (by have := c.long; omega) a

end
end Peaks
end ConjectureLab.Collatz
