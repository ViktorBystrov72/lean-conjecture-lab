module

public import ConjectureLab.CollatzPeakDelays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One first entry supplies every maximum on a cycle

When all allowed sources enter within q-p steps, a single source
maximizes the slope to each vertex. The same conclusion holds for
a longer interval if all selected entries at breaks have close delays.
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

structure Common (S : Set ℕ) (n p z t : ℕ) : Prop where
  entry : Entry n p z t
  all : ∀ k < p, Peak S (orbit shortcut (t+k) z) z (t+k)

theorem zero_before (c : Lap n p) (s : ∀ x ∈ vertices n p, x ∈ S)
    (hz : z ∈ vertices n p) (uniq : ∀ x ∈ vertices n p, Break S x → z = x)
    (l : k < p) : slack S (shortcut z) k = 0 := by
  induction k with
  | zero => simp [slack,orbit]
  | succ k ih =>
    have a := c.forward (c.after hz) k
    have z' : ¬Break S (orbit shortcut k (shortcut z)) := by
      intro b
      have e := uniq _ a b
      exact l.not_ge (c.least hz (Nat.succ_pos k)
        (show orbit shortcut (k+1) z = z from e.symm))
    have t := (cycle_slack c s a 1).antisymm' (le_of_not_gt z')
    rw [slack_add,ih (by omega),t,add_zero]

theorem common_of_single (c : Lap n p) (s : ∀ x ∈ vertices n p, x ∈ S)
    (hz : z ∈ vertices n p) (b : Break S z)
    (uniq : ∀ x ∈ vertices n p, Break S x → z = x) :
    Common S n p (origin S (shortcut z)) (age S (shortcut z)) := by
  have a := (selected (c.vertex_pos (c.after hz)) (s _ (c.after hz))).toPeak
  refine ⟨fresh_after c s hz b a,?_⟩
  intro k l
  have hk := c.forward (c.after hz) k
  have m := (selected (c.vertex_pos hk) (s _ hk)).toPeak
  have e := (slack_zero S (show orbit shortcut k (shortcut z) = _ from rfl)).mp
    (zero_before c s hz uniq l)
  rw [shortcut_orbit_add,a.hit]
  exact a.extend_eq m rfl e

theorem RecordLap.common (c : RecordLap S n p q v)
    (h : ∀ x ∈ vertices n p, Break S x →
      ∀ y ∈ vertices n p, Break S y → age S (shortcut y) ≤ age S (shortcut x)+(q-p)) :
    ∃ z t, Common S n p z t := by
  obtain ⟨x,hx,b,u⟩ := c.single h
  exact ⟨_,_,common_of_single c.lap c.sources hx b u⟩

def pool (n p l : ℕ) : Set ℕ := {x | orbit shortcut l x ∈ vertices n p}

theorem pool_contains (c : Lap n p) (l : ℕ) (x : ℕ) (hx : x ∈ vertices n p) :
    x ∈ pool n p l := c.forward hx l

theorem pool_short (c : Lap n p) (hx : x ∈ vertices n p) (l : ℕ) :
    age (pool n p l) x < l+p := by
  have a := selected (c.vertex_pos hx) (pool_contains c l x hx)
  exact first_bound c (a.first (c.vertex_pos hx)) a.allowed

theorem common_pool (c : Lap n p) (a : Neighbor q v p (oddSteps p n)) (l : k ≤ q-p) :
    ∃ z, ∃ t ≤ k, Common (pool n p k) n p z t := by
  have s := pool_contains c k
  have r : RecordLap (pool n p k) n p q v := ⟨c,a,s⟩
  have f (x : ℕ) (hx : x ∈ vertices n p) (b : Break (pool n p k) x) :
      age (pool n p k) (shortcut x) ≤ k :=
    (entry_ages c s hx b).le (selected (c.vertex_pos (c.after hx))
      (s _ (c.after hx))).allowed
  obtain ⟨x,hx,b,u⟩ := r.single (fun _ _ _ y hy e =>
    (f y hy e).trans (l.trans (Nat.le_add_left _ _)))
  exact ⟨_,_,f x hx b,common_of_single c s hx b u⟩

end
end Peaks
end ConjectureLab.Collatz
