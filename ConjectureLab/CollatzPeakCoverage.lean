module

public import ConjectureLab.CollatzPeakCommon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# All first visits and every competing source

The distinguished source reaches each vertex by time t+p-1.
Every path from a source in S to that vertex, including paths with
additional laps, has slope at most that of this first visit.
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

theorem Common.allowed (a : Common S n p z t) (c : Lap n p) : z ∈ S :=
  (a.all _ c.long).allowed

theorem Common.cover (a : Common S n p z t) (c : Lap n p)
    (hx : x ∈ vertices n p) : ∃ k < p, Peak S x z (t+k) := by
  have h := a.entry.1
  by_cases e : orbit shortcut t z = x
  · have m := a.all 0 c.long
    rw [add_zero,e] at m
    exact ⟨0,c.long,m⟩
  obtain ⟨k,_,l,b⟩ := cycle_arc c h hx e
  have m := a.all k l
  rw [shortcut_orbit_add,b] at m
  exact ⟨k,l,m⟩

theorem Common.before (a : Common S n p z t) (c : Lap n p) (h : i < t+p) :
    Peak S (orbit shortcut i z) z i := by
  have e := a.all (p-1) (by have := c.long; omega)
  rw [show t+(p-1) = i+(t+(p-1)-i) by omega] at e
  exact e.prefix

theorem Common.lower (a : Common S n p z t) (c : Lap n p)
    (s : ∀ x ∈ vertices n p, x ∈ S) (hx : x ∈ vertices n p) : z ≤ x := by
  obtain ⟨_,_,m⟩ := a.cover c hx
  exact small_source m.hit (m.one (s _ hx))

theorem Common.age (a : Common S n p z t) (c : Lap n p)
    (s : ∀ x ∈ vertices n p, x ∈ S) (l : k < p) :
    Peaks.age S (orbit shortcut (t+k) z) = t+k := by
  have h := a.entry.at c (Nat.le_add_right t k)
  exact age_eq (c.vertex_pos h) (s _ h) (a.all _ l)

theorem Common.no_drop (a : Common (pool n p l) n p z t) (c : Lap n p)
    (h : i < t+p) : z ≤ orbit shortcut i z := by
  have m := a.before c h
  apply small_source m.hit
  apply m.one
  have y : orbit shortcut l z ∈ vertices n p := a.allowed c
  change orbit shortcut l (orbit shortcut i z) ∈ vertices n p
  rw [← shortcut_orbit_add,add_comm,shortcut_orbit_add]
  exact c.forward y i

theorem pool_finite (n p l : ℕ) :
    (pool n p l).Finite := by
  let M := (vertices n p).sup id
  apply (finite_toSet (range (2^l*M+1))).subset
  intro x h
  have m : orbit shortcut l x ≤ M := le_sup (f := id)
    (show orbit shortcut l x ∈ vertices n p from h)
  have b := (Nat.le_mul_of_pos_left x (show 0 < 3^oddSteps l x by positivity)).trans
    ((shortcut_envelope l x).1.trans (Nat.mul_le_mul_left _ m))
  exact mem_range.mpr (by omega)

end
end Peaks
end ConjectureLab.Collatz
