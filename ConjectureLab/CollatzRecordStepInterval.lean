module

public import ConjectureLab.CollatzRecordStepCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact interval of starting bounds for a first record

The predecessor gives a finite certificate for first occurrence.
Even pairs outside the record sequence cannot meet the same test
at a smaller binary length.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordSteps

noncomputable section

open Periods Filter
open Markers (Record Near)

variable {p u q v r w n m j i k l x y : ℕ}

theorem Neighbor.transfer (h : Neighbor p u q v) (lt : r < p)
    (t : Near n r w) : Near n q v := by
  have e : 2^q*3^w ≤ 2^r*3^v := le_of_not_gt fun b =>
    (h.shortest lt (positive.mpr t.1)).not_gt (smaller.mpr b)
  refine ⟨h.previous.gap,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^w by positivity)
  have a := Nat.mul_le_mul_left (3*n) e
  have b := Nat.mul_le_mul_right (3^v) t.2
  nlinarith only [a,b]

theorem First.least (f : First n p u) (t : Near n r w) : p ≤ r := by
  obtain ⟨q,v,h⟩ := f.neighbor
  exact le_of_not_gt fun lt => f.earlier q h.short v h.previous (h.transfer lt t)

def threshold (p u : ℕ) := 3^u/(3*Markers.gap p u)

theorem Neighbor.interval (h : Neighbor p u q v) :
    First n p u ↔ threshold q v < n ∧ n ≤ threshold p u := by
  constructor
  · intro f
    exact ⟨lt_of_not_ge fun le => f.earlier q h.short v h.previous
      ((Markers.near_iff h.previous.gap).mpr le),(Markers.near_iff h.recd.gap).mp f.near⟩
  · rintro ⟨l,r⟩
    refine ⟨Nat.zero_lt_of_lt l,h.recd,(Markers.near_iff h.recd.gap).mpr r,?_⟩
    intro s lt z _ t
    exact l.not_ge ((Markers.near_iff h.previous.gap).mp (h.transfer lt t))

theorem near_unique (pn : 0 < n) (a : Near n p u) (b : Near n p w) : u = w := by
  suffices le : ∀ {s t}, Near n p s → Near n p t → t ≤ s from le_antisymm (le b a) (le a b)
  intro s t c d
  by_contra! lt
  have h := (Nat.pow_le_pow_right (by decide : 0 < 3) lt).trans d.1.le
  rw [pow_succ] at h
  have pos := Nat.pow_pos (n:=s) (by decide : 0 < 3)
  have low := Nat.mul_le_mul_left (3*n) h
  nlinarith only [c.2,low,pos,Nat.mul_le_mul_right (3^s) pn]

theorem First.unique (f : First n p u) (h : First n r w) : p = r ∧ u = w := by
  have e := le_antisymm (f.least h.near) (h.least f.near)
  subst r
  exact ⟨rfl,near_unique f.pos f.near h.near⟩

end
end RecordSteps
end ConjectureLab.Collatz
