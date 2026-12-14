module

public import ConjectureLab.CollatzOccupancyWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common bound for every translate at the given width

Maximize the number of distinct labels over all intervals
of 2^k successive starts and all sufficiently late times.
A label records the endpoint and the total odd count.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

open Periods.Intervals

def long (k H : ℕ) := k*(k+3) ≤ 6*H

theorem long.shrink (a : long k H) (h : 3 ≤ j) (l : j ≤ k) (e : i ≤ k) :
    i ≤ H ∧ long (k-j) (H-i) := by
  have hk : 3 ≤ k := h.trans l
  unfold long at *
  have b : k ≤ H := by nlinarith
  have r := Nat.mul_le_mul
    (show k-j ≤ k-3 by omega) (show k-j+3 ≤ k by omega)
  constructor
  · omega
  nlinarith only [r,a,congrArg (fun u => u*k) (Nat.sub_add_cancel hk),
    Nat.sub_add_cancel (e.trans b),e]

def sizes (k : ℕ) : Set ℕ :=
  {m | ∃ B H S, long k H ∧ Inside B k S ∧ Set.InjOn (label H) ↑S ∧ S.card = m}

def capacity (k : ℕ) : ℕ := sSup (sizes k)

theorem sizes_bdd (k : ℕ) : BddAbove (sizes k) := by
  refine ⟨2^k,?_⟩
  rintro m ⟨_,_,_,_,h,_,rfl⟩
  exact h.size

theorem sizes_nonempty (k : ℕ) : (sizes k).Nonempty :=
  ⟨0,0,k*(k+3),∅,by unfold long; omega,by simp [Inside],by simp,rfl⟩

theorem capacity_attained (k : ℕ) : capacity k ∈ sizes k :=
  Nat.sSup_mem (sizes_nonempty k) (sizes_bdd k)

theorem capacity_bound (h : long k H) (a : Inside B k S)
    (b : Set.InjOn (label H) ↑S) : S.card ≤ capacity k :=
  le_csSup (sizes_bdd k) (show S.card ∈ sizes k from ⟨B,H,S,h,a,b,rfl⟩)

theorem capacity_le (k : ℕ) : capacity k ≤ 2^k := by
  obtain ⟨_,_,_,_,a,_,b⟩ := capacity_attained k
  rw [← b]
  exact a.size

end
end Occupancy
end ConjectureLab.Collatz
