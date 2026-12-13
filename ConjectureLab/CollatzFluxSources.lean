module

public import ConjectureLab.CollatzFluxCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Computing each finite certificate by forward paths

At a positive target, the empty path is available at every
positive horizon. A winning arrival cannot start higher than
the target. Thus heights up to B in the loss formula require
only starts up to 2B, even when an intermediate state is larger.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

theorem short_source (hy : 0 < y) (e : orbit shortcut t x = y)
    (a : supply y ≤ carried t x) : x ≤ y := by
  rw [carried,e] at a
  have b : 1 ≤ Peaks.slope t x ^ 2 :=
    le_of_mul_le_mul_right (by rw [one_mul]; exact a) (supply_pos hy)
  exact small_source e (by nlinarith only [b,slope_pos t x])

theorem finite_witness (hy : 0 < y) (n : ℕ) :
    ∃ x ≤ y, ∃ t ≤ n, 0 < x ∧ orbit shortcut t x = y ∧ stage (n+1) y = carried t x := by
  obtain ⟨x,t,p,l,h,e⟩ := witness hy n
  exact ⟨x,short_source hy h ((update_supply (stage n) y).trans_eq e),t,l,p,h,e⟩

theorem finite_max (hy : 0 < y) :
    stage (n+1) y ≤ α ↔ ∀ x ≤ y, ∀ t ≤ n,
      0 < x → orbit shortcut t x = y → carried t x ≤ α := by
  constructor
  · exact fun l x _ t a p h => (allowed p (Nat.lt_succ_of_le a) h).trans l
  intro h
  obtain ⟨x,k,t,l,p,a,e⟩ := finite_witness hy n
  exact e.trans_le (h _ k _ l p a)

theorem local_bound (h : ∀ x ≤ 2*B, F x = G x) : bound F B = bound G B := by
  unfold bound
  congr 1
  refine sum_congr rfl fun y m => ?_
  have l := mem_range.mp m
  have a := h (2*y) (by omega)
  have r : side F y = side G y := by
    unfold side
    split
    · exact h _ (by omega)
    rfl
  have b : side (fun x => discount x * F x) y = side (fun x => discount x * G x) y := by
    unfold side
    split
    · exact congrArg (fun z => discount (2*(y/3)+1) * z) (h (2*(y/3)+1) (by omega))
    rfl
  rw [loss,loss,incoming,incoming,update,update,a,r,b]

end
end Flux
end ConjectureLab.Collatz
