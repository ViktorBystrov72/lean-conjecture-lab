module

public import ConjectureLab.CollatzTiltPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantities independent of how ties in the counts are ordered
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

def SymmetricValue {α : Type} (f : Node → α) : Prop :=
  ∀ a x y, f ⟨a,0,x,y⟩ = f ⟨a,0,y,x⟩

theorem SymmetricValue.flip {α : Type} {f : Node → α} (h : SymmetricValue f) (X Y : Row) :
    f (sorted X Y) = f (sorted Y X) := by
  rcases lt_trichotomy X.1 Y.1 with l|l|l
  · rw [seen_order l.le,seen_rev l]
  · rw [seen_order l.le,seen_order l.ge,l,Nat.sub_self,h]
  rw [seen_rev l,seen_order l.le]

theorem SymmetricValue.next {α : Type} {f : Node → α} (h : SymmetricValue f)
    (P : Duo) (i : ℕ) : f (P.next i).see = f (P.see.child i) := by
  change f (sorted (branch 1 i P.row) (branch 1 i P.ref)) = _
  rw [Node.child]
  rcases seen_cases P with e|e
  · rw [e.1,e.2]
  rw [e.1,e.2,h.flip]

def funds (Q : Node) : ℝ := if Q.gap=0 then 0 else (credit Q:ℝ)

theorem funds_nonneg (Q : Node) : 0 ≤ funds Q := by unfold funds; split <;> positivity

theorem funds_sym : SymmetricValue funds := by intro a x y; simp [funds]

theorem energy_sym : SymmetricValue energy := by
  intro a x y
  simp only [energy,amplitude,offset,diff,pow_zero,div_one,abs_sub_comm]

theorem gap_sym : SymmetricValue Node.gap := fun _ _ _ => rfl

variable (P : Duo)

theorem next_gap (i : ℕ) : (P.next i).see.gap = (P.see.child i).gap :=
  gap_sym.next _ _

theorem mixed_iff (i : ℕ) (l : i ≤ 1) :
    P.see.mixed ↔ parity P.row i ≠ parity P.ref i := by
  have a : P.see.mixed ↔ parity P.row 0 ≠ parity P.ref 0 := by
    simp only [Node.mixed,Duo.see,parity,tick,sorted]
    split <;> simp [ne_comm]
  rw [a]
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl
  · rfl
  have := parity_sum P.row
  have := parity_sum P.ref
  omega

end
end ConjectureLab.Collatz.Tilt
