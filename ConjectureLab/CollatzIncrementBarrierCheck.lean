module

public import ConjectureLab.CollatzIncrementLeastBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integer certificate with the same time budget for every target
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

def avoids (z : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | t+1,y => decide (shortcut y ≠ z) && avoids z t (shortcut y)

theorem avoids_iff : avoids z D y = true ↔ ∀ p ≤ D, 0 < p → orbit shortcut p y ≠ z := by
  induction D generalizing y with
  | zero => exact iff_of_true rfl (fun _ l h => (h.not_ge l).elim)
  | succ D ih =>
    rw [avoids,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨h,f⟩ (_|p) l r
      · omega
      cases p with
      | zero => exact h
      | succ p => exact f (p+1) (by omega) (by omega)
    intro h
    exact ⟨h 1 (by omega) (by decide),fun p l _ => h (p+1) (by omega) (by omega)⟩

def barrierCheck (m B D : ℕ) : Bool :=
  decide (m ≤ B) && decide (B ≤ D ∨ 15^20*B^19 ≤ D^20) &&
    (List.range (B+1)).all (fun z =>
      if 2 < z ∧ (z%18=2 ∨ z%18=8) then avoids z D z else true) &&
    (List.range ((3*B+1)/2+1)).all (fun z =>
      if B < z ∧ z%3=2 then passesAt (D+1) z 1 (32*m+1) else true)

theorem barrierCheck_iff : barrierCheck m B D = true ↔ Barrier m B D := by
  simp only [barrierCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨⟨l,r⟩,a⟩,b⟩
    refine ⟨l,r,fun z w e f => ?_,fun z h _ u => ?_⟩
    · have c := a z w
      rw [ite_eq_left (show 2 < z ∧ (z%18=2 ∨ z%18=8) from ⟨e,f⟩),avoids_iff] at c
      exact c
    have c := b z (by omega)
    simpa only [ite_eq_left (show B < z ∧ z%3=2 from ⟨h,u⟩),
      passesAt_iff (Nat.succ_pos D) (by omega : 1 ≤ 32*m+1) (by omega),Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using c
  intro w
  refine ⟨⟨⟨w.wide,w.room⟩,fun z l => ?_⟩,fun z l => ?_⟩
  · split
    next h => exact avoids_iff.mpr (w.loops z l h.1 h.2)
    rfl
  split
  next h =>
    rw [passesAt_iff (by omega) (by omega) (by omega)]
    simpa using w.edge z h.1 (by omega) h.2
  rfl

theorem barrier_criterion :
    CollatzConjecture ↔ ∀ m, ∃ B, barrierCheck m B (budgetSize B) = true := by
  simp only [barrierCheck_iff,budget_windows]

theorem barrier_examples :
    barrierCheck 2 2 2 = true ∧ barrierCheck 3 3 3 = false ∧
    barrierCheck 1 8 7 = false := by decide +kernel

end
end ConjectureLab.Collatz.Increments
