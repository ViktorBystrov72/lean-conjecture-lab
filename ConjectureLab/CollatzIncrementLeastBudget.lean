module

public import ConjectureLab.CollatzIncrementPassage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The least sufficient size estimate is sublinear
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

def budgetSize (B : ℕ) : ℕ :=
  Nat.find (show ∃ D, Budget B D from ⟨B,Or.inl le_rfl⟩)

theorem budget_ok (B : ℕ) : Budget B (budgetSize B) :=
  Nat.find_spec (show ∃ D, Budget B D from ⟨B,Or.inl le_rfl⟩)

theorem budget_min (h : Budget B D) : budgetSize B ≤ D :=
  Nat.find_min' (show ∃ D, Budget B D from ⟨B,Or.inl le_rfl⟩) h

theorem budget_le (B : ℕ) : budgetSize B ≤ B := budget_min (Or.inl le_rfl)

theorem budget_small (h : B ≤ 15^20) : budgetSize B = B := by
  apply le_antisymm (budget_le _)
  rcases budget_ok B with l|l
  · exact l
  apply (Nat.pow_le_pow_iff_left (n:=20) (by decide)).mp
  exact (show B^20 ≤ 15^20*B^19 by
    rw [pow_succ' B 19]
    exact Nat.mul_le_mul_right _ h).trans l

theorem budget_exact (h : 15 ≤ r) : budgetSize (r^20) = 15*r^19 := by
  have e : 15^20*(r^20)^19 = (15*r^19)^20 := by
    rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 20 19]
  apply le_antisymm (budget_min (Or.inr e.le))
  rcases budget_ok (r^20) with l|l
  · exact le_trans (Nat.mul_le_mul_right (r^19) h) (by rwa [← pow_succ' r 19])
  exact (Nat.pow_le_pow_iff_left (n:=20) (by decide)).mp (e.ge.trans l)

theorem budget_power (B : ℕ) :
    (budgetSize B - 1)^20 ≤ 15^20*B^19 := by
  rcases Nat.eq_zero_or_pos (budgetSize B) with e|l
  · simp [e]
  by_contra! h
  have := budget_min (B:=B) (D:=budgetSize B-1) (Or.inr h.le)
  omega

theorem sublinear_budget (m : ℕ) :
    ∀ᶠ B in atTop, m * budgetSize B ≤ B := by
  filter_upwards [eventually_ge_atTop ((2*m*15)^20+2*m)] with B h
  have a : 2*m*(budgetSize B-1) ≤ B := by
    apply (Nat.pow_le_pow_iff_left (n:=20) (by decide)).mp
    rw [mul_pow]
    refine (Nat.mul_le_mul_left _ (budget_power B)).trans ?_
    rw [← mul_assoc,← mul_pow,pow_succ' B 19]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [mul_assoc,Nat.mul_sub,mul_one] at a
  omega

theorem budget_windows : CollatzConjecture ↔ ∀ m, ∃ B, Barrier m B (budgetSize B) :=
  budget_iff (Eventually.of_forall budget_ok)

end
end ConjectureLab.Collatz.Increments
