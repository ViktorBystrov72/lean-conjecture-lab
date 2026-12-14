module

public import ConjectureLab.CollatzDescentTailOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A decreasing finite bound that also accounts for cycles

Keep the weight of starts greater than one that have survived
all tests so far. At stage n test every start below 2^n through
shortcut time n. Add the allowance for the remaining blocks.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def active (n x : ℕ) : ℝ :=
  if 1 < x ∧ x ≤ valley n x then criticalWeight x else 0

def sieve (n : ℕ) : ℝ := ∑ x ∈ range (2^n), active n x + allowance n

theorem active_nonneg (n x : ℕ) : 0 ≤ active n x := by
  rw [active]
  split
  · exact weight_nonneg _
  exact le_rfl

theorem active_le (n x : ℕ) : active n x ≤ criticalWeight x := by
  rw [active]
  split
  · exact le_rfl
  exact weight_nonneg _

theorem active_eq (p : 1 < x) (b : x < 2^n) (h : Stays n x) :
    active n x = (x:ℝ)^(-exponent) := by
  have a : 0 < x := by omega
  have l : Nat.log 2 x ≤ n := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self _ a.ne').trans_lt b)).le
  have u : Stays (Nat.log 2 x) x := fun i e => h i (e.trans l)
  rw [active,ite_eq_left (And.intro p (stays_valley.mp h)),criticalWeight,weight,
    ite_eq_right a.ne',(test_one a).mpr u,mul_one]

theorem active_anti (x : ℕ) : Antitone (fun n => active n x) := by
  intro i j b
  change active j x ≤ active i x
  by_cases h : 1 < x ∧ x ≤ valley j x
  · have t : Stays i x := fun _ l => (stays_valley.mpr h.2) _ (l.trans b)
    rw [active,active,ite_eq_left h,ite_eq_left ⟨h.1,stays_valley.mp t⟩]
  rw [active,ite_eq_right h]
  exact active_nonneg _ _

theorem sieve_nonneg (n : ℕ) : 0 ≤ sieve n :=
  add_nonneg (sum_nonneg fun _ _ => active_nonneg _ _) (allowance_nonneg _)

theorem sieve_anti : Antitone sieve := by
  apply antitone_nat_of_succ_le
  intro n
  rw [sieve,sieve,paid_prefix,add_assoc]
  refine add_le_add (sum_le_sum (fun x _ => active_anti x (Nat.le_succ n))) ?_
  refine le_trans (add_le_add ?_ le_rfl) (block_paid n)
  unfold block
  exact sum_le_sum fun i _ => active_le _ _

end
end Descent
end ConjectureLab.Collatz
