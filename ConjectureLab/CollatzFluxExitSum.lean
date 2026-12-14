module

public import ConjectureLab.CollatzFluxExits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The finite minimum as an outgoing sum

The base tail is elementary. A path that leaves the box
replaces one term of this tail. The replacement is strictly
larger and no two exits use the same term.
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

variable {C : Finset ℕ}

def tailSupply (B y : ℕ) : ℝ := if B < y then supply y else 0

theorem tail_sum (B : ℕ) : HasSum (tailSupply B) (1/(B+1)) := by
  let f := fun y => supply y - tailSupply B y
  have h : HasSum f (∑ y ∈ range (B+1), supply y) := by
    have m (y) (a : y ∉ range (B+1)) : f y = 0 := by
      simp only [mem_range] at a
      simp [f,tailSupply,show B < y by omega]
    have z : ∑ y ∈ range (B+1), f y = ∑ y ∈ range (B+1), supply y := by
      refine sum_congr rfl fun y l => ?_
      simp [f,tailSupply,not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp l))]
    rw [← z]
    exact hasSum_sum_of_ne_finset_zero m
  rw [← supply_tail]
  apply (supply_sum.sub h).congr_fun
  intro y
  simp [f]

def extra (B x : ℕ) : ℝ := discount x * boxed B x - supply (shortcut x)

theorem extra_ge (h : x ∈ outward B) : (5/4:ℝ)*supply (shortcut x) ≤ extra B x := by
  unfold extra
  linarith only [outbound h]

theorem optimum_eq (B : ℕ) :
    optimum B = (1:ℝ)/(B+1) + ∑ x ∈ outward B, extra B x := by
  let f := fun y => deficit (boxed B) y - tailSupply B y
  have m (y) (a : y ∉ exits B) : f y = 0 := by
    rcases lt_or_ge B y with l|l
    · simp only [f,deficit_outside l,no_exit l a,tailSupply,ite_eq_left l,sub_self]
    simp only [f,deficit_inside l,tailSupply,ite_eq_right (not_lt.mpr l),sub_self]
  have h : HasSum f (∑ y ∈ exits B, f y) := hasSum_sum_of_ne_finset_zero m
  have z : ∑ y ∈ exits B, f y = ∑ x ∈ outward B, extra B x := by
    rw [exits,sum_image (exit_inj B)]
    refine sum_congr rfl fun x a => ?_
    have b := (mem_filter.mp a).2
    simp only [f,deficit_outside b,exit_mass a,tailSupply,ite_eq_left b,extra]
  rw [z] at h
  refine HasSum.tsum_eq (((tail_sum B).add h).congr_fun ?_)
  intro y
  change deficit (boxed B) y = tailSupply B y + f y
  simp [f]

theorem tail_lower (B : ℕ) : (1:ℝ)/(B+1) ≤ optimum B := by
  rw [optimum_eq]
  exact le_add_of_nonneg_right (sum_nonneg fun _ h =>
    (mul_nonneg (by norm_num) (supply_nonneg _)).trans (extra_ge h))

end
end Flux
end ConjectureLab.Collatz
