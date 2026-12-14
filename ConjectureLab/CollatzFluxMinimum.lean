module

public import ConjectureLab.CollatzFluxProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The smallest minimizer for a given finite support

Allow arbitrary nonnegative real values on the given set.
The restricted path profile attains the least possible sum
of positive deficits. Every other minimizer dominates it at
each vertex.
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

theorem compare_profile (h : 0 ≤ F) (a : Supported A F) :
    changeSum (F ⊓ profile A) ≤ price F := by
  refine clipped_le h (profile_nonneg A) a.sum ?_
  intro y l
  by_cases m : y ∈ A
  · exact (profile_update m).le
  rw [a _ m] at l
  exact (l.not_ge (profile_nonneg _ _)).elim

theorem minimum (h : 0 ≤ F) (a : Supported A F) : price (profile A) ≤ price F := by
  rw [profile_price]
  exact (change_anti (le_inf h (profile_nonneg _))
    (clipped_sum h (profile_nonneg _) a.sum) (profile_sum A) inf_le_right).trans
    (compare_profile h a)

theorem below_minimizer (h : 0 ≤ F) (a : Supported A F) (p : price F ≤ price (profile A)) :
    profile A ≤ F := by
  intro x
  by_contra! e
  have l : (F ⊓ profile A) x < profile A x := (min_le_left _ _).trans_lt e
  have b := change_strict (le_inf h (profile_nonneg _))
    (clipped_sum h (profile_nonneg _) a.sum) (profile_sum A) inf_le_right l
  rw [← profile_price] at b
  exact b.not_ge ((compare_profile h a).trans p)

theorem minimum_anti (h : A ⊆ C) : price (profile C) ≤ price (profile A) := by
  rw [profile_price,profile_price]
  exact change_anti (profile_nonneg _) (profile_sum _) (profile_sum _) (profile_mono h)

theorem minimum_strict (h : A ⊆ C) (px : 0 < x) (m : x ∈ C) (l : x ∉ A) :
    price (profile C) < price (profile A) := by
  rw [profile_price,profile_price]
  have p : profile A x < profile C x := by
    rw [profile_support _ x l]
    exact (supply_pos px).trans_le (profile_supply m)
  exact change_strict (profile_nonneg _) (profile_sum _) (profile_sum _) (profile_mono h) p

theorem minimum_lower (A : Finset ℕ) : rate < price (profile A) := by
  let x := A.sup id + 1
  have p : 0 < x := Nat.succ_pos _
  have m : x ∉ A := by
    intro a
    have l : x ≤ A.sup id := le_sup (f := id) a
    exact Nat.not_succ_le_self _ l
  exact (rate_le_price (profile_nonneg _) (profile_sum _)).trans_lt
    (minimum_strict (subset_insert x A) p (mem_insert_self _ _) m)

end
end Flux
end ConjectureLab.Collatz
