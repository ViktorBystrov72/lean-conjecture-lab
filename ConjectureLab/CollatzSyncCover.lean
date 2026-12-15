module

public import ConjectureLab.CollatzSyncVisits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A deterministic obstruction to the failure of a whole block
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def Good (n D x : ℕ) := ∀ i ≤ D, oddSteps (100*n) (x+i) ≤ 61*n

def spine (t b n x : ℕ) := ∑ j ∈ range (100*n-b), chain t (b+j) x

def rows (t b n x : ℕ) := ∑ j ∈ range (100*n-b), row t (b+j) x

theorem spine_nonneg (t b n x : ℕ) : 0 ≤ spine t b n x :=
  sum_nonneg fun _ _ => links_nonneg _ _

theorem rows_nonneg (t b n x : ℕ) : 0 ≤ rows t b n x :=
  sum_nonneg fun _ _ => row_nonneg _ _ _

theorem spine_lt (h : spine t b n x < 1) (l : b ≤ s) (g : s < 100*n) :
    chain t s x < 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  exact (single_le_sum (s := range (100*n-b)) (f := fun j => chain t (b+j) x)
    (fun _ _ => links_nonneg _ _) (mem_range.mpr (by omega : i < 100*n-b))).trans_lt h

theorem row_charge (h : spine t b n x < 1) (l : b ≤ s) (g : s < 100*n) (c : 100*n ≤ t)
    (a : base t b x ≠ label t 0 (x+i)) :
    (spot s x i:ℝ) ≤ row t s x := by
  by_cases p : close s x i
  · rw [spot,ite_eq_left p,Nat.cast_one]
    apply le_of_not_gt
    intro r
    have v := same_base l (g.le.trans c) (x := x) (fun j u w => spine_lt h u.le (by omega))
    exact a (v.trans (row_hit r (by omega) p))
  rw [spot,ite_eq_right p,Nat.cast_zero]
  exact row_nonneg _ _ _

theorem visits_charge (h : spine t b n x < 1) (l : b ≤ 100*n) (c : 100*n ≤ t)
    (a : base t b x ≠ label t 0 (x+i)) :
    (visits (100*n) x i:ℝ) ≤ b + rows t b n x := by
  have e : visits (100*n) x i =
      (∑ s ∈ range b, spot s x i) + ∑ j ∈ range (100*n-b), spot (b+j) x i := by
    simpa only [visits,Nat.add_sub_of_le l] using
      sum_range_add (fun s => spot s x i) b (100*n-b)
  rw [e,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  have g : (∑ s ∈ range b, (spot s x i:ℝ)) ≤ ∑ _ ∈ range b, (1:ℝ) := by
    apply sum_le_sum
    intro j _
    unfold spot
    split <;> norm_num
  refine add_le_add (by simpa using g) (sum_le_sum ?_)
  intro j u
  have := mem_range.mp u
  exact row_charge h (Nat.le_add_right _ _) (by omega) c a

end
end ConjectureLab.Collatz.Synchronization
