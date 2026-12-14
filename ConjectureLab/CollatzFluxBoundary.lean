module

public import ConjectureLab.CollatzFluxSources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Summing the incoming mass across a cutoff

The outgoing band consists of odd steps and the returning
band consists of even steps. No time restriction enters this
finite calculation.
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

def outward (B : ℕ) := (range (B+1)).filter fun x => B < shortcut x

def inward (B : ℕ) := (range (2*B+1)).filter fun x => B < x ∧ shortcut x ≤ B

def inside (B : ℕ) := (range (B+1)).filter fun x => shortcut x ≤ B

def landing (B : ℕ) := (range (2*B+1)).filter fun x => shortcut x ≤ B

theorem mem_outward : x ∈ outward B ↔ x ≤ B ∧ x%2 = 1 ∧ 2*B < 3*x := by
  rw [outward,mem_filter,mem_range,shortcut]
  split <;> omega

theorem mem_inward : x ∈ inward B ↔ B < x ∧ x ≤ 2*B ∧ x%2 = 0 := by
  rw [inward,mem_filter,mem_range,shortcut]
  split <;> omega

theorem split_outward (B : ℕ) : range (B+1) = inside B ∪ outward B := by
  ext x
  simp only [inside,outward,mem_union,mem_filter,mem_range]
  omega

theorem split_inward (B : ℕ) : landing B = inside B ∪ inward B := by
  ext x
  simp only [landing,inside,inward,mem_union,mem_filter,mem_range]
  omega

theorem landing_fiber (F : ℕ → ℝ) (h : y ≤ B) :
    (∑ x ∈ (landing B).filter (fun x => shortcut x = y), F x) = incoming F y := by
  have all (x : ℕ) (e : shortcut x = y) : x ∈ landing B := by
    have z := parents e
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),e.trans_le h⟩
  by_cases a : y%3 = 2
  · have p := from_side a
    have b : (landing B).filter (fun x => shortcut x = y) = {2*y,2*(y/3)+1} := by
      ext x
      simp only [mem_insert,mem_singleton,mem_filter]
      constructor
      · exact fun g => (parents g.2).imp_right And.right
      rintro (rfl|rfl)
      · exact ⟨all _ (even_rule _).1,(even_rule _).1⟩
      exact ⟨all _ p,p⟩
    rw [b,sum_pair (by omega),incoming,side,ite_eq_left a]
  have b : (landing B).filter (fun x => shortcut x = y) = {2*y} := by
    ext x
    rw [mem_singleton,mem_filter]
    exact ⟨fun g => (parents g.2).resolve_right (fun z => a z.1),by
      rintro rfl
      exact ⟨all _ (even_rule _).1,(even_rule _).1⟩⟩
  rw [b,sum_singleton,incoming,side,ite_eq_right a,add_zero]

theorem total_landing (B : ℕ) (F : ℕ → ℝ) :
    ∑ x ∈ landing B, F x = ∑ y ∈ range (B+1), incoming F y := by
  have m (x) (a : x ∈ landing B) : shortcut x ∈ range (B+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp a).2)
  rw [← sum_fiberwise_of_maps_to m]
  exact sum_congr rfl fun _ a => landing_fiber F (Nat.le_of_lt_succ (mem_range.mp a))

end
end Flux
end ConjectureLab.Collatz
