module

public import ConjectureLab.CollatzPeakRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The chains selected by all positive targets

Allow every source. For each fixed origin the selected times form
an initial interval. A tie can end a chain even when the maximal
slope has no strict increase.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {H : ℕ} {A : Finset ℕ}

/-- The least source at a maximizing slope. -/
def root (y : ℕ) := origin Set.univ y

def clock (y : ℕ) := age Set.univ y

def top (y : ℕ) := value Set.univ y

def normalized (y : ℕ) : ℝ := top y / y

theorem chosen (py : 0 < y) : Winner Set.univ y (root y) (clock y) :=
  selected py (Set.mem_univ _)

theorem read (py : 0 < y) : orbit shortcut (clock y) (root y) = y := (chosen py).hit

theorem root_pos (py : 0 < y) : 0 < root y := source_pos py (read py)

theorem winner_iff (py : 0 < y) :
    Winner Set.univ y x t ↔ root y = x ∧ clock y = t := by
  refine ⟨(chosen py).unique,?_⟩
  rintro ⟨rfl,rfl⟩
  exact chosen py

theorem segment (py : 0 < y) (l : i ≤ clock y) :
    Winner Set.univ (orbit shortcut i (root y)) (root y) i := by
  have h := chosen py
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le l
  rw [e] at h
  exact h.prefix

theorem normalized_pos (py : 0 < y) : 0 < normalized y :=
  div_pos (value_pos _ _) (by positivity)

theorem normalized_bound (py : 0 < y) : normalized y ≤ 1/(root y:ℝ) := by
  rw [normalized,div_le_div_iff₀ (by positivity) (by exact_mod_cast root_pos py),one_mul]
  exact value_bound py (Set.mem_univ _)

theorem normalized_one (py : 0 < y) : normalized y ≤ 1 :=
  (normalized_bound py).trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (by exact_mod_cast root_pos py) |>.trans_eq (by norm_num))

theorem normalized_eq (py : 0 < y) (a : Peak Set.univ y x t) :
    normalized y = OddMass.weight (oddSteps t x) x := by
  rw [normalized,top,value_eq py (Set.mem_univ _) a]
  exact (OddMass.path_weight (show Path t (oddSteps t x) x y from ⟨a.hit,rfl⟩)).symm

theorem normalized_at (py : 0 < y) :
    normalized y = OddMass.weight (oddSteps (clock y) (root y)) (root y) :=
  normalized_eq py (chosen py).toPeak

theorem prefix_ge (py : 0 < y) (a : Peak Set.univ y x t) (l : i ≤ t) :
    normalized y ≤ normalized (orbit shortcut i x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have px := source_pos py a.hit
  rw [normalized_eq py a,normalized_eq (shortcut_positive px i) a.prefix]
  exact (OddMass.weight_strict px).antitone (oddSteps_mono l x)

end
end Peaks
end ConjectureLab.Collatz
