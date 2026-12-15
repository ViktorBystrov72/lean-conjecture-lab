module

public import ConjectureLab.CollatzSyncLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A block of length at least two to the a contains both extreme counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

open Fusion (Run)

def failure (t D x : ℕ) := mark (¬Run t x D)

def tail (D t : ℕ) := avg t (failure t D)

theorem meet_label : Meet t x y ↔ label t 0 x = label t 0 y := by
  simp [label,Meet,and_comm]

theorem run_eq {D : ℕ} (h : Run t x D) (l : i ≤ D) (b : j ≤ D) :
    label t 0 (x+i) = label t 0 (x+j) :=
  (meet_label.mp (h i l)).symm.trans (meet_label.mp (h j b))

theorem translated (a t z r : ℕ) :
    label (a+t) 0 (2^a*z+r) = branch t z (oddSteps a r,orbit shortcut a r) := by
  rw [label_add,zero_add,oddSteps_affine,orbit_shortcut_affine]
  rfl

theorem extreme {D : ℕ} (b : 2^a ≤ D+1) (l : r < 2^a) :
    ∃ i ≤ D, ∃ j ≤ D, oddSteps a (r+i) = 0 ∧ oddSteps a (r+j) = a := by
  refine ⟨if r=0 then 0 else 2^a-r,by split <;> omega,2^a-1-r,by omega,?_,?_⟩
  · split
    · rename_i e
      rw [e,add_zero,← Nat.mul_zero (2^a)]
      exact (halves _ _).2
    · rw [Nat.add_sub_of_le l.le,← Nat.mul_one (2^a)]
      exact (halves _ _).2
  rw [Nat.add_sub_of_le (by omega : r ≤ 2^a-1)]
  exact Positions.all_odd a

theorem extremes_lower {D : ℕ} (p : 0 < a) (b : 2^a ≤ D+1) (l : r < 2^a) (t : ℕ) :
    (a:ℝ) ≤ √((a:ℝ)^2+3*t)*avg t (fun z => failure (a+t) D (2^a*z+r)) := by
  obtain ⟨i,u,j,v,h,g⟩ := extreme b l
  let P : Node := ⟨0,a,orbit shortcut a (r+i),orbit shortcut a (r+j)⟩
  have c := pair_lower P p t
  rw [walk_live] at c
  refine c.trans (mul_le_mul_of_nonneg_left ((avg t).mono ?_) (sqrt_nonneg _))
  intro z
  apply mark_mono
  intro q e
  apply q
  have d := run_eq e u v
  rw [add_assoc,add_assoc _ r j,translated,translated,h,g] at d
  simpa only [Node.left,Node.right,P,zero_add] using d

theorem block_lower {D : ℕ} (p : 0 < a) (b : 2^a ≤ D+1) (t : ℕ) :
    (a:ℝ) ≤ √((a:ℝ)^2+3*t)*tail D (a+t) := by
  rw [tail,avg_split,← Mass.scale]
  conv => lhs; rw [← avg_const a (a:ℝ)]
  unfold avg
  simp only
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun r h => extremes_lower p b (mem_range.mp h) t) (by positivity)

end
end ConjectureLab.Collatz.Synchronization
