module

public import ConjectureLab.CollatzTiltInitial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many representations of each final pair in the comparison grid
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

def sheet (t x s : ℕ) : Finset Row :=
  ((range t) ×ˢ (range 129)).image
    (fun P => label (t-s) P.1 (cell s P.1 x + P.2))

theorem sheet_card (t x s : ℕ) : (sheet t x s).card ≤ t*129 :=
  card_image_le.trans (by rw [card_product,card_range,card_range])

theorem spot_sheet (h : close s x i) (l : s < t) :
    label t 0 (x+i) ∈ sheet t x s := by
  let k := oddSteps s (x+i)
  let y := orbit shortcut s (x+i)
  have a : cell s k x ≤ y := by
    apply Nat.div_le_of_le_mul
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right x i)).trans (shortcut_envelope _ _).1
  have b : y ≤ cell s k x + 128 := h
  have c : k < t := (oddSteps_le _ _).trans_lt l
  refine mem_image.mpr ⟨(k,y-cell s k x),mem_product.mpr
    ⟨mem_range.mpr c,mem_range.mpr (by change y-cell s k x < 129; omega)⟩,?_⟩
  change label (t-s) k (cell s k x + (y-cell s k x)) = _
  rw [Nat.add_sub_of_le a]
  have e := label_add s (t-s) 0 (x+i)
  rw [Nat.add_sub_of_le l.le,zero_add] at e
  exact e.symm

def appearances (t x : ℕ) (P : Row) :=
  ∑ s ∈ range t, if P ∈ sheet t x s then 1 else (0:ℕ)

theorem visits_le (t x i : ℕ) :
    visits t x i ≤ appearances t x (label t 0 (x+i)) := by
  apply sum_le_sum
  intro s l
  rw [spot]
  split
  · rename_i h
    rw [ite_eq_left (spot_sheet h (mem_range.mp l))]
  exact Nat.zero_le _

theorem appearances_bound (t x : ℕ) (S : Finset Row) :
    ∑ P ∈ S, appearances t x P ≤ t*(t*129) := by
  unfold appearances
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => t*129) ?_).trans_eq (by simp)
  intro s _
  rw [sum_ite_mem S (sheet t x s) (fun _ => 1),sum_const,smul_eq_mul,mul_one]
  exact (card_le_card inter_subset_right).trans (sheet_card t x s)

end
end ConjectureLab.Collatz.Tilt
