module

public import ConjectureLab.CollatzLinearSyncGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bound on the number of labels at a comparison time
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

theorem extra (t s x k : ℕ) :
    (strip t s x (k+1)).card ≤ (strip t s x k).card+130 := by
  refine (card_le_card (strip_step t s x k)).trans ((card_union_le _ _).trans ?_)
  apply Nat.add_le_add_left
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans_eq
    (card_range 129)) 1)

theorem strip_size (t s x k : ℕ) :
    ((strip t s x k).card:ℝ) ≤ 1+130*∑ a ∈ range k, links (t-s) (cell s a x) := by
  induction k with
  | zero => simp [strip]
  | succ k ih =>
    rw [sum_range_succ]
    rcases lt_or_ge (links (t-s) (cell s k x)) 1 with h|h
    · have a : ((strip t s x (k+1)).card:ℝ) ≤ (strip t s x k).card :=
        by exact_mod_cast card_le_card (strip_eq h)
      linarith only [ih,a,links_nonneg (t-s) (cell s k x)]
    have a : ((strip t s x (k+1)).card:ℝ) ≤ (strip t s x k).card+130 :=
      by exact_mod_cast extra t s x k
    linarith only [ih,a,h]

theorem spot_strip (h : close s x i) (l : s ≤ t) :
    label t 0 (x+i) ∈ strip t s x (s+1) := by
  let k := oddSteps s (x+i)
  let y := orbit shortcut s (x+i)
  have a : cell s k x ≤ y := by
    apply Nat.div_le_of_le_mul
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right x i)).trans (shortcut_envelope _ _).1
  have b : y ≤ cell s k x+128 := h
  have e := label_add s (t-s) 0 (x+i)
  rw [Nat.add_sub_of_le l,zero_add] at e
  rw [e]
  have g := strip_mem t s x (Nat.lt_succ_of_le (oddSteps_le s (x+i)))
    (by omega : y-cell s k x < 129)
  unfold point at g
  rwa [show cell s (oddSteps s (x+i)) x + (y-cell s k x) = y from
    Nat.add_sub_of_le a] at g

end
end ConjectureLab.Collatz.LinearSync
