module

public import ConjectureLab.CollatzSyncLinks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Checking all the short horizontal and vertical links out of one integer
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def links (t x : ℕ) :=
  vertical t x + (∑ i ∈ range 128, atRisk t (x+i)) +
    (atRisk t (3*x) + atRisk t (3*x+1))

theorem links_nonneg (t x : ℕ) : 0 ≤ links t x :=
  add_nonneg (add_nonneg (mark_nonneg _) (sum_nonneg fun _ _ => mark_nonneg _))
    (add_nonneg (mark_nonneg _) (mark_nonneg _))

theorem bits_links (t : ℕ) : OnBits t (links t) := by
  intro x y h
  rw [links,links,bits_vertical t h,bits_risk t (h.mul_left 3),
    bits_risk t ((h.mul_left 3).add_right 1)]
  congr 2
  exact sum_congr rfl fun i _ => bits_risk t (h.add_right i)

theorem links_bound (h : H^2 ≤ t+1) :
    (H:ℝ)*avg t (links t) ≤ 132*pairConstant := by
  have q (i : ℕ) : avg t (fun x => atRisk t (x+i)) = avg t (atRisk t) := by
    simpa using (bits_risk t).twist 0 i
  have g : avg t (fun x => atRisk t (3*x)) = avg t (atRisk t) := by
    simpa using (bits_risk t).twist 1 0
  have b : avg t (fun x => atRisk t (3*x+1)) = avg t (atRisk t) := by
    simpa using (bits_risk t).twist 1 1
  unfold links
  rw [Mass.plus,Mass.plus,Mass.plus,g,b,Mass.sum _ _ (fun i x => atRisk t (x+i))]
  simp only [q,sum_const,card_range,nsmul_eq_mul]
  push_cast
  linarith only [vertical_bound h,pair_bound h]

def Sound (t x : ℕ) : Prop :=
  label t 0 x = label t 1 (3*x+2) ∧
    (∀ i < 128, Meet t (x+i) (x+i+1)) ∧
    Meet t (3*x) (3*x+1) ∧ Meet t (3*x+1) (3*x+1+1)

theorem links_lt (h : links t x < 1) : Sound t x := by
  have g (i : ℕ) (_ : i ∈ range 128) : 0 ≤ atRisk t (x+i) := mark_nonneg _
  have a : 0 ≤ vertical t x := mark_nonneg _
  have b : 0 ≤ atRisk t (3*x) := mark_nonneg _
  have c : 0 ≤ atRisk t (3*x+1) := mark_nonneg _
  have d := sum_nonneg g
  unfold links at h
  refine ⟨?_,fun i l => ?_,?_,?_⟩
  · by_contra e
    have : vertical t x = 1 := yes e
    linarith
  · by_contra e
    have : atRisk t (x+i)=1 := yes e
    linarith [single_le_sum g (mem_range.mpr l)]
  · by_contra e
    have : atRisk t (3*x)=1 := yes e
    linarith
  by_contra e
  have : atRisk t (3*x+1)=1 := yes e
  linarith

end
end ConjectureLab.Collatz.Synchronization
