module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# From a forbidden separated tuple to a finite set of indices

No a priori bound on the largest parameter is needed. Start at
the least occupied dyadic index, remove a strip of fixed width,
and recurse with one fewer parameter in the forbidden tuple.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset

noncomputable section

variable {k w : ℕ} {r : ℝ} {A : ℝ → Prop}

def Batch (A : ℝ → Prop) (r : ℝ) (k : ℕ) : Prop :=
  ∃ f : Fin k → ℝ, (∀ i, A (f i)) ∧ ∀ i j, i<j → r*f i ≤ f j

theorem Batch.prepend {a : ℝ} (h : Batch (fun t => A t ∧ r*a ≤ t) r k)
    (ha : A a) : Batch A r (k+1) := by
  obtain ⟨f,p,le⟩ := h
  refine ⟨Fin.cons a f,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => exact (p i).1
  intro i j lt
  cases j using Fin.cases with
  | zero => exact False.elim (Nat.not_lt_zero _ (show i.val<0 from lt))
  | succ j =>
    cases i using Fin.cases with
    | zero => exact (p j).2
    | succ i => exact le i j (Nat.lt_of_succ_lt_succ lt)

def Occupied (A : ℝ → Prop) (b : ℕ) : Prop :=
  ∃ t : ℝ, A t ∧ 2^b ≤ t ∧ t < 2^(b+1)

theorem strips (rp : 0 ≤ r) (gap : 2*r ≤ 2^w) (no : ¬Batch A r k) :
    ∃ E : Finset ℕ, E.card ≤ k*w ∧ ∀ b, Occupied A b → b ∈ E := by
  classical
  induction k generalizing A with
  | zero =>
    exact False.elim (no ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩)
  | succ k ih =>
    by_cases any : ∃ b, Occupied A b
    swap
    · exact ⟨∅,by simp,fun b h => False.elim (any ⟨b,h⟩)⟩
    let b := Nat.find any
    obtain ⟨a,ha,_,upper⟩ := Nat.find_spec any
    have bound : r*a ≤ 2^(b+w) := by
      calc
        _ ≤ r*2^(b+1) := mul_le_mul_of_nonneg_left upper.le rp
        _ = 2^b*(2*r) := by rw [pow_succ]; ring
        _ ≤ 2^b*2^w := mul_le_mul_of_nonneg_left gap (by positivity)
        _ = _ := (pow_add _ _ _).symm
    obtain ⟨F,c,hf⟩ := ih (A:=fun t => A t ∧ r*a ≤ t) (fun tail => no (tail.prepend ha))
    refine ⟨F ∪ Ico b (b+w),?_,?_⟩
    · apply (card_union_le _ _).trans
      rw [Nat.card_Ico,Nat.add_sub_cancel_left,Nat.succ_mul]
      exact Nat.add_le_add_right c _
    intro j hj
    have low : b ≤ j := Nat.find_min' any hj
    rcases lt_or_ge j (b+w) with lt|le
    · exact mem_union_right _ (mem_Ico.mpr ⟨low,lt⟩)
    obtain ⟨t,at',lo,hi⟩ := hj
    exact mem_union_left _ (hf j ⟨t,⟨at',bound.trans
      ((pow_le_pow_right₀ (by norm_num) le).trans lo)⟩,lo,hi⟩)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
