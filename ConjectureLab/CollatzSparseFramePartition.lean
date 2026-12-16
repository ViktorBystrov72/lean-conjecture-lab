module

public import ConjectureLab.CollatzSparseFrameWeights
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Minimizing a partition cost

All dimensions are minimized together. The trivial grouping by
singletons has cost zero, and the quotient at a minimizer has
nonnegative total excess on every coarser grouping. Even the
one-block grouping is covered, with zero excess by definition.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset

noncomputable section

variable {ι : Type} {n d k : ℕ}

theorem Grouping.bound (P : Grouping (Fin (n+1)) d) : d ≤ n := by
  have h := Fintype.card_le_of_surjective P.idx P.onto
  simpa only [Fintype.card_fin,Nat.add_le_add_iff_right] using h

instance [Fintype ι] : Finite (Grouping ι d) := by
  classical
  refine Finite.of_injective Grouping.idx ?_
  rintro ⟨g,a⟩ ⟨h,b⟩ e
  change g=h at e
  subst h
  rfl

variable {L : Layout (Fin (n+1))} {P : Grouping (Fin (n+1)) d}

def Optimal (L : Layout (Fin (n+1))) (P : Grouping (Fin (n+1)) d) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ R : Grouping (Fin (n+1)) k, cost L P ≤ cost L R

theorem minimize (L : Layout (Fin (n+1))) (hn : 0 < n) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ ∃ P : Grouping (Fin (n+1)) d, Optimal L P := by
  classical
  let inst (i : ℕ) : Fintype (Grouping (Fin (n+1)) i) := Fintype.ofFinite _
  let A := {p : Σ j : Fin (n+1), Grouping (Fin (n+1)) j.val // 0 < p.1.val}
  let f : A → ℝ := fun a => cost L a.val.2
  let lift {k : ℕ} (R : Grouping (Fin (n+1)) k) (hk : 0 < k) : A :=
    ⟨⟨⟨k,Nat.lt_succ_of_le R.bound⟩,R⟩,hk⟩
  obtain ⟨a,_,ha⟩ := Set.exists_min_image Set.univ f Set.finite_univ
    ⟨lift (Grouping.same n) hn,Set.mem_univ _⟩
  exact ⟨_,a.property,a.val.2.bound,a.val.2,fun _ hk R => ha (lift R hk) (Set.mem_univ _)⟩

theorem Optimal.nonpos (best : Optimal L P) (hd : 0 < d) : cost L P ≤ 0 := by
  have h := best n (hd.trans_le P.bound) (Grouping.same n)
  simpa only [cost,Frame.same_zero,sum_const_zero] using h

def Admits [Fintype ι] (L : Layout ι) : Prop :=
  ∀ k : ℕ, ∀ R : Grouping ι k, 0 ≤ gap L R

theorem single_gap [Fintype ι] (L : Layout ι) (R : Grouping ι 0) : gap L R = 0 := by
  apply sum_eq_zero
  intro v _
  have e : R.idx (L v).skip = 0 := by apply Fin.ext; omega
  have a := (L v).peak_skip R
  rw [e] at a
  exact sub_eq_zero.mpr ((Fin.sum_univ_one ((L v).peak R)).trans a)

theorem Optimal.admits (best : Optimal L P) (hd : 0 < d) : Admits (reduce L P hd) := by
  intro k R
  by_cases z : k=0
  · subst k
    exact (single_gap _ R).ge
  have hk := Nat.pos_of_ne_zero z
  rw [gap_reduce,gap_eq L (P.join R) hk]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (best k hk (P.join R)) (Nat.cast_nonneg _))

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
