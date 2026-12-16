module

public import ConjectureLab.CollatzSparseFrameWeight
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite optimization of the distinguished slope

Here n is the dimension of the hyperplane on n+1 coordinates.
The optimization in Evertse and Ferretti (2.21) can be attained
by a block-sum space, including the minimum-dimension tie rule.
Every competitor has a block-sum replacement of the same dimension
and of at least the original weight.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Module

noncomputable section

variable {n d k : ℕ} {L : Layout (Fin (n+1))}
  {P : Grouping (Fin (n+1)) d} {W : Submodule ℚ (Fin (n+1) → ℚ)}

def codim (W : Submodule ℚ (Fin (n+1) → ℚ)) : ℕ := n - finrank ℚ W

def slope (L : Layout (Fin (n+1))) (W : Submodule ℚ (Fin (n+1) → ℚ)) : ℝ :=
  weight L W / codim W

structure Distinguished (L : Layout (Fin (n+1))) (T : Submodule ℚ (Fin (n+1) → ℚ)) :
    Prop where
  balanced : Balanced T
  proper : finrank ℚ T < n
  greatest : ∀ W, Balanced W → finrank ℚ W < n → slope L W ≤ slope L T
  least : ∀ W, Balanced W → finrank ℚ W < n → slope L W = slope L T →
    finrank ℚ T ≤ finrank ℚ W

theorem Grouping.dim_eq (P : Grouping (Fin (n+1)) d) : d + finrank ℚ P.space = n := by
  have h := P.dimension
  rw [Fintype.card_fin] at h
  omega

theorem Grouping.codim_eq (P : Grouping (Fin (n+1)) d) : codim P.space = d := by
  unfold codim
  have := P.dim_eq
  omega

theorem Grouping.slope_eq (P : Grouping (Fin (n+1)) d) (hd : 0 < d)
    (L : Layout (Fin (n+1))) : slope L P.space = -cost L P := by
  rw [slope,P.weight_eq,P.codim_eq,gap_eq L P hd,neg_div,mul_div_cancel_left₀]
  exact_mod_cast hd.ne'

theorem Balanced.competitor (bw : Balanced W) (p : finrank ℚ W < n)
    (L : Layout (Fin (n+1))) :
    ∃ k : ℕ, 0 < k ∧ ∃ Q : Grouping (Fin (n+1)) k,
      finrank ℚ Q.space = finrank ℚ W ∧ slope L W ≤ -cost L Q := by
  obtain ⟨k,e,Q,le⟩ := weight_le_partition bw L
  rw [Fintype.card_fin] at e
  have hk : 0 < k := by omega
  have eq : finrank ℚ Q.space = finrank ℚ W := by have := Q.dim_eq; omega
  refine ⟨k,hk,Q,eq,?_⟩
  rw [← Q.slope_eq hk,slope,slope,codim,codim,eq]
  exact div_le_div_of_nonneg_right le (Nat.cast_nonneg _)

theorem Optimal.greatest (best : Optimal L P) (hd : 0 < d)
    (bw : Balanced W) (p : finrank ℚ W < n) : slope L W ≤ slope L P.space := by
  obtain ⟨k,hk,Q,_,le⟩ := bw.competitor p L
  rw [P.slope_eq hd]
  exact le.trans (neg_le_neg (best k hk Q))

theorem Optimal.distinguished (best : Optimal L P) (hd : 0 < d)
    (tie : ∀ k, 0 < k → ∀ Q : Grouping (Fin (n+1)) k, Optimal L Q → k ≤ d) :
    Distinguished L P.space := by
  refine ⟨P.balanced,by have := P.dim_eq; omega,fun _ => best.greatest hd,?_⟩
  intro W bw p eq
  obtain ⟨k,hk,Q,dim,le⟩ := bw.competitor p L
  rw [eq,P.slope_eq hd] at le
  have other : Optimal L Q := fun j hj R => (neg_le_neg_iff.mp le).trans (best j hj R)
  have step := tie k hk Q other
  have := P.dim_eq
  have := Q.dim_eq
  omega

theorem distinguished (L : Layout (Fin (n+1))) (hn : 0 < n) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Grouping (Fin (n+1)) d, Optimal L P ∧ Distinguished L P.space := by
  classical
  let eligible (k : ℕ) := 0 < k ∧ ∃ Q : Grouping (Fin (n+1)) k, Optimal L Q
  obtain ⟨k,hk,le,Q,b⟩ := minimize L hn
  obtain ⟨hd,P,h⟩ := Nat.findGreatest_spec (P:=eligible) le ⟨hk,Q,b⟩
  exact ⟨_,hd,P,h,h.distinguished hd
    (fun j hj R a => Nat.le_findGreatest R.bound (show eligible j from ⟨hj,R,a⟩))⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
