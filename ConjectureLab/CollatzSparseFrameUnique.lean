module

public import ConjectureLab.CollatzSparseFrameSuper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unique minimum-dimensional maximizer is a block-sum space

Supermodularity implies that a minimum-dimensional maximizer is
contained in every maximizer. If the sum is the full hyperplane,
its weight is bounded above by the single-block partition value
zero, so the same dimension comparison applies.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Module Finset

noncomputable section

variable {n : ℕ} {L : Layout (Fin (n+1))}
  {W V T U : Submodule ℚ (Fin (n+1) → ℚ)}

theorem Balanced.dimension (b : Balanced W) : finrank ℚ W ≤ n := by
  obtain ⟨_,e,_⟩ := partition b
  rw [Fintype.card_fin] at e
  omega

theorem Balanced.full (b : Balanced W) (eq : finrank ℚ W=n) (L : Layout (Fin (n+1))) :
    weight L W ≤ 0 := by
  obtain ⟨k,e,Q,h⟩ := weight_le_partition b L
  rw [Fintype.card_fin] at e
  obtain rfl : k=0 := by omega
  rwa [Q.weight_eq,single_gap,neg_zero] at h

theorem codim_sup_inf (b : Balanced W) (c : Balanced V) :
    codim (W ⊔ V) + codim (W ⊓ V) = codim W + codim V := by
  have sup := (b.upper c).dimension
  have inf := (b.lower (show W ⊓ V ≤ W from inf_le_left)).dimension
  have sum := Submodule.finrank_sup_add_finrank_inf_eq W V
  unfold codim
  have := b.dimension
  have := c.dimension
  omega

theorem weight_slope (L : Layout (Fin (n+1))) (p : finrank ℚ W < n) :
    weight L W = slope L W * (codim W:ℝ) := by
  have pos : 0 < codim W := Nat.sub_pos_of_lt p
  rw [slope,div_mul_cancel₀ _ (by positivity)]

theorem Distinguished.bounds (h : Distinguished L T) (b : Balanced W) :
    weight L W ≤ slope L T * (codim W:ℝ) := by
  rcases b.dimension.lt_or_eq with lt|eq
  · rw [weight_slope L lt]
    exact mul_le_mul_of_nonneg_right (h.greatest _ b lt) (Nat.cast_nonneg _)
  rw [codim,eq,Nat.sub_self,Nat.cast_zero,mul_zero]
  exact b.full eq L

theorem Distinguished.contained (h : Distinguished L T)
    (b : Balanced W) (p : finrank ℚ W < n) (eq : slope L W = slope L T) : T ≤ W := by
  have ib : Balanced (T ⊓ W) := h.balanced.lower inf_le_left
  have ip : finrank ℚ (T ⊓ W : Submodule ℚ (Fin (n+1) → ℚ)) < n :=
    lt_of_le_of_lt (Submodule.finrank_mono inf_le_left) h.proper
  have total : slope L T * (codim (T ⊔ W):ℝ) + slope L T * (codim (T ⊓ W):ℝ) =
      slope L T * (codim T:ℝ) + slope L T * (codim W:ℝ) := by
    rw [← mul_add,← mul_add,← Nat.cast_add,← Nat.cast_add,codim_sup_inf h.balanced b]
  have sm := supermodular L h.balanced b
  rw [weight_slope L h.proper,weight_slope L p,eq] at sm
  have min : weight L (T ⊓ W) = slope L T * (codim (T ⊓ W):ℝ) :=
    le_antisymm (h.bounds ib) (by
      linarith only [total,sm,h.bounds (h.balanced.upper b)])
  have pos : 0 < codim (T ⊓ W) := Nat.sub_pos_of_lt ip
  have same : slope L (T ⊓ W) = slope L T :=
    (div_eq_iff (by positivity : (codim (T ⊓ W):ℝ)≠0)).mpr min
  have a := h.least _ ib ip same
  have e : T ⊓ W = T := Submodule.eq_of_le_of_finrank_le inf_le_left a
  exact e ▸ (show T ⊓ W ≤ W from inf_le_right)

theorem Distinguished.unique (a : Distinguished L T) (b : Distinguished L U) :
    T = U := by
  have e := le_antisymm (a.greatest _ b.balanced b.proper) (b.greatest _ a.balanced a.proper)
  exact le_antisymm (a.contained b.balanced b.proper e) (b.contained a.balanced a.proper e.symm)

theorem Distinguished.blocks (h : Distinguished L T) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Grouping (Fin (n+1)) d, Optimal L P ∧ T=P.space := by
  obtain ⟨d,hd,P,opt,hp⟩ := distinguished L (Nat.zero_lt_of_lt h.proper)
  exact ⟨d,hd,P,opt,h.unique hp⟩

theorem Distinguished.fibers (h : Distinguished L T) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : Grouping (Fin (n+1)) d, d=codim T ∧
      ∀ x, x∈T ↔ ∀ j, (∑ i ∈ P.fiber j, x i)=0 := by
  obtain ⟨d,hd,P,_,rfl⟩ := h.blocks
  exact ⟨d,hd,P,P.codim_eq.symm,fun _ => P.space_iff⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
