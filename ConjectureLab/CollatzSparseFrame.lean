module

public import ConjectureLab.CollatzSparseFramePublished
public import ConjectureLab.CollatzSparseFrameBridge
public import ConjectureLab.CollatzSparseFrameGram

/-!
# Rational coordinate frames and sparse Collatz trajectories

The finite criterion, the maximizing subspace and its primitive
description have no interval premises. Two separate implications
lead to trajectory bounds. CanonicalIntervals is a specialization
of the published interval conclusion at the rational extremizer.
NoBatch is an additional assertion from the research manuscript on
varying rational systems. The latter is never inferred from the former.

See the companion note on coordinate partitions for definitions,
quantifiers, references and the scope of the two inputs.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Module Finset

noncomputable section

variable {n : ℕ} {o : Fin n} {w : Triple n} {S : Systems n}
  {T : Submodule ℚ (Fin n → ℚ)} {z : Fin n → ℤ}

theorem Maximizer.outside (a : Maximizer S w T) (norm : HeightGrid.Normalized o w)
    (nz : Nondegenerate z) : rational z ∉ T := by
  obtain ⟨L,h⟩ := match_systems S o w norm.1 norm.2.1 norm.2.2.1
  exact nz.outside_space (h.structured a).equation

theorem partition_maximum (S : Systems n) (norm : HeightGrid.Normalized o w) :
    ∃ T, Maximizer S w T ∧ (∀ V, Maximizer S w V → V=T) ∧
      ∃ B : Finset (Finset (Fin n)), B.card=n-finrank ℚ T ∧ DisjointBlocks B ∧
        (∀ x, x∈T ↔ ∀ I ∈ B, (∑ i ∈ I, x i)=0) ∧
        (∃ s : B → Fin n, Function.Injective s ∧ ((incidence B).submatrix id s).det=1) ∧
        (incidence B * (incidence B).transpose).det = ((∏ I ∈ B, I.card : ℕ):ℤ) ∧
        (∏ I ∈ B, I.card) ≤ 2^finrank ℚ T ∧ (∏ I ∈ B, I.card)^3 ≤ 3^n := by
  obtain ⟨V,h,v⟩ := optimizer S norm
  exact ⟨V,h,v,h.primitive norm⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
