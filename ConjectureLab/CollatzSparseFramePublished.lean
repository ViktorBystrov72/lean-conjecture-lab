module

public import ConjectureLab.CollatzSparseFrameTransport
public import ConjectureLab.CollatzSparseScale

/-!
# The published interval input with the extremal subspace only

This rational specialization of Evertse and Ferretti, Theorem 2.3
with (2.21), uses R = 2n. The local rows satisfy (1.6). Their
nonzero maximal determinants are units. The exceptional subspace
is the extremizer supplied to the theorem. Its existence, uniqueness
and equations are proved in the preceding modules.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open HeightIncrements
open ConjectureLab.Collatz.Sparse.HeightGrid.Positive

noncomputable section

variable {n k t x p d : ℕ}

/-- External interval conclusion at a rational maximum-slope space.
The premise includes neither a structured-space conclusion nor
a computation of the endpoints. -/
def CanonicalIntervals : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (o : Fin n) (S : Systems n) (w : Triple n),
    HeightGrid.Normalized o w →
    ∀ T : Submodule ℚ (Fin n → ℚ), Maximizer S w T →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ q : Fin ⌊intervalNumber n δ⌋₊ → ℝ, StrictMono q ∧ (∀ i, (n:ℝ)^(1/δ) ≤ q i) ∧
      ∀ Q : ℝ, 1 ≤ Q →
        (¬{v : Fin n → ℚ | S.height o w Q v ≤ Q^(-δ)} ⊆ (T : Set (Fin n → ℚ))) →
        Q < (n:ℝ)^(1/δ) ∨ ∃ i, q i ≤ Q ∧ Q < q i ^ (δ⁻¹ * Real.log (6*n))

namespace CanonicalIntervals

theorem specialize (ef : CanonicalIntervals) : RationalIntervalTheorem := by
  intro n hn o S w hw δ pos le
  obtain ⟨T,a,_⟩ := optimizer S hw
  obtain ⟨_,h⟩ := match_systems S o w hw.1 hw.2.1 hw.2.2.1
  exact ⟨T,h.structured a,ef n hn o S w hw T a δ pos le⟩

theorem input (ef : CanonicalIntervals) : IntervalInput :=
  ef.specialize.specialize.intervals.input

theorem cover (ef : CanonicalIntervals) : Scale.Cover Scale.countLimit :=
  ef.specialize.scale_cover

theorem cycle (ef : CanonicalIntervals) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) (large : Scale.onset 21 (2/13) ≤ p) :
    (2/13)*bits p*bits (bits p) ≤ ABC.valleys p x :=
  ef.specialize.cycle_two_thirteenths px pp loop large

theorem first (ef : CanonicalIntervals) (e : Delays.Clock x t d)
    (large : Scale.onset (h x) (2/13) ≤ t+d) :
    Delays.Arrival x (t+d) ∧ (2/13)*bits (↑(t+d):ℝ)*bits (bits (↑(t+d):ℝ)) ≤
      PrefixRuns.count t x :=
  ef.specialize.first_run_growth e Scale.reciprocal large

theorem budget (ef : CanonicalIntervals) (k : ℕ) : RunBound k (Scale.fixedExponent k) :=
  Scale.fixed_bound ef.specialize k

theorem exclusion (ef : CanonicalIntervals) (k : ℕ) :
    Scale.fixedSearch k = none ↔ ¬Nontrivial k := Scale.fixed_exclusion ef.specialize k

end CanonicalIntervals
end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
