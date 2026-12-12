module

public import ConjectureLab.Orourke.RemoteFirst
public import ConjectureLab.Orourke.RemoteBounds

/-!
# The exact series and a sequence of ordinary passages

This file uses the signed quaternion pose model and the explicit corridor
at separation 7 in RemoteSpace.lean. There are no input hypotheses about
the supremum, the counts, an optimum, or the regularity of a motion.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set RemoteGrid Filter Topology

noncomputable section

lemma level_pos (k : ℕ) : 0 < (2:ℕ)^k := by positivity

/-- Dyadic indexing. A k is the coefficient with subscript 2^k in the paper. -/
def A (k : ℕ) := countAt (level_pos k)

lemma initial : A 0 = 6 := first_count

lemma refine_step (k : ℕ) : A (k+1) ≤ 8 * A k := by
  unfold A
  simp only [pow_succ']
  exact refinement (level_pos k)

lemma cap (k : ℕ) : A k ≤ 6 * ((2:ℕ)^k)^3 := count_le (level_pos k)

lemma cover (k : ℕ) (v : ℝ) (hv : v ∈ volumes) : v ≤ outer A k := by
  simpa only [outer,A,Nat.cast_pow,Nat.cast_ofNat] using bound_all (level_pos k) v hv

lemma construct (k : ℕ) : ∃ S : Set (Index (2^k)),
    accepted (level_pos k) S ∧ S.ncard = A k ∧
    admissible ((material (level_pos k)).solid S) ∧
    strongPassage ((material (level_pos k)).solid S) ∧
    vol ((material (level_pos k)).solid S) = innerVolume A k := by
  simpa only [A,innerVolume,Nat.cast_pow,Nat.cast_ofNat] using build (level_pos k)

lemma inside (k : ℕ) : innerVolume A k ∈ volumes := by
  obtain ⟨_,_,_,h,_,e⟩ := construct k
  exact ⟨_,h,e⟩

theorem exact_series : HasSum (term A) (6 - value) ∧
    Tendsto (innerVolume A) atTop (𝓝 value) ∧ value = 6 - ∑' k, term A k :=
  series A volumes initial refine_step cap cover inside

theorem finite_error (k : ℕ) :
    innerVolume A k ≤ value ∧ value ≤ outer A k ∧
    outer A k - value ≤ 72 / 2^k ∧ value - innerVolume A k ≤ 72 / 2^k := by
  have lo : innerVolume A k ≤ value := le_csSup bounded_volumes (inside k)
  have hi : value ≤ outer A k := csSup_le nonempty_volumes (cover k)
  exact ⟨lo,hi,two_errors A value k (cap k) lo hi⟩

theorem remainder_bound (k : ℕ) :
    0 ≤ (6 - ∑ i ∈ Finset.range k, term A i) - value ∧
      (6 - ∑ i ∈ Finset.range k, term A i) - value ≤ 72 / 2^k := by
  rw [partial_sum A initial refine_step, sub_sub_cancel]
  exact ⟨sub_nonneg.mpr (finite_error k).2.1,(finite_error k).2.2.1⟩

theorem approaching : ∃ B : ℕ → Set P,
    (∀ k, admissible (B k) ∧ strongPassage (B k) ∧ vol (B k) = innerVolume A k) ∧
    Tendsto (fun k => vol (B k)) atTop (𝓝 (6 - ∑' k, term A k)) := by
  choose S h using construct
  let B := fun k => (material (level_pos k)).solid (S k)
  have e : (fun k => vol (B k)) = innerVolume A := funext (fun k => (h k).2.2.2.2)
  refine ⟨B,fun k => (h k).2.2,?_⟩
  rw [e,← exact_series.2.2]
  exact exact_series.2.1

theorem sharp_bound {B : Set P} (hb : admissible B) : vol B ≤ 6 - ∑' k, term A k := by
  rw [← exact_series.2.2]
  exact le_csSup bounded_volumes ⟨B,hb,rfl⟩

end
end OrourkeSofa.Remote
