module

public import ConjectureLab.Orourke.RemoteResult
public import ConjectureLab.Orourke.RemoteCount

/-!
# A series of finite integer calculations for O'Rourke's distant turns

The inputs to the coefficient function are natural numbers. A finite
enumeration computes each coefficient. The supremum ranges over all
compact connected bodies and paths of proper Euclidean placements.
The same finite witness supplies the universal upper and attainable
lower bounds. No compactness assumption on the family of paths is used.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Discrete

open Set Filter Topology RemoteGrid

noncomputable section

/-- Index zero denotes the first subtracted term. -/
def summand (k : ℕ) : ℝ := digit k / (8:ℝ)^(k+1)

theorem dyadic_eq : dyadic = A := funext (fun k => integer_count (level_pos k))

theorem base_count : coefficient 1 = 6 := (integer_count (by decide : 0 < 1)).trans first_count

theorem integer_refinement {n : ℕ} (hn : 0 < n) : coefficient (2*n) ≤ 8 * coefficient n := by
  rw [integer_count hn,integer_count (twice_pos hn)]
  exact refinement hn

lemma summand_eq : summand = term A := by
  funext k
  rw [summand,digit,dyadic_eq]
  rfl

variable {M : ℝ}

theorem integer_enclosure (hM : 6 ≤ M) {n : ℕ} (hn : 0 < n) :
    coefficient n / ((n : ℝ)+4)^3 ≤ sSup (physicalVolumes M) ∧
    sSup (physicalVolumes M) ≤ coefficient n / (n : ℝ)^3 ∧
    coefficient n / (n : ℝ)^3 - coefficient n / ((n : ℝ)+4)^3 ≤ 72/n := by
  rw [integer_count hn]
  exact ⟨(physical_enclosure hM hn).1,(physical_enclosure hM hn).2,gap hn⟩

theorem integer_witness {n : ℕ} (hn : 0 < n) :
    ∃ S : Finset (Index n), success S ∧ S.card = coefficient n ∧
      IsCompact ((material hn).solid S) ∧ IsConnected ((material hn).solid S) ∧
      vol ((material hn).solid S) = coefficient n / ((n : ℝ)+4)^3 ∧
      ∀ M : ℝ, 6 ≤ M → travelsStrong M ((material hn).solid S) := by
  obtain ⟨S,h,hc,hs⟩ := physical_witness hn
  rw [integer_count hn]
  refine ⟨S.toFinite.toFinset,?_,(S.ncard_eq_toFinset_card S.toFinite).symm.trans hc,?_⟩
  · rw [success_iff hn,S.toFinite.coe_toFinset]
    exact h
  · rw [S.toFinite.coe_toFinset]
    exact hs

theorem integer_upper (hM : 6 ≤ M) {B : Set P} (hc : IsCompact B) (hb : IsConnected B)
    (hm : travels M B) : vol B ≤ 6 - ∑' k, summand k := by
  rw [summand_eq]
  exact physical_upper hM hc hb hm

theorem integer_sequence : ∃ B : ℕ → Set P,
    (∀ k, IsCompact (B k) ∧ IsConnected (B k) ∧
      vol (B k) = coefficient (2^k) / ((2:ℝ)^k+4)^3 ∧
      ∀ M : ℝ, 6 ≤ M → travelsStrong M (B k)) ∧
    Tendsto (fun k => vol (B k)) atTop (𝓝 (6 - ∑' k, summand k)) := by
  rw [summand_eq]
  obtain ⟨B,h,t⟩ := physical_sequence
  refine ⟨B,fun k => ⟨(h k).1,(h k).2.1,?_,(h k).2.2.2⟩,t⟩
  rw [integer_count (level_pos k)]
  exact (h k).2.2.1

theorem integer_series (hM : 6 ≤ M) :
    HasSum summand (6 - sSup (physicalVolumes M)) ∧
    sSup (physicalVolumes M) = 6 - ∑' k, summand k ∧
    sSup (physicalStrongVolumes M) = 6 - ∑' k, summand k := by
  rw [summand_eq]
  refine ⟨?_,physical_value hM,physical_strong_value hM⟩
  rw [physical_eq hM,volumes_eq hM]
  exact exact_series.1

theorem integer_lub (hM : 6 ≤ M) :
    IsLUB (physicalVolumes M) (6 - ∑' k, summand k) := by
  rw [← (integer_series hM).2.1,physical_eq hM,volumes_eq hM]
  exact isLUB_csSup nonempty_volumes bounded_volumes

theorem certified_error (hM : 6 ≤ M) (k : ℕ) :
    0 ≤ (6 - ∑ i ∈ Finset.range k, summand i) - sSup (physicalVolumes M) ∧
    (6 - ∑ i ∈ Finset.range k, summand i) - sSup (physicalVolumes M) ≤ 72 / 2^k ∧
    sSup (physicalVolumes M) - coefficient (2^k) / ((2:ℝ)^k+4)^3 ≤ 72 / 2^k := by
  rw [summand_eq,integer_count (level_pos k)]
  refine ⟨(physical_error hM k).1,(physical_error hM k).2,?_⟩
  rw [physical_eq hM,volumes_eq hM]
  exact (finite_error k).2.2.2

theorem integer_equality (hM : 6 ≤ M) {B : Set P} (hc : IsCompact B) (hb : IsConnected B)
    {g t : MatrixPose} (ha : enters B g) (hz : exits M B t) (hw : JoinedIn (legal M B) g t) :
    vol B = sSup (physicalVolumes M) ↔
      ∀ n (hn : 0 < n), coefficient n ≤
        ((material hn).occupied (recenter (rotated g.1 B) (supportMin (rotated g.1 B)))).ncard +
          72*n^2 := by
  rw [physical_equality hM hc hb ha hz hw]
  exact forall_congr' (fun n => forall_congr' (fun hn => by rw [integer_count hn]))

end
end OrourkeSofa.Remote.Discrete
