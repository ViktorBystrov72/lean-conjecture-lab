module

public import ConjectureLab.Orourke.RemoteLength
public import ConjectureLab.Orourke.RemoteOrigin
public import ConjectureLab.Orourke.RemoteEquality

/-!
# Exact volume for all distant turns in signed quaternion coordinates

Material axes are taken parallel to the initial world axes. No bound on
the size or location of the initial compact body occurs in the theorem.
The same sequence of solids works simultaneously for every M ≥ 6.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set Filter Topology RemoteGrid

noncomputable section

def allowed (M : ℝ) (B : Set P) := IsCompact B ∧ IsConnected B ∧ moves M B
def passingVolumes (M : ℝ) : Set ℝ := {v | ∃ B, allowed M B ∧ vol B = v}
def distantSeries : ℝ := 6 - ∑' k, term A k

variable {B : Set P} {M : ℝ}

theorem in_box_model (hM : 6 ≤ M) (h : allowed M B) :
    admissible (recenter B (supportMin B)) := by
  obtain ⟨hc,hb,hm⟩ := h
  have h₇ := change_length hc hb hM (by norm_num : (6:ℝ) ≤ 7) hm
  exact ⟨support_inside hc hb hM hm,recenter_compact hc _,recenter_connected hb _,
    (seven _).mp (recenter_moves h₇ _)⟩

theorem from_box_model (hM : 6 ≤ M) (h : admissible B) : allowed M B := by
  obtain ⟨_,hc,hb,hm⟩ := h
  exact ⟨hc,hb,change_length hc hb (by norm_num : (6:ℝ) ≤ 7) hM ((seven _).mpr hm)⟩

theorem volumes_eq (hM : 6 ≤ M) : passingVolumes M = volumes := by
  ext v
  constructor
  · rintro ⟨B,h,rfl⟩
    exact ⟨_,in_box_model hM h,recenter_vol _ _⟩
  · rintro ⟨B,h,rfl⟩
    exact ⟨_,from_box_model hM h,rfl⟩

theorem universal (hM : 6 ≤ M) (h : allowed M B) : vol B ≤ distantSeries := by
  have e := sharp_bound (in_box_model hM h)
  rwa [recenter_vol] at e

theorem exact_value (hM : 6 ≤ M) : sSup (passingVolumes M) = distantSeries := by
  rw [volumes_eq hM]
  exact exact_series.2.2

theorem sharp_finite (hM : 6 ≤ M) {n : ℕ} (hn : 0 < n) :
    countAt hn / ((n : ℝ)+4)^3 ≤ sSup (passingVolumes M) ∧
      sSup (passingVolumes M) ≤ countAt hn / (n : ℝ)^3 := by
  rw [volumes_eq hM]
  exact enclosure hn

theorem necessary_and_sufficient (hM : 6 ≤ M) (h : allowed M B) :
    vol B = distantSeries ↔ ∀ n (hn : 0 < n),
      countAt hn ≤ ((material hn).occupied (recenter B (supportMin B))).ncard + 72*n^2 := by
  rw [← equality_iff (in_box_model hM h),recenter_vol,exact_series.2.2]
  rfl

theorem passing_sequence : ∃ B : ℕ → Set P,
    (∀ k, IsCompact (B k) ∧ IsConnected (B k) ∧ vol (B k) = innerVolume A k ∧
      ∀ M : ℝ, 6 ≤ M → clears M (B k)) ∧
    Tendsto (fun k => vol (B k)) atTop (𝓝 distantSeries) := by
  obtain ⟨B,hb,ht⟩ := approaching
  refine ⟨B,?_,ht⟩
  intro k
  obtain ⟨⟨_,hc,hk,_⟩,hs,e⟩ := hb k
  exact ⟨hc,hk,e,fun _ hM => change_strong hc hk (by norm_num : (6:ℝ) ≤ 7) hM
    ((strong_seven _).mpr hs)⟩

theorem sharp_remainder (k : ℕ) :
    0 ≤ (6 - ∑ i ∈ Finset.range k, term A i) - distantSeries ∧
      (6 - ∑ i ∈ Finset.range k, term A i) - distantSeries ≤ 72 / 2^k := by
  rw [distantSeries,← exact_series.2.2]
  exact remainder_bound k

end
end OrourkeSofa.Remote
