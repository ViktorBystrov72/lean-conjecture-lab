module

public import ConjectureLab.Orourke.RemoteRefinement
public import ConjectureLab.Orourke.RemoteVolume

/-!
# Uniform volume bounds in the entrance-normalized corridor

There are no assumed mesh properties here. The finite maximum gives both
a cover for every passing body and a constructible passing solid.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set MeasureTheory

noncomputable section

def admissible (B : Set P) := B ⊆ box ∧ IsCompact B ∧ IsConnected B ∧ passage B

def volumes : Set ℝ := { v | ∃ B, admissible B ∧ vol B = v }

def value : ℝ := sSup volumes

variable {n : ℕ}

theorem occupied_bound (hn : 0 < n) {B : Set P} (hB : admissible B) :
    vol B ≤ ((material hn).occupied B).ncard / (n : ℝ)^3 ∧
      ((material hn).occupied B).ncard ≤ countAt hn := by
  obtain ⟨hb,_,hc,hp⟩ := hB
  refine ⟨?_,le_best _ (orientations hn) (encode _ _ hb hc hp)⟩
  rw [← cover_vol hn]
  exact ENNReal.toReal_mono ((material hn).raw_compact _).measure_ne_top
    (measure_mono ((material hn).body_covered hb))

theorem bound_all (hn : 0 < n) (v : ℝ) (hv : v ∈ volumes) :
    v ≤ countAt hn / (n : ℝ)^3 := by
  obtain ⟨B,hB,rfl⟩ := hv
  obtain ⟨h₁,h₂⟩ := occupied_bound hn hB
  exact h₁.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₂) (by positivity))

theorem build (hn : 0 < n) :
    ∃ S : Set (Index n), accepted hn S ∧ S.ncard = countAt hn ∧
      admissible ((material hn).solid S) ∧ strongPassage ((material hn).solid S) ∧
      vol ((material hn).solid S) = countAt hn / ((n : ℝ)+4)^3 := by
  obtain ⟨S,hs,e⟩ := realize (material hn) (orientations hn)
  have h := decode _ _ hn hs
  exact ⟨S,hs,e,⟨(material hn).solid_inside S,(material hn).solid_compact S,
      (material hn).solid_connected hs.1,h.weaken⟩,h,by rw [solid_vol hn,e,countAt]⟩

theorem witness (hn : 0 < n) : countAt hn / ((n : ℝ)+4)^3 ∈ volumes := by
  obtain ⟨S,_,_,hs,_,e⟩ := build hn
  exact ⟨_,hs,e⟩

lemma nonempty_volumes : volumes.Nonempty := ⟨_,witness (n:=1) (by decide)⟩

lemma bounded_volumes : BddAbove volumes := ⟨_,fun _ => bound_all (n:=1) (by decide) _⟩

theorem enclosure (hn : 0 < n) :
    countAt hn / ((n : ℝ)+4)^3 ≤ value ∧ value ≤ countAt hn / (n : ℝ)^3 :=
  ⟨le_csSup bounded_volumes (witness hn),csSup_le nonempty_volumes (bound_all hn)⟩

theorem gap (hn : 0 < n) :
    countAt hn / (n : ℝ)^3 - countAt hn / ((n : ℝ)+4)^3 ≤ 72 / n :=
  RemoteGrid.enclosure_gap (by exact_mod_cast hn) (by positivity) (by exact_mod_cast count_le hn)

theorem equality_cost (hn : 0 < n) {B : Set P} (hb : admissible B) (he : vol B = value) :
    countAt hn ≤ ((material hn).occupied B).ncard + 72 * n^2 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : ((countAt hn : ℝ) - ((material hn).occupied B).ncard) / (n : ℝ)^3 ≤ 72 / n := by
    rw [sub_div]
    linarith [gap hn,(enclosure hn).1,(occupied_bound hn hb).1]
  have h₁ := (div_le_iff₀ (pow_pos hp 3)).mp h
  rw [show (72 : ℝ) / n * n^3 = 72*n^2 by field_simp] at h₁
  exact_mod_cast sub_le_iff_le_add'.mp h₁

end
end OrourkeSofa.Remote
