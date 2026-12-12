module

public import ConjectureLab.Orourke.RemoteDiameter
public import ConjectureLab.Orourke.RemoteVolume

/-!
# Translating material coordinates into the entrance box

Recentring the material has no effect on its volume. A compensating
translation, continuous in the current rotation, preserves the position
of each material point throughout the passage.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set MeasureTheory

noncomputable section

def recenter (B : Set P) (d : P) := (fun p => p-d) '' B

def adjust (d : P) (g : Pose) : Pose := (g.1,rot g.1 d + g.2)

lemma recenter_vol (B : Set P) (d : P) : vol (recenter B d) = vol B := by
  rw [vol,recenter,image_sub_right,measure_preimage_add_right,vol]

lemma adjust_cont (d : P) : Continuous (adjust d) := by
  refine continuous_fst.prodMk (continuous_pi ?_)
  exact fun i => pose_coord d i

lemma adjust_point {g : Pose} (hg : g.1 ∈ face) (d x : P) :
    world (adjust d g) (x-d) = world g x := by
  change rot g.1 (x-d) + (rot g.1 d + g.2) = rot g.1 x + g.2
  rw [← rot_diff hg,← add_assoc,sub_add_cancel]

variable {M : ℝ} {B : Set P}

lemma recenter_moves (hm : moves M B) (d : P) : moves M (recenter B d) := by
  obtain ⟨g,h,ha,hz,hw⟩ := hm
  have hg : g ∈ settings M B := by simpa using hw.somePath_mem 0
  have hh : h ∈ settings M B := by simpa using hw.somePath_mem 1
  refine ⟨adjust d g,adjust d h,⟨ha.1,?_⟩,?_,(hw.map (adjust_cont d).continuousOn).mono ?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    change world (adjust d g) (p-d) 0 ≤ 0 ∧ world (adjust d g) (p-d) 1 ≤ 1 ∧
      world (adjust d g) (p-d) 2 ≤ 1
    rw [adjust_point hg.1]
    exact ha.2 p hp
  · rintro _ ⟨p,hp,rfl⟩
    rw [adjust_point hh.1]
    exact hz p hp
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨hv.1,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    rw [adjust_point hv.1]
    exact hv.2 p hp

def supportMin (B : Set P) : P := minimum B north

lemma support_inside (hc : IsCompact B) (hb : IsConnected B) (hM : 6 ≤ M) (hm : moves M B) :
    recenter B (supportMin B) ⊆ box := by
  have hd := first_diameter hc hb hM hm
  obtain ⟨g,_,hg,_,hw⟩ := hm
  have hn := entry_narrow (show g ∈ settings M B by simpa using hw.somePath_mem 0) hg
  rintro _ ⟨x,hx,rfl⟩
  apply (in_box _).mpr
  intro k
  obtain ⟨p,hp⟩ := attained_min hc hb.nonempty north k
  rw [north_rot] at hp
  change 0 ≤ x k - minimum B north k ∧ x k - minimum B north k ≤ _
  constructor
  · have h := (bounds hc hx north k).1
    rw [north_rot] at h
    exact sub_nonneg.mpr h
  · rw [← hp]
    obtain ⟨hy,hz⟩ := hn x hx p p.property
    have h₀ := horizontal_bound (hd p p.property x hx)
    fin_cases k <;> norm_num [side]
    · exact sub_le_iff_le_add.mp h₀.le
    · exact sub_le_iff_le_add.mp (abs_le.mp hy).2
    · exact sub_le_iff_le_add.mp (abs_le.mp hz).2

lemma recenter_compact (hc : IsCompact B) (d : P) : IsCompact (recenter B d) :=
  hc.image (continuous_id.sub continuous_const)

lemma recenter_connected (hb : IsConnected B) (d : P) : IsConnected (recenter B d) :=
  hb.image (fun x => x-d) (continuous_id.sub continuous_const).continuousOn

end
end OrourkeSofa.Remote
