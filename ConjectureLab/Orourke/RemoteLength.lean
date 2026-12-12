module

public import ConjectureLab.Orourke.RemoteDiameter
public import ConjectureLab.Orourke.RemoteNormalization

/-!
# Moving the second elbow without changing any rotation

The map acts on the entire pose space. On allowed poses it works
regardless of the number of changes of direction in the original path.
It preserves the optional strong exit condition.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set Translation RemoteNormalization

noncomputable section

variable {B : Set P} {M N : ℝ} {g : Pose}

lemma gap_length (hM : 6 ≤ M) : Real.sqrt 33 < M :=
  lt_of_lt_of_le (by norm_num [Real.sqrt_lt]) hM

lemma y_width (hc : IsCompact B) (hb : B.Nonempty) (hd : diameterSqLE B 33)
    (hg : g.1 ∈ face) : high B g - low B g ≤ Real.sqrt 33 := by
  obtain ⟨a,ha,h₁⟩ := low_point hc hb g
  obtain ⟨b,hb',h₂⟩ := high_point hc hb g
  rw [← h₁,← h₂]
  have he := hd a ha b hb'
  rw [← rigid hg a b,sqDist] at he
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)]
  linarith [sq_nonneg (world g b 0-world g a 0),sq_nonneg (world g b 2-world g a 2)]

def heightChange (B : Set P) (M N : ℝ) (g : Pose) :=
  -low B g + phase M (Real.sqrt 33) (low B g) * (N+2-(high B g - low B g))

def relocate (B : Set P) (M N : ℝ) (g : Pose) : Pose :=
  (g.1, ![g.2 0,g.2 1 + heightChange B M N g,g.2 2])

lemma relocate_cont (hc : IsCompact B) (M N : ℝ) : Continuous (relocate B M N) := by
  have hph : Continuous (fun g => phase M (Real.sqrt 33) (low B g)) :=
    continuous_const.max (continuous_const.min (((low_cont hc).sub continuous_const).div_const _))
  have h : Continuous (heightChange B M N) :=
    (low_cont hc).neg.add (hph.mul (continuous_const.sub ((high_cont hc).sub (low_cont hc))))
  refine continuous_fst.prodMk (continuous_pi ?_)
  intro i
  fin_cases i
  · change Continuous (fun g : Pose => g.2 0)
    exact (continuous_apply 0).comp continuous_snd
  · exact ((continuous_apply 1).comp continuous_snd).add h
  · change Continuous (fun g : Pose => g.2 2)
    exact (continuous_apply 2).comp continuous_snd

lemma new_height (B : Set P) (M N : ℝ) (g : Pose) (p : P) :
    world (relocate B M N g) p 1 = world g p 1 - low B g +
      phase M (Real.sqrt 33) (low B g) * (N+2-(high B g - low B g)) := by
  change rot g.1 p 1 + (g.2 1 + heightChange B M N g) = (rot g.1 p 1 + g.2 1) - _ + _
  unfold heightChange
  ring

theorem relocated (hc : IsCompact B) (hb : B.Nonempty) (hd : diameterSqLE B 33)
    (hM : 6 ≤ M) (hN : 6 ≤ N) (hg : g ∈ settings M B) :
    relocate B M N g ∈ settings N B := by
  have hspan := y_width hc hb hd hg.1
  obtain ⟨a,ha,ea⟩ := low_point hc hb g
  obtain ⟨b,hb',eb⟩ := high_point hc hb g
  have hlo : 0 ≤ low B g := ea ▸ (hg.2 a ha).2.1
  have hhi : high B g ≤ M+2 := eb ▸ (hg.2 b hb').2.2.1
  have room : 0 ≤ N+2-(high B g-low B g) := by linarith [gap_length hN]
  obtain ⟨h₀,h₁⟩ := phase_bounds M (Real.sqrt 33) (low B g)
  refine ⟨hg.1,?_⟩
  intro p hp
  obtain ⟨lo,hi⟩ := height_bounds hc hp g
  obtain ⟨hx,_,_,hz,l,u⟩ := hg.2 p hp
  rw [new_height]
  refine ⟨hx,add_nonneg (sub_nonneg.mpr lo) (mul_nonneg h₀ room),?_,hz,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right h₁ room]
  · rcases l with l|l
    · exact Or.inl l
    · right
      rw [phase_entry (gap_length hM) (lo.trans l),zero_mul]
      linarith
  · rcases u with u|u
    · left
      rw [phase_exit (gap_length hM) hspan (u.trans hi),one_mul]
      linarith
    · exact Or.inr u

lemma relocated_entry (hc : IsCompact B) (hM : 6 ≤ M) (N : ℝ)
    (hg : g ∈ settings M B) (he : entry B g) : entry B (relocate B M N g) := by
  refine ⟨he.1,?_⟩
  intro p hp
  obtain ⟨hx,hy,hz⟩ := he.2 p hp
  refine ⟨hx,?_,hz⟩
  change world (relocate B M N g) p 1 ≤ 1
  change world g p 1 ≤ 1 at hy
  have hlo := (height_bounds hc hp g).1.trans hy
  obtain ⟨a,ha,ea⟩ := low_point hc ⟨p,hp⟩ g
  rw [new_height,phase_entry (gap_length hM) hlo,zero_mul]
  linarith [(hg.2 a ha).2.1]

lemma relocated_exit (hc : IsCompact B) (hd : diameterSqLE B 33) (hM : 6 ≤ M) (N : ℝ)
    (hg : g ∈ settings M B) (he : leaves M B g) : leaves N B (relocate B M N g) := by
  intro p hp
  obtain ⟨hx,hy⟩ := he p hp
  refine ⟨hx,?_⟩
  have hi := hy.trans (height_bounds hc hp g).2
  obtain ⟨a,ha,ea⟩ := high_point hc ⟨p,hp⟩ g
  rw [new_height,phase_exit (gap_length hM) (y_width hc ⟨p,hp⟩ hd hg.1) hi,one_mul]
  linarith [(hg.2 a ha).2.2.1]

theorem change_length (hc : IsCompact B) (hb : IsConnected B) (hM : 6 ≤ M) (hN : 6 ≤ N)
    (hm : moves M B) : moves N B := by
  have hd := diameter_bound hc hb hM hm
  obtain ⟨g,h,ha,hz,hw⟩ := hm
  have hg : g ∈ settings M B := by simpa using hw.somePath_mem 0
  have hh : h ∈ settings M B := by simpa using hw.somePath_mem 1
  refine ⟨_,_,relocated_entry hc hM N hg ha,relocated_exit hc hd hM N hh hz,
    (hw.map (relocate_cont hc M N).continuousOn).mono ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact relocated hc hb.nonempty hd hM hN hv

theorem change_strong (hc : IsCompact B) (hb : IsConnected B) (hM : 6 ≤ M) (hN : 6 ≤ N)
    (hm : clears M B) : clears N B := by
  have hd := diameter_bound hc hb hM hm.moves
  obtain ⟨g,h,ha,hz,hs,hw⟩ := hm
  have hg : g ∈ settings M B := by simpa using hw.somePath_mem 0
  have hh : h ∈ settings M B := by simpa using hw.somePath_mem 1
  refine ⟨_,_,relocated_entry hc hM N hg ha,relocated_exit hc hd hM N hh hz,hs,
    (hw.map (relocate_cont hc M N).continuousOn).mono ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact relocated hc hb.nonempty hd hM hN hv

theorem stabilized (hc : IsCompact B) (hb : IsConnected B) (hM : 6 ≤ M) (hN : 6 ≤ N) :
    moves M B ↔ moves N B := ⟨change_length hc hb hM hN,change_length hc hb hN hM⟩

end
end OrourkeSofa.Remote
