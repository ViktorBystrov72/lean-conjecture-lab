import ConjectureLab.Orourke.RemoteLength

/-!
# Lengthening an existing passage of a body of small diameter

The application uses three knot positions from Bolt's free-end witness.
Its passage at separation four and the coordinate bounds on its material
are inputs. The auxiliary checker in this folder reads the published mesh.
-/

namespace OrourkeSofa.BoltExtension

open Set Remote Translation RemoteNormalization

noncomputable section

variable {B : Set P} {M N D : ℝ} {g : Pose}

/-- The three stock-box bounds suffice even after rounding the diameter up. -/
theorem mesh_diameter
    (bounds : ∀ p ∈ B, p 0 ∈ Icc (-838859/262144 : ℝ) 0 ∧
      p 1 ∈ Icc (0 : ℝ) 1 ∧ p 2 ∈ Icc (0 : ℝ) 1) :
    diameterSqLE B ((7/2 : ℝ)^2) := by
  intro x hx y hy
  obtain ⟨⟨xl,xr⟩,⟨xb,xt⟩,⟨xf,xg⟩⟩ := bounds x hx
  obtain ⟨⟨yl,yr⟩,⟨yb,yt⟩,⟨yf,yg⟩⟩ := bounds y hy
  have a : (y 0-x 0)^2 ≤ (838859/262144 : ℝ)^2 := by
    apply sq_le_sq' <;> linarith
  have b : (y 1-x 1)^2 ≤ (1 : ℝ)^2 := by
    apply sq_le_sq' <;> linarith
  have c : (y 2-x 2)^2 ≤ (1 : ℝ)^2 := by
    apply sq_le_sq' <;> linarith
  unfold sqDist
  linarith only [a,b,c]

theorem height_span (hc : IsCompact B) (hb : B.Nonempty)
    (hd : diameterSqLE B (D^2)) (pos : 0 ≤ D) (hg : g.1 ∈ face) :
    high B g - low B g ≤ D := by
  obtain ⟨a,ha,h₁⟩ := low_point hc hb g
  obtain ⟨b,hb',h₂⟩ := high_point hc hb g
  rw [← h₁,← h₂]
  have he := hd a ha b hb'
  rw [← rigid hg a b,sqDist] at he
  apply le_of_sq_le_sq _ pos
  linarith only [he,sq_nonneg (world g b 0-world g a 0),
    sq_nonneg (world g b 2-world g a 2)]

def shift (B : Set P) (M N D : ℝ) (g : Pose) : Pose :=
  (g.1, ![g.2 0,g.2 1 + phase M D (low B g) * (N-M),g.2 2])

theorem shift_cont (hc : IsCompact B) (M N D : ℝ) : Continuous (shift B M N D) := by
  have hph : Continuous (fun g => phase M D (low B g)) :=
    continuous_const.max (continuous_const.min (((low_cont hc).sub continuous_const).div_const _))
  refine continuous_fst.prodMk (continuous_pi ?_)
  intro i
  fin_cases i
  · change Continuous (fun g : Pose => g.2 0)
    exact (continuous_apply 0).comp continuous_snd
  · exact ((continuous_apply 1).comp continuous_snd).add (hph.mul continuous_const)
  · change Continuous (fun g : Pose => g.2 2)
    exact (continuous_apply 2).comp continuous_snd

theorem shifted_y (B : Set P) (M N D : ℝ) (g : Pose) (p : P) :
    world (shift B M N D g) p 1 = world g p 1 + phase M D (low B g)*(N-M) := by
  change rot g.1 p 1 + (g.2 1 + _) = (rot g.1 p 1 + g.2 1) + _
  exact (add_assoc _ _ _).symm

theorem legal (hc : IsCompact B) (hb : B.Nonempty) (hd : diameterSqLE B (D^2))
    (pos : 0 ≤ D) (gap : D < M) (grow : M ≤ N) (hg : g ∈ settings M B) :
    shift B M N D g ∈ settings N B := by
  have span := height_span hc hb hd pos hg.1
  obtain ⟨h₀,h₁⟩ := phase_bounds M D (low B g)
  refine ⟨hg.1,?_⟩
  intro p hp
  obtain ⟨lo,hi⟩ := height_bounds hc hp g
  obtain ⟨hx,hy,hz,hw,l,u⟩ := hg.2 p hp
  rw [shifted_y]
  refine ⟨hx,add_nonneg hy (mul_nonneg h₀ (sub_nonneg.mpr grow)),?_,hw,?_,?_⟩
  · linarith only [hz,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr grow)]
  · rcases l with l|l
    · exact Or.inl l
    · right
      rwa [phase_entry gap (lo.trans l),zero_mul,add_zero]
  · rcases u with u|u
    · left
      rw [phase_exit gap span (u.trans hi),one_mul]
      linarith only [u]
    · exact Or.inr u

/-- The same pose map works at every return to either turn. -/
theorem lengthen (hc : IsCompact B) (hb : B.Nonempty) (hd : diameterSqLE B (D^2))
    (pos : 0 ≤ D) (gap : D < M) (grow : M ≤ N) (hm : moves M B) : moves N B := by
  obtain ⟨g,h,ha,hz,hw⟩ := hm
  have hh : h ∈ settings M B := by simpa using hw.somePath_mem 1
  refine ⟨shift B M N D g,shift B M N D h,⟨ha.1,?_⟩,?_,
    (hw.map (shift_cont hc M N D).continuousOn).mono ?_⟩
  · intro p hp
    obtain ⟨hx,hy,hw'⟩ := ha.2 p hp
    refine ⟨hx,?_,hw'⟩
    change world (shift B M N D g) p 1 ≤ 1
    change world g p 1 ≤ 1 at hy
    rwa [shifted_y,phase_entry gap ((height_bounds hc hp g).1.trans hy),zero_mul,add_zero]
  · intro p hp
    obtain ⟨hx,hy⟩ := hz p hp
    refine ⟨hx,?_⟩
    rw [shifted_y,phase_exit gap (height_span hc hb hd pos hh.1)
      (hy.trans (height_bounds hc hp h).2),one_mul]
    linarith only [hy]
  · rintro _ ⟨v,hv,rfl⟩
    exact legal hc hb hd pos gap grow hv

theorem free_witness (hc : IsCompact B) (hb : IsConnected B)
    (bounds : ∀ p ∈ B, p 0 ∈ Icc (-838859/262144 : ℝ) 0 ∧
      p 1 ∈ Icc (0 : ℝ) 1 ∧ p 2 ∈ Icc (0 : ℝ) 1)
    (hm : moves 4 B) (hN : 4 ≤ N) : moves N B :=
  lengthen hc hb.nonempty (mesh_diameter bounds) (by norm_num) (by norm_num) hN hm

theorem volume_floor : (1929463 : ℚ)/1000000 < 208548717602189011/108086391056891904 := by
  norm_num

#print axioms mesh_diameter
#print axioms height_span
#print axioms shift_cont
#print axioms shifted_y
#print axioms legal
#print axioms lengthen
#print axioms free_witness
#print axioms volume_floor

end
end OrourkeSofa.BoltExtension
