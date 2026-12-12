module

public import ConjectureLab.Orourke.RemoteNested

/-!
# One exact-volume compact shape and all its strict contractions

Scale a passage while keeping each rotation and using the support
height to put back the missing length of the connecting arm. This
argument preserves the original continuous time parameter.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Limit

open Set Filter Topology MeasureTheory RemoteNormalization Matrix

noncomputable section

def copyAt (r : ℝ) (B : Set P) : Set P := (fun p => r • p) '' B

def lowerShift (B : Set P) (M r : ℝ) (g : Pose) :=
  (1-r)*(M+2)*phase M (Real.sqrt 33) (low B g)

def contract (B : Set P) (M r : ℝ) (g : Pose) : Pose :=
  (g.1, r • g.2 + ![0,lowerShift B M r g,0])

variable {M r : ℝ} {B : Set P} {g : Pose}

lemma contract_cont (hc : IsCompact B) (M r : ℝ) : Continuous (contract B M r) := by
  have hph : Continuous (fun g => phase M (Real.sqrt 33) (low B g)) :=
    continuous_const.max (continuous_const.min (((low_cont hc).sub continuous_const).div_const _))
  have h : Continuous (lowerShift B M r) := continuous_const.mul hph
  have hv : Continuous (fun g : Pose => ![(0 : ℝ),lowerShift B M r g,0]) := by
    refine continuous_pi ?_
    intro i
    fin_cases i
    · exact continuous_const
    · exact h
    · exact continuous_const
  have ht : Continuous (fun g : Pose => r • g.2) := by fun_prop
  exact continuous_fst.prodMk (ht.add hv)

lemma contracted (B : Set P) (M r : ℝ) (g : Pose) (p : P) :
    world (contract B M r g) (r • p) 0 = r * world g p 0 ∧
    world (contract B M r g) (r • p) 1 = r * world g p 1 + lowerShift B M r g ∧
    world (contract B M r g) (r • p) 2 = r * world g p 2 := by
  simp [contract,world,rot_smul,Pi.smul_apply,mul_add,add_assoc,vecHead,vecTail]

lemma contraction_fits (hc : IsCompact B) (hb : B.Nonempty) (hd : diameterSqLE B 33)
    (hM : 6 ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1) (hg : g ∈ settings M B) :
    contract B M r g ∈ settings M (copyAt r B) := by
  refine ⟨hg.1,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨ex,ey,ez⟩ := contracted B M r g p
  rw [ex,ey,ez]
  obtain ⟨hx,hy,hy',hz,l,u⟩ := hg.2 p hp
  obtain ⟨lo,hi⟩ := height_bounds hc hp g
  have hw := y_width hc hb hd hg.1
  have a : 0 ≤ (1-r)*(M+2) := mul_nonneg (by linarith) (by linarith)
  obtain ⟨h₀,h₁⟩ := phase_bounds M (Real.sqrt 33) (low B g)
  unfold lowerShift
  refine ⟨(mul_le_mul_of_nonneg_left hx hr).trans (by simpa),add_nonneg
    (mul_nonneg hr hy) (mul_nonneg a h₀),?_,mul_nonneg hr hz,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left h₁ a,mul_le_mul_of_nonneg_left hy' hr]
  · rcases l with h|h
    · exact Or.inl (mul_nonneg hr h)
    · right
      rw [phase_entry (gap_length hM) (lo.trans h),mul_zero,add_zero]
      simpa using (mul_le_mul_of_nonneg_left h hr).trans (show r*1 ≤ 1 by simpa)
  · rcases u with h|h
    · left
      rw [phase_exit (gap_length hM) hw (h.trans hi),mul_one]
      linarith [mul_le_mul_of_nonneg_left h hr]
    · right
      exact (mul_le_mul_of_nonneg_left h hr).trans (by simpa)

theorem contraction_moves (hc : IsCompact B) (hb : IsConnected B) (hM : 6 ≤ M)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hm : moves M B) : moves M (copyAt r B) := by
  have hd := diameter_bound hc hb hM hm
  obtain ⟨g,t,ha,he,hw⟩ := hm
  have ht : t ∈ settings M B := by simpa using hw.somePath_mem 1
  refine ⟨contract B M r g,contract B M r t,⟨ha.1,?_⟩,?_,
    (hw.map (contract_cont hc M r).continuousOn).mono ?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    change world _ _ 0 ≤ (0 : ℝ) ∧ world _ _ 1 ≤ 1 ∧ world _ _ 2 ≤ 1
    obtain ⟨ex,ey,ez⟩ := contracted B M r g p
    rw [ex,ey,ez]
    have h : world g p 0 ≤ 0 ∧ world g p 1 ≤ 1 ∧ world g p 2 ≤ 1 := ha.2 p hp
    rw [lowerShift,phase_entry (gap_length hM) ((height_bounds hc hp g).1.trans h.2.1),
      mul_zero,add_zero]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hr h.1,
      (mul_le_mul_of_nonneg_left h.2.1 hr).trans (by simpa),
      (mul_le_mul_of_nonneg_left h.2.2 hr).trans (by simpa)⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨ex,ey,_⟩ := contracted B M r t p
    obtain ⟨hx,hy⟩ := he p hp
    rw [ex,ey,lowerShift,phase_exit (gap_length hM) (y_width hc hb.nonempty hd ht.1)
      (hy.trans (height_bounds hc hp t).2),mul_one]
    exact ⟨mul_nonneg hr hx,by linarith [mul_le_mul_of_nonneg_left hy hr]⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact contraction_fits hc hb.nonempty hd hM hr hr' hq

lemma smaller {C : Set P} (sub : C ⊆ B) (hm : moves M B) : moves M C := by
  obtain ⟨g,t,ha,he,hw⟩ := hm
  exact ⟨g,t,⟨ha.1,fun p hp => ha.2 p (sub hp)⟩,fun p hp => he p (sub hp),
    hw.mono (fun _ h => ⟨h.1,fun p hp => h.2 p (sub hp)⟩)⟩

lemma copy_volume (hc : IsCompact B) (hr : 0 < r) : vol (copyAt r B) = r^3 * vol B := by
  let D := r⁻¹ • (1 : Mat)
  have hd : D.det = (r⁻¹)^3 := by simp [D]
  have hdet : D.det ≠ 0 := by rw [hd]; positivity
  have he : copyAt r B = (toLin' D) ⁻¹' B := by
    ext x
    simp only [mem_preimage,toLin'_apply,D,smul_mulVec,one_mulVec]
    constructor
    · rintro ⟨p,hp,rfl⟩
      rwa [inv_smul_smul₀ hr.ne']
    · exact fun h => ⟨_,h,smul_inv_smul₀ hr.ne' x⟩
  rw [vol,vol,he,← Measure.map_apply (toLin' D).continuous_of_finiteDimensional.measurable
    hc.measurableSet,Real.map_matrix_volume_pi_eq_smul_volume_pi hdet,hd,smul_apply,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),inv_pow,inv_inv,
    abs_of_pos (pow_pos hr _)]

lemma ratio_exists (hr : r < 1) : ∃ k : ℕ, r ≤ ratio (2^k) := by
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (4*r/(1-r)))).exists
  have h := (div_le_iff₀ (sub_pos.mpr hr)).mp hk
  refine ⟨k,?_⟩
  rw [ratio,Nat.cast_pow,Nat.cast_ofNat]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

lemma core_moves (f : (i : ℕ) → Stage i) (hr : 0 ≤ r) (hr' : r < 1) (hM : 6 ≤ M) :
    moves M (copyAt r (core f)) := by
  obtain ⟨k,hk⟩ := ratio_exists hr'
  let hn := level_pos k
  let s := f k
  have hq := (material hn).solid_compact s.val
  have ht := (material hn).solid_connected s.property.1.1
  have hd := decode (material hn) (orientations hn) hn s.property.1
  have hm := change_length hq ht (by norm_num : (6:ℝ) ≤ 7) hM ((seven _).mpr hd.weaken)
  have hp : 0 < ratio (2^k) := by unfold ratio; positivity
  have h := contraction_moves hq ht hM (div_nonneg hr hp.le) ((div_le_one hp).mpr hk) hm
  refine smaller ?_ h
  rintro _ ⟨p,hp',rfl⟩
  refine ⟨ratio (2^k) • p,⟨p,core_subset f k hp',rfl⟩,?_⟩
  change (r / ratio (2^k)) • ratio (2^k) • p = r • p
  rw [smul_smul,div_mul_cancel₀ _ hp.ne']

lemma series_value : value = 6 - ∑' k, Discrete.summand k := by
  rw [Discrete.summand_eq]
  exact exact_series.2.2

lemma copy_volume_nonneg (hc : IsCompact B) (hb : IsConnected B) (hr : 0 ≤ r) :
    vol (copyAt r B) = r^3 * vol B := by
  rcases hr.eq_or_lt with e|h
  · subst r
    have he : copyAt 0 B = {0} := by
      simp only [copyAt,zero_smul]
      exact hb.nonempty.image_const _
    simp [he,vol]
  · exact copy_volume hc h

/-- All strict contractions of a single compact connected
set with volume exactly the series admit ordinary strong passages. -/
theorem homothetic_family :
    ∃ B : Set P, B ⊆ box ∧ IsCompact B ∧ IsConnected B ∧
      vol B = 6 - ∑' k, Discrete.summand k ∧
      ∀ r : ℝ, 0 ≤ r → r < 1 → IsCompact (copyAt r B) ∧ IsConnected (copyAt r B) ∧
        vol (copyAt r B) = r^3 * (6 - ∑' k, Discrete.summand k) ∧
        ∀ M : ℝ, 6 ≤ M → travelsStrong M (copyAt r B) := by
  obtain ⟨f,hf⟩ := branch
  have he := (core_volume f hf).trans series_value
  refine ⟨core f,core_inside f,core_compact f,core_connected f hf,he,?_⟩
  intro r hr hr'
  have h : Continuous (fun p : P => r • p) := by fun_prop
  refine ⟨(core_compact f).image h,(core_connected f hf).image _ h.continuousOn,?_,
    fun _ hM => (to_physical hM (core_moves f hr hr' hM)).strong⟩
  rw [copy_volume_nonneg (core_compact f) (core_connected f hf) hr,he]

/-- Every volume strictly below the upper endpoint is realized,
including zero. The same copy works for all separations at least six. -/
theorem every_smaller_volume {v : ℝ} (h₀ : 0 ≤ v) (hv : v < 6 - ∑' k, Discrete.summand k) :
    ∃ B, IsCompact B ∧ IsConnected B ∧ vol B = v ∧
      ∀ M : ℝ, 6 ≤ M → travelsStrong M B := by
  let V := 6 - ∑' k, Discrete.summand k
  let f : ℝ → ℝ := fun r => r^3 * V
  have hc : Continuous f := by unfold f; fun_prop
  have hm : v ∈ Ico (f 0) (f 1) := by simpa only [f,zero_pow (by decide : 3 ≠ 0),
    zero_mul,one_pow,one_mul,mem_Ico] using And.intro h₀ hv
  obtain ⟨r,hr,he⟩ := intermediate_value_Ico zero_le_one hc.continuousOn hm
  obtain ⟨B,_,_,_,_,hb⟩ := homothetic_family
  obtain ⟨c,b,e,m⟩ := hb r hr.1 hr.2
  exact ⟨_,c,b,e.trans he,m⟩

theorem volume_interval (hM : 6 ≤ M) :
    Ico 0 (6 - ∑' k, Discrete.summand k) ⊆ physicalVolumes M ∧
    physicalVolumes M ⊆ Icc 0 (6 - ∑' k, Discrete.summand k) := by
  constructor
  · intro v hv
    obtain ⟨B,c,b,e,m⟩ := every_smaller_volume hv.1 hv.2
    exact ⟨B,c,b,(m M hM).weaken,e⟩
  · rintro _ ⟨B,c,b,m,rfl⟩
    exact ⟨ENNReal.toReal_nonneg,Discrete.integer_upper hM c b m⟩

end
end OrourkeSofa.Remote.Limit
