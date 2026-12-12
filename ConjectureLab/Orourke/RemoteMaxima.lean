module

public import ConjectureLab.Orourke.RemoteRelaxed

/-!
# An integer tree parametrizing all normalized relaxed maximizers

There is no comparison with the unknown real volume in the definition
of a node or link. An infinite branch automatically meets the stronger
volume threshold used to construct a branch in RemoteNested.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Limit

open Set Filter Topology MeasureTheory RemoteGrid

variable {n m : ℕ}

/-- The tests at a single finite level involve only integers. -/
def nearBest (S : Finset (Index n)) : Prop :=
  Discrete.success S ∧ Discrete.coefficient n ≤ S.card + 72*n^2

def childOf (i : Index n) (j : Index m) : Prop :=
  ∀ a, (j a).val / 2 = (i a).val

def adjacent (S : Finset (Index n)) (T : Finset (Index m)) : Prop :=
  ∀ i : Index n, i ∈ S ↔ ∃ j ∈ T, childOf i j

instance (S : Finset (Index n)) : Decidable (nearBest S) := by
  unfold nearBest; infer_instance
instance (i : Index n) (j : Index m) : Decidable (childOf i j) := by
  unfold childOf; infer_instance
instance (S : Finset (Index n)) (T : Finset (Index m)) : Decidable (adjacent S T) := by
  unfold adjacent; infer_instance

abbrev Code := (k : ℕ) → Finset (Index (2^k))

def codeOK (f : Code) : Prop := ∀ k, nearBest (f k) ∧ adjacent (f k) (f (k+1))

noncomputable section

def rawAt (f : Code) (k : ℕ) := (material (level_pos k)).raw (f k)

def readBody (f : Code) := ⋂ k, rawAt f k

lemma child_subset (eq : m = 2*n) {i : Index n} {j : Index m} (h : childOf i j) :
    cubeAt m j ⊆ cubeAt n i := by
  subst m
  have hp : parent j = i := funext (fun a => Fin.ext (h a))
  rw [← hp]
  exact cube_parent j

lemma child_at (eq : m = 2*n) {i : Index n} {p : P} (hp : p ∈ cubeAt n i) :
    ∃ j : Index m, p ∈ cubeAt m j ∧ childOf i j := by
  subst m
  have choose_side (k : Fin 3) : ∃ j : Fin (side k * (2*n)),
      leftEnd (2*n) j ≤ p k ∧ p k ≤ rightEnd (2*n) j ∧ j.val / 2 = (i k).val := by
    have size : side k * (2*n) = 2*(side k * n) := by ring
    let a := (i k).val
    have ha : a < side k * n := (i k).isLt
    rcases le_total (p k) (middle n a) with e|e
    · refine ⟨⟨2*a,by omega⟩,?_,?_,?_⟩
      · change leftEnd (2*n) (2*a) ≤ p k
        rw [show leftEnd (2*n) (2*a) = leftEnd n a by unfold leftEnd; push_cast; ring]
        exact hp.1 k
      · change p k ≤ rightEnd (2*n) (2*a)
        rw [show rightEnd (2*n) (2*a) = middle n a by unfold rightEnd middle; push_cast; ring]
        exact e
      · change 2*a/2 = a
        omega
    · refine ⟨⟨2*a+1,by omega⟩,?_,?_,?_⟩
      · change leftEnd (2*n) (2*a+1) ≤ p k
        rw [show leftEnd (2*n) (2*a+1) = middle n a by unfold leftEnd middle; push_cast; ring]
        exact e
      · change p k ≤ rightEnd (2*n) (2*a+1)
        rw [show rightEnd (2*n) (2*a+1) = rightEnd n a by unfold rightEnd; push_cast; ring]
        exact hp.2 k
      · change (2*a+1)/2 = a
        omega
  choose j hj using choose_side
  exact ⟨j,⟨fun k => (hj k).1,fun k => (hj k).2.1⟩,fun k => (hj k).2.2⟩

variable {f : Code} {B : Set P}

lemma code_sub (h : codeOK f) (k : ℕ) : rawAt f (k+1) ⊆ rawAt f k := by
  intro p hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp hp
  have down (m : ℕ) (he : m = 2*2^k) (z : Index m) : ∃ i : Index (2^k), childOf i z := by
    subst m
    exact ⟨parent z,fun _ => rfl⟩
  obtain ⟨i,e⟩ := down _ (pow_succ' 2 k) j.val
  have hi : i ∈ f k := ((h k).2 i).mpr ⟨j.val,j.property,e⟩
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,child_subset (pow_succ' 2 k) e hj⟩

lemma near_volume (hn : 0 < n) (S : Finset (Index n)) (h : nearBest S) :
    value - 72 / n ≤ vol ((material hn).raw S) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have a := h.2
  rw [Discrete.integer_count hn] at a
  have b : (countAt hn : ℝ) ≤ S.card + 72*(n:ℝ)^2 := by exact_mod_cast a
  rw [cover_vol hn,ncard_coe_finset]
  refine (sub_le_sub (enclosure hn).2 (le_refl (72 / (n:ℝ)))).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_mul]
  rw [div_mul_cancel₀ _ (by positivity : (n:ℝ)^3 ≠ 0),
      show (72:ℝ) / n * (n:ℝ)^3 = 72 * (n:ℝ)^2 by field_simp]
  exact b

theorem code_floor (h : codeOK f) (i : ℕ) : value ≤ vol (rawAt f i) := by
  have hlim : Tendsto (fun k : ℕ => value - (72:ℝ) / 2^k) atTop (𝓝 value) := by
    have z := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop 72
    simpa only [sub_zero] using (tendsto_const_nhds (x:=value)).sub z
  have anti : Antitone (rawAt f) := antitone_nat_of_succ_le (code_sub h)
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop i] with k hk
  have lower := near_volume (level_pos k) (f k) (h k).1
  rw [Nat.cast_pow,Nat.cast_ofNat] at lower
  exact lower.trans (ENNReal.toReal_mono ((material (level_pos i)).raw_compact _).measure_ne_top
    (measure_mono (anti hk)))

def asStage (h : codeOK f) (k : ℕ) : Stage k :=
  ⟨f k,(Discrete.success_iff (level_pos k) _).mp (h k).1.1,code_floor h k⟩

lemma stage_link (h : codeOK f) (k : ℕ) : Refines (asStage h k) (asStage h (k+1)) := by
  refine ⟨code_sub h k,?_⟩
  intro i hi
  obtain ⟨j,hj,e⟩ := ((h k).2 i).mp hi
  exact ⟨j,hj,child_subset (pow_succ' 2 k) e⟩

def maximizer (B : Set P) : Prop :=
  B ⊆ box ∧ IsCompact B ∧ IsConnected B ∧ hasTrace B ∧ vol B = 6 - ∑' k, Discrete.summand k

theorem code_maximizes (h : codeOK f) : maximizer (readBody f) := by
  let a := asStage h
  have s := stage_link h
  exact ⟨core_inside a,core_compact a,core_connected a s,core_trace a s,
    (core_volume a s).trans series_value⟩

def encodeBody (B : Set P) : Code :=
  fun k => ((material (level_pos k)).occupied B).toFinite.toFinset

lemma selected (B : Set P) (k : ℕ) : (encodeBody B k : Set (Index (2^k))) =
    (material (level_pos k)).occupied B := Set.Finite.coe_toFinset _

lemma selected_iff (B : Set P) (k : ℕ) (i : Index (2^k)) :
    i ∈ encodeBody B k ↔ (B ∩ cubeAt (2^k) i).Nonempty := by
  change i ∈ (encodeBody B k : Set (Index (2^k))) ↔ _
  rw [selected]
  rfl

lemma adjacent_encode (B : Set P) (k : ℕ) :
    adjacent (encodeBody B k) (encodeBody B (k+1)) := by
  intro i
  rw [selected_iff]
  constructor
  · rintro ⟨p,hp,hi⟩
    obtain ⟨j,hj,he⟩ := child_at (pow_succ' 2 k) hi
    exact ⟨j,(selected_iff _ _ _).mpr ⟨p,hp,hj⟩,he⟩
  · rintro ⟨j,hj,he⟩
    obtain ⟨p,hp,hm⟩ := (selected_iff _ _ _).mp hj
    exact ⟨p,hp,child_subset (pow_succ' 2 k) he hm⟩

lemma read_encode (hi : B ⊆ box) (hc : IsCompact B) : readBody (encodeBody B) = B := by
  have he (k : ℕ) : rawAt (encodeBody B) k =
      (material (level_pos k)).raw ((material (level_pos k)).occupied B) := by
    rw [rawAt,selected]
  apply Subset.antisymm
  · intro p hp
    have hlim : Tendsto (fun k : ℕ => step (2^k)) atTop (𝓝 0) := by
      simp only [step,Nat.cast_pow,Nat.cast_ofNat]
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop 1
    rw [← hc.isClosed.closure_eq,Metric.closure_eq_iInter_cthickening]
    refine mem_iInter₂.mpr ?_
    intro δ hδ
    obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
    have hm : p ∈ rawAt (encodeBody B) k := mem_iInter.mp hp k
    rw [he] at hm
    exact Metric.cthickening_mono hk.le B (filled_near (level_pos k) _ hm)
  exact subset_iInter fun k => by rw [he]; exact (material _).body_covered hi

lemma large_selection (hn : 0 < n) (S : Finset (Index n))
    (he : value ≤ vol ((material hn).raw S)) :
    Discrete.coefficient n ≤ S.card + 72*n^2 := by
  rw [cover_vol hn,ncard_coe_finset] at he
  rw [Discrete.integer_count hn]
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : ((countAt hn : ℝ) - S.card) / (n:ℝ)^3 ≤ 72/n := by
    rw [sub_div]
    linarith [gap hn,(enclosure hn).1]
  have h' := (div_le_iff₀ (pow_pos hp 3)).mp h
  rw [show (72:ℝ)/n*n^3 = 72*(n:ℝ)^2 by field_simp] at h'
  exact_mod_cast sub_le_iff_le_add'.mp h'

theorem maximal_code (h : maximizer B) : codeOK (encodeBody B) := by
  obtain ⟨hi,hc,hb,ht,hv⟩ := h
  rw [← series_value] at hv
  intro k
  refine ⟨⟨?_,large_selection (level_pos k) _ ?_⟩,adjacent_encode _ _⟩
  · rw [Discrete.success_iff (level_pos k),selected]
    exact trace_passes hi hb ht _
  rw [selected,← hv]
  exact ENNReal.toReal_mono ((material (level_pos k)).raw_compact _).measure_ne_top
    (measure_mono ((material _).body_covered hi))

/-- All normalized relaxed maximizers are obtained, including the
contacts on the boundaries of the dyadic cubes. -/
theorem maximizers_iff (B : Set P) :
    maximizer B ↔ ∃ f : Code, codeOK f ∧ readBody f = B := by
  refine ⟨fun h => ⟨encodeBody B,maximal_code h,read_encode h.1 h.2.1⟩,?_⟩
  rintro ⟨f,h,rfl⟩
  exact code_maximizes h

theorem codes_exist : ∃ f : Code, codeOK f := by
  obtain ⟨B,hi,hc,hb,ht,e⟩ := trace_maximum.1
  exact ⟨_,maximal_code ⟨hi,hc,hb,ht,e⟩⟩

theorem normalized_physical_code {M : ℝ} (hM : 6 ≤ M) (hc : IsCompact B)
    (hb : IsConnected B) (ht : physicalContinuum M B) (hv : vol B = 6 - ∑' k, Discrete.summand k) :
    ∃ R ∈ SO, ∃ f : Code, codeOK f ∧
      readBody f = recenter (rotated R B) (supportMin (rotated R B)) := by
  obtain ⟨R,hr,hi,c,b,t,e⟩ := normalize_continuum hM hc hb ht
  exact ⟨R,hr,(maximizers_iff _).mp ⟨hi,c,b,t,e.trans hv⟩⟩

/-- The only remaining issue at the top endpoint is path reachability
on at least one branch of this integer tree. -/
theorem attainment_iff {M : ℝ} (hM : 6 ≤ M) :
    (6 - ∑' k, Discrete.summand k) ∈ physicalVolumes M ↔
    ∃ f : Code, codeOK f ∧ ∃ x ∈ finish (readBody f) 1,
      JoinedIn (region (readBody f) 1) startFrame x := by
  constructor
  · rintro ⟨B,hc,hb,⟨g,t,ha,he,hw⟩,hv⟩
    have h := in_box_model hM (allowed_rotated hM hc hb ha he hw)
    obtain ⟨hi,c,k,pass⟩ := h
    have m := (seven _).mpr pass
    have r := trace_limit c k (fun _ hr hr' =>
      contraction_moves c k (by norm_num : (6:ℝ) ≤ 7) hr.le hr'.le m)
    have e := (recenter_vol (rotated g.1 B) (supportMin (rotated g.1 B))).trans
      ((rotated_volume (initial_matrix hw) hc).trans hv)
    obtain ⟨f,hf,ef⟩ := (maximizers_iff _).mp ⟨hi,c,k,r,e⟩
    refine ⟨f,hf,?_⟩
    rw [ef]
    exact (path_iff hi c k).mp m
  · rintro ⟨f,hf,hp⟩
    obtain ⟨hi,hc,hb,_,hv⟩ := code_maximizes hf
    have h := (path_iff hi hc hb).mpr hp
    exact ⟨_,hc,hb,to_physical hM (change_length hc hb (by norm_num : (6:ℝ) ≤ 7) hM h),hv⟩

end
end OrourkeSofa.Remote.Limit
