module

public import ConjectureLab.Orourke.RemoteTrace

/-!
# From the compact parameter space back to rigid placements

A path in the frame space lifts to a path of signed poses. A compact
connected subset lifts to a compact connected subset. The same map
works for both statements, with ordinary axial slides at both ends.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Limit

open Set Filter Topology RemoteGrid

noncomputable section

variable {B : Set P} {M : ℝ} {x : Frame}

def liftFrame (B : Set P) (x : Frame) : Pose :=
  shifted B x.1 (-minimum B x.1 1 + x.2*(9-maximum B x.1 1+minimum B x.1 1)) 0 0

lemma lift_cont (hc : IsCompact B) : Continuous (liftFrame B) := by
  have hmin (i : Fin 3) : Continuous (fun x : Frame => minimum B x.1 i) :=
    (hc.continuous_sInf (f:=fun q p => rot q p i) (coord_cont i)).comp continuous_fst
  have hmax (i : Fin 3) : Continuous (fun x : Frame => maximum B x.1 i) :=
    (hc.continuous_sSup (f:=fun q p => rot q p i) (coord_cont i)).comp continuous_fst
  refine continuous_fst.prodMk (continuous_pi ?_)
  intro i
  fin_cases i
  · exact (continuous_const.sub (hmax 0)).add continuous_const
  · exact (hmin 1).neg.add (continuous_snd.mul ((continuous_const.sub (hmax 1)).add (hmin 1)))
  · exact (hmin 2).neg.add continuous_const

lemma lift_start (h : x.2 = 0) (B : Set P) : liftFrame B x = placement B false x.1 := by
  simp [liftFrame,h,placement]

lemma lift_finish (h : x.2 = 1) (B : Set P) : liftFrame B x = placement B true x.1 := by
  simp only [liftFrame,h,one_mul,placement,↓reduceIte]
  congr 1
  ring

lemma lift_legal (hi : B ⊆ box) (hc : IsCompact B) (he : B.Nonempty)
    (h : x ∈ region B 1) : liftFrame B x ∈ positions B := by
  have hq := h.1.1
  by_cases h₀ : x.2 = 0
  · rw [lift_start h₀]
    exact place_fits hc he hi hq _ (h.2.1.resolve_left (fun h' => zero_ne_one (h₀.symm.trans h')))
  by_cases h₁ : x.2 = 1
  · rw [lift_finish h₁]
    exact place_fits hc he hi hq _ (h.2.2.resolve_left h₀)
  have ha := h.2.1.resolve_left h₁
  have hb := h.2.2.resolve_left h₀
  change Lower 1 _ _ _ at ha
  change Upper 1 _ _ _ at hb
  have hx := width hc he x.1 0 hb.1
  have hz := width hc he x.1 2 ha.1
  have span := spanY hc he hi hq
  let t := x.2
  have ht : t ∈ Icc (0:ℝ) 1 := h.1.2
  let y := -minimum B x.1 1 + t*(9-maximum B x.1 1+minimum B x.1 1)
  have hp : 0 ≤ 9-maximum B x.1 1+minimum B x.1 1 := by linarith
  have yb : -minimum B x.1 1 ≤ y ∧ y ≤ 9-maximum B x.1 1 := by
    unfold y
    exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1 hp),
      by linarith [mul_le_mul_of_nonneg_right ht.2 hp]⟩
  refine ⟨hq,?_⟩
  intro p hpb
  obtain ⟨x₁,x₂⟩ := Remote.bounds hc hpb x.1 0
  obtain ⟨y₁,y₂⟩ := Remote.bounds hc hpb x.1 1
  obtain ⟨z₁,z₂⟩ := Remote.bounds hc hpb x.1 2
  change Translation.Fits 7 (rot x.1 p 0 + (1-maximum B x.1 0+0))
    (rot x.1 p 1 + y) (rot x.1 p 2 + (-minimum B x.1 2+0))
  exact ⟨by linarith,by linarith [yb.1],by linarith [yb.2],by linarith,
    Or.inl (by linarith),Or.inr (by linarith)⟩

lemma lift_ends (hi : B ⊆ box) (hc : IsCompact B) (he : B.Nonempty)
    (h : x ∈ region B 1) (hf : x ∈ finish B 1) :
    (∃ g, entry B g ∧ JoinedIn (positions B) g (liftFrame B startFrame)) ∧
    (∃ k, exitArm B k ∧ JoinedIn (positions B) (liftFrame B x) k ∧
      ∀ p ∈ B, 1 ≤ world k p 2) := by
  rw [lift_start (show startFrame.2 = 0 from rfl),lift_finish hf.1]
  exact ⟨approach hc he hi north_face,depart hc he h.1.1
    (h.2.2.resolve_left (fun e => one_ne_zero (hf.1.symm.trans e))) hf.2⟩

/-- An exact path criterion for the ordinary problem at the chosen
entrance orientation. No finite bound on the number of returns is used. -/
theorem path_iff (hi : B ⊆ box) (hc : IsCompact B) (hb : IsConnected B) :
    moves 7 B ↔ ∃ x ∈ finish B 1, JoinedIn (region B 1) startFrame x := by
  constructor
  · exact path_of_moves hc hb
  · rintro ⟨x,hx,hw⟩
    have h : x ∈ region B 1 := by simpa using hw.somePath_mem 1
    obtain ⟨⟨g,he,hg⟩,⟨k,hz,hk,_⟩⟩ := lift_ends hi hc hb.nonempty h hx
    refine (seven _).mpr ⟨g,k,he,hz,hg.trans (((hw.map (lift_cont hc).continuousOn).mono ?_).trans hk)⟩
    rintro _ ⟨v,hv,rfl⟩
    exact lift_legal hi hc hb.nonempty hv

/-- A continuum inside C that meets both marked endpoints. -/
def Spans {X : Type*} [TopologicalSpace X] (C : Set X) (x y : X) : Prop :=
  ∃ K, IsCompact K ∧ IsConnected K ∧ K ⊆ C ∧ x ∈ K ∧ y ∈ K

namespace Spans

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {C : Set X} {D : Set Y} {x y z : X}

theorem of_path (hw : JoinedIn C x y) : Spans C x y := by
  refine ⟨range hw.somePath,isCompact_range hw.somePath.continuous,
    isConnected_range hw.somePath.continuous,?_,⟨0,hw.somePath.source⟩,⟨1,hw.somePath.target⟩⟩
  rintro _ ⟨t,rfl⟩
  exact hw.somePath_mem t

lemma left (h : Spans C x y) : x ∈ C := by
  obtain ⟨_,_,_,sub,hx,_⟩ := h
  exact sub hx

lemma right (h : Spans C x y) : y ∈ C := by
  obtain ⟨_,_,_,sub,_,hy⟩ := h
  exact sub hy

theorem trans (h : Spans C x y) (g : Spans C y z) : Spans C x z := by
  obtain ⟨A,ca,ka,sa,hx,hy⟩ := h
  obtain ⟨B,cb,kb,sb,ly,hz⟩ := g
  exact ⟨A ∪ B,ca.union cb,IsConnected.union ⟨y,hy,ly⟩ ka kb,union_subset sa sb,
    Or.inl hx,Or.inr hz⟩

theorem map (h : Spans C x y) {f : X → Y} (hf : ContinuousOn f C)
    (sub : MapsTo f C D) : Spans D (f x) (f y) := by
  obtain ⟨K,c,k,s,hx,hy⟩ := h
  exact ⟨f '' K,c.image_of_continuousOn (hf.mono s),k.image f (hf.mono s),
    (sub.mono_left s).image_subset,mem_image_of_mem f hx,mem_image_of_mem f hy⟩

end Spans

def continuum (M : ℝ) (B : Set P) : Prop :=
  ∃ g t, entry B g ∧ leaves M B t ∧ Spans (settings M B) g t

def physicalContinuum (M : ℝ) (B : Set P) : Prop :=
  ∃ g t, enters B g ∧ exits M B t ∧ Spans (legal M B) g t

theorem from_trace (hi : B ⊆ box) (hc : IsCompact B) (hb : IsConnected B) (ht : hasTrace B) :
    continuum 7 B := by
  obtain ⟨T,ct,kt,sub,hs,x,hx,he⟩ := ht
  obtain ⟨⟨g,eg,wg⟩,⟨t,et,wt,_⟩⟩ := lift_ends hi hc hb.nonempty (sub hx) he
  have middle : Spans (region B 1) startFrame x := ⟨T,ct,kt,sub,hs,hx⟩
  have ht : leaves 7 B t := by
    intro p hp
    exact ⟨(et p hp).1,(by norm_num : (7:ℝ)+1 ≤ 8).trans (et p hp).2⟩
  have k : Spans (positions B) (liftFrame B startFrame) (liftFrame B x) :=
    middle.map (lift_cont hc).continuousOn (fun _ h => lift_legal hi hc hb.nonempty h)
  exact ⟨g,t,eg,ht,(Spans.of_path wg).trans (k.trans (Spans.of_path wt))⟩

theorem to_matrix_continuum (hM : 6 ≤ M) (h : continuum M B) : physicalContinuum M B := by
  obtain ⟨g,t,ha,he,hw⟩ := h
  exact ⟨project g,project t,project_enter hw.left ha,project_exit hw.right he,
    hw.map (project_cont M B) (fun _ hg => project_legal hM (mem_image_of_mem _ hg))⟩

lemma trace_diameter (hi : B ⊆ box) (hc : IsCompact B) (hb : IsConnected B) (ht : hasTrace B) :
    diameterSqLE B 33 := by
  intro p hp q hq
  have bd (r : ℝ) (hr : 0 < r) (hr' : r < 1) : r^2 * sqDist p q ≤ 33 := by
    have h : Continuous (fun p : P => r • p) := by fun_prop
    have hm := (trace_iff_copies hi hc hb).mp ht r hr hr' 7 (by norm_num)
    have hd := diameter_bound (hc.image h) (hb.image _ h.continuousOn)
      (by norm_num : (6:ℝ) ≤ 7) hm (r • p) (mem_image_of_mem _ hp) (r • q) (mem_image_of_mem _ hq)
    simp only [sqDist,Pi.smul_apply,smul_eq_mul,← mul_sub,mul_pow,← mul_add] at hd
    exact hd
  have path : Continuous (fun r : ℝ => r^2 * sqDist p q) := by fun_prop
  have he : (1:ℝ) ∈ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one,le_rfl⟩
  have h := closure_minimal (s:=Ioo (0:ℝ) 1) (fun r hr => bd r hr.1 hr.2)
    (isClosed_le path (continuous_const (y:=(33:ℝ)))) he
  simpa using h

theorem trace_physical (hi : B ⊆ box) (hc : IsCompact B) (hb : IsConnected B) (ht : hasTrace B)
    (hM : 6 ≤ M) : physicalContinuum M B := by
  have hd := trace_diameter hi hc hb ht
  obtain ⟨g,t,ha,he,hw⟩ := from_trace hi hc hb ht
  have h₇ : (6:ℝ) ≤ 7 := by norm_num
  exact to_matrix_continuum hM ⟨_,_,relocated_entry hc h₇ M hw.left ha,
    relocated_exit hc hd h₇ M hw.right he,(hw.map (relocate_cont hc 7 M).continuousOn
      (fun _ hv => relocated hc hb.nonempty hd h₇ hM hv))⟩

theorem single_shape :
    ∃ B : Set P, B ⊆ box ∧ IsCompact B ∧ IsConnected B ∧
      vol B = 6 - ∑' k, Discrete.summand k ∧
      (∀ M : ℝ, 6 ≤ M → physicalContinuum M B) ∧
      ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ M : ℝ, 6 ≤ M → travelsStrong M (copyAt r B) := by
  obtain ⟨f,hf⟩ := branch
  have h := core_trace f hf
  exact ⟨core f,core_inside f,core_compact f,core_connected f hf,
    (core_volume f hf).trans series_value,
    fun _ hM => trace_physical (core_inside f) (core_compact f) (core_connected f hf) h hM,
    fun _ hr hr' _ hM => (to_physical hM (core_moves f hr hr' hM)).strong⟩

end
end OrourkeSofa.Remote.Limit
