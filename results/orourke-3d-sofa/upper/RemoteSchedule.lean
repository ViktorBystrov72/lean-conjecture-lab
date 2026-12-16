import RemotePadded

/-!
# Continuous motions and integer bounds on the change of pose

For each positive accuracy 1/(j+1) allow one finite slope D j.
The same sequence must work for all components and all times.
A constant sequence specifies a Lipschitz bound.
-/

namespace OrourkeSofa.Remote.Schedule

open Set Matrix TopologicalSpace Limit Distant CompactFamily
noncomputable section

abbrev Time := ↥unitInterval
abbrev Axis := Fin 3 × Option (Fin 3)
abbrev Motion := Time → MatrixPose

def coord (g : MatrixPose) (a : Axis) : ℝ :=
  match a.2 with
  | none => g.2 a.1
  | some k => g.1 a.1 k

def test (D : ℕ → ℕ) (j : ℕ) (s t : Time) (e : ℝ) :=
  (D j:ℝ)*(dist s t+e)+step (j+1)+e

def respects (D : ℕ → ℕ) (F : Motion) :=
  ∀ j s t i, |coord (F s) i - coord (F t) i| ≤ test D j s t 0

def timed (M v : ℝ) (R : ℕ) (D : ℕ → ℕ) : Prop :=
  ∃ B : Compacts P, (B : Set P) ⊆ box ∧ IsConnected (B : Set P) ∧ v ≤ 8*vol B ∧
    ∃ F : Motion, (∀ s, F s ∈ boxOf R) ∧ respects D F ∧
      enters (copyAt 2 B) (F 0) ∧ exits M (copyAt 2 B) (F 1) ∧
      ∀ s, F s ∈ legal M (copyAt 2 B)

variable {F : Motion} {D : ℕ → ℕ} {R : ℕ} {M v : ℝ}

theorem coord_cont (i : Axis) : Continuous (fun g => coord g i) := by
  rcases i with ⟨i,_|j⟩
  · exact (continuous_apply i).comp continuous_snd
  · exact continuous_fst.matrix_elem i j

theorem small {e : ℝ} (he : 0 < e) : ∃ j, step (j+1) < e := by
  obtain ⟨j,h⟩ := exists_nat_one_div_lt he
  exact ⟨j,by simpa [step] using h⟩

theorem continuous_coord (h : respects D F) (i : Axis) :
    Continuous (fun s => coord (F s) i) := by
  refine Metric.continuous_iff.mpr ?_
  intro s e he
  obtain ⟨j,hj⟩ := small he
  refine ⟨(e-step (j+1))/((D j:ℝ)+1),div_pos (sub_pos.mpr hj) (by positivity),?_⟩
  intro t ht
  rw [Real.dist_eq]
  refine (h j t s i).trans_lt ?_
  rw [test]
  linarith [(lt_div_iff₀ (by positivity : (0:ℝ) < (D j:ℝ)+1)).mp ht,dist_nonneg (x:=t) (y:=s)]

theorem continuous (h : respects D F) : Continuous F := by
  have a : Continuous (fun t => (F t).1) := continuous_matrix fun i j =>
    continuous_coord h (i,some j)
  have b : Continuous (fun t => (F t).2) := continuous_pi fun i =>
    continuous_coord h (i,none)
  exact a.prodMk b

theorem constant (L : ℕ) : respects (fun _ => L) F ↔
    ∀ s t i, |coord (F s) i-coord (F t) i| ≤ (L:ℝ)*dist s t := by
  constructor
  · intro h s t i
    by_contra! bad
    obtain ⟨j,hj⟩ := small (sub_pos.mpr bad)
    have a := h j s t i
    simp only [test,add_zero] at a
    linarith
  · intro h j s t i
    simpa [test] using (h s t i).trans (le_add_of_nonneg_right (step_nonneg (j+1)))

theorem bounds (hf : Continuous F) : ∃ R : ℕ, ∀ t, (F t).2 ∈ cube R := by
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hf.snd.continuousOn
  obtain ⟨R,hR⟩ := exists_nat_gt K
  have b (t : Time) (i : Fin 3) : |(F t).2 i| ≤ (R:ℝ) := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans ((hK t trivial).trans hR.le)
  exact ⟨R,fun t => ⟨fun i => (abs_le.mp (b t i)).1,fun i => (abs_le.mp (b t i)).2⟩⟩

theorem budget (hf : Continuous F) : ∃ D, respects D F := by
  let G := fun s : Time => coord (F s)
  have c : Continuous G := continuous_pi fun i => (coord_cont i).comp hf
  have u : UniformContinuous G := CompactSpace.uniformContinuous_of_continuous c
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have pick (j : ℕ) : ∃ N : ℕ, ∀ s t : Time,
      dist (G s) (G t) ≤ (N:ℝ)*dist s t+step (j+1) := by
    obtain ⟨δ,hδ,a⟩ := Metric.uniformContinuous_iff.mp u (step (j+1))
      (by unfold step; positivity)
    obtain ⟨N,hN⟩ := exists_nat_gt (2*K/δ)
    refine ⟨N,fun s t => ?_⟩
    rcases lt_or_ge (dist s t) δ with d|d
    · exact (a d).le.trans (le_add_of_nonneg_left (by positivity))
    have hi := (div_lt_iff₀ hδ).mp hN
    have lo := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) N)
    linarith [dist_le_norm_add_norm (G s) (G t),hK s trivial,hK t trivial,step_nonneg (j+1)]
  choose D h using pick
  refine ⟨D,fun j s t i => ?_⟩
  simpa only [Real.dist_eq,G,test,add_zero] using (dist_le_pi_dist (G s) (G t) i).trans (h j s t)

theorem passage (h : timed M v R D) : ∃ w ∈ physicalVolumes M, v ≤ w := by
  obtain ⟨B,_,hb,hv,F,_,hf,en,ex,legalF⟩ := h
  have e : vol (copyAt 2 B) = 8*vol B := by
    rw [copy_volume B.isCompact (show (0:ℝ) < 2 by norm_num)]
    norm_num
  exact ⟨_,⟨_,copy_compact B.isCompact _,copy_connected hb _,
    ⟨_,_,en,ex,⟨⟨⟨F,continuous hf⟩,rfl,rfl⟩,legalF⟩⟩,e⟩,hv⟩

theorem normalize (hm : 0 < M) (h : ∃ w ∈ physicalVolumes M, v ≤ w) :
    ∃ R D, timed M v R D := by
  obtain ⟨_,⟨B,hc,hb,⟨g,t,en,ex,path⟩,rfl⟩,hv⟩ := h
  have hr := initial_matrix path
  let A := rotated g.1 B
  have hA : travels M A := by
    refine ⟨align g.1 g,align g.1 t,?_,?_,(path.map (align_cont g.1).continuousOn).mono ?_⟩
    · rintro _ ⟨p,hp,rfl⟩
      rw [align_point hr]
      exact en p hp
    · rintro _ ⟨p,hp,rfl⟩
      rw [align_point hr]
      exact ex p hp
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨SO.mul_mem hz.1 (transpose_mem hr),?_⟩
      rintro _ ⟨p,hp,rfl⟩
      rw [align_point hr]
      exact hz.2 p hp
  have ca : IsCompact A := hc.image (rot_continuous _)
  have ba : IsConnected A := hb.image _ (rot_continuous _).continuousOn
  let C := recenter A (supportMin A)
  have cc : IsCompact C := recenter_compact ca _
  have bc : IsConnected C := recenter_connected ba _
  have f := UniversalBox.turn en ex (Spans.of_path path)
  obtain ⟨p,q,i,j,γ⟩ := Clamp.recentered hA (supportMin A)
  obtain ⟨R,hR⟩ := bounds γ.somePath.continuous
  obtain ⟨D,hD⟩ := budget γ.somePath.continuous
  refine ⟨R,D,⟨_,copy_compact cc (1/2)⟩,UniversalBox.inside hm ca ba f,
    copy_connected bc _,?_,γ.somePath,fun t => ⟨(γ.somePath_mem t).1,hR t⟩,hD,?_⟩
  · change v ≤ 8*vol (copyAt (1/2) C)
    rw [copy_volume cc (show (0:ℝ) < 1/2 by norm_num)]
    unfold C A
    rw [recenter_vol,rotated_volume hr hc]
    linarith
  · change enters (copyAt 2 (copyAt (1/2) C)) _ ∧ exits M (copyAt 2 (copyAt (1/2) C)) _ ∧
      ∀ s, γ.somePath s ∈ legal M (copyAt 2 (copyAt (1/2) C))
    have e : copyAt 2 (copyAt (1/2) C) = C := by
      rw [twice_scaled C 1 (show (0:ℝ) < 2 by norm_num)]
      simp [copyAt]
    rw [e,Path.source,Path.target]
    exact ⟨i,j,γ.somePath_mem⟩

theorem criterion (hm : 0 < M) :
    (∃ w ∈ physicalVolumes M, v ≤ w) ↔ ∃ R D, timed M v R D :=
  ⟨normalize hm,by rintro ⟨_,_,h⟩; exact passage h⟩

#print axioms coord_cont
#print axioms small
#print axioms continuous_coord
#print axioms continuous
#print axioms constant
#print axioms bounds
#print axioms budget
#print axioms passage
#print axioms normalize
#print axioms criterion

end
end OrourkeSofa.Remote.Schedule
