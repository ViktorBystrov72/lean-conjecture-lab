import RemoteRailBody

/-!
# Volume and clearance of the sharp diameter example
-/

namespace OrourkeSofa.Remote.RailMaterial

open Set Matrix MeasureTheory Metric RailFrame RailWalls RailBall RailPath RailBody BallFill
noncomputable section

variable {e : ℝ} {x y : P}

theorem scale_ball (he : 0 ≤ e) (b : y ∈ roundBall 1) : e • y ∈ roundBall e := by
  rw [BallFill.preimage,mem_preimage,mem_closedBall,dist_zero_right] at b ⊢
  rw [WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
  simpa using mul_le_mul_of_nonneg_left b he

theorem material (hx : x ∈ body) :
    ∃ a h e y, marked a h e ∧ 0 ≤ e ∧ y ∈ roundBall e ∧ x = point a h + y := by
  rcases hx with (⟨a,i,rfl⟩|⟨⟨e,y⟩,⟨i,b⟩,rfl⟩)|⟨⟨e,y⟩,⟨i,b⟩,rfl⟩
  · exact ⟨a,profile a,0,0,Or.inl ⟨arc i,rfl⟩,le_rfl,zero_ball le_rfl,by simp⟩
  · exact ⟨nearEnd e,1/4,e,e • y,Or.inr ⟨⟨i,Or.inl rfl⟩,rfl⟩,i.1,scale_ball i.1 b,rfl⟩
  · exact ⟨other e,1/4,e,e • y,Or.inr ⟨⟨i,Or.inr rfl⟩,rfl⟩,i.1,scale_ball i.1 b,rfl⟩

theorem clears {g : MatrixPose} (hg : g ∈ RailPath.allowed) (hx : x ∈ body) :
    elbow (applyPose g x) := by
  obtain ⟨a,h,e,y,m,n,b,rfl⟩ := material hx
  exact BallFill.add n hg.1 (hg.2 a h e m) b

theorem rectangle (hx : x ∈ body) :
    0 ≤ x 0 ∧ x 0 ≤ D ∧ -1 ≤ x 1 ∧ x 1 ≤ 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 := by
  obtain ⟨a,h,e,y,m,n,b,rfl⟩ := material hx
  have l : 5 < D := by nlinarith [RailFrame.positive,length_sq]
  have j : e ≤ a ∧ a ≤ 1-e ∧ e ≤ h ∧ h ≤ 1-e := by
    rcases m with ⟨⟨⟨u,v⟩,w,z,_⟩,rfl⟩|⟨⟨⟨_,u⟩,v⟩,rfl⟩
    · exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    rcases v with rfl|rfl <;> unfold nearEnd <;>
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨i,k,t,v⟩ := j
  have q (r) := abs_le.mp (Clamp.component_bound n (small b) r)
  obtain ⟨x₀,x₁⟩ := q 0
  obtain ⟨y₀,y₁⟩ := q 1
  obtain ⟨z₀,z₁⟩ := q 2
  change 0 ≤ D*a+y 0 ∧ D*a+y 0 ≤ D ∧ -1 ≤ -h+y 1 ∧ -h+y 1 ≤ 0 ∧
    0 ≤ h+y 2 ∧ h+y 2 ≤ 1
  exact ⟨by nlinarith,by nlinarith,by linarith,by linarith,by linarith,by linarith⟩

def tipBall (f : ℝ → ℝ) : Set P := recenter (roundBall radius) (-point (f radius) (1/4))

theorem tipBall_compact (f : ℝ → ℝ) : IsCompact (tipBall f) :=
  (compact _).image (continuous_id.sub continuous_const)

theorem tipBall_volume (f : ℝ → ℝ) : vol (tipBall f) = Real.pi/3072 := by
  rw [tipBall,recenter_vol,size radius_pos.le,radius]
  ring

theorem tipBall_sub (f : ℝ → ℝ) : tipBall f ⊆ cone f := by
  rintro _ ⟨z,hz,rfl⟩
  have v := radius_pos
  refine ⟨(radius,radius⁻¹ • z),⟨right_mem_Icc.mpr v.le,?_⟩,?_⟩
  · rw [BallFill.preimage,mem_preimage,mem_closedBall,dist_zero_right] at hz ⊢
    rw [WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr v)]
    exact (mul_le_mul_of_nonneg_left hz (inv_pos.mpr v).le).trans_eq (inv_mul_cancel₀ v.ne')
  · simp [attach,smul_smul,v.ne',add_comm]

theorem separate : Disjoint (tipBall nearEnd) (tipBall other) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  have m := congrFun h 0
  have l : 5 < D := by nlinarith [RailFrame.positive,length_sq]
  have a := (abs_le.mp (Clamp.component_bound radius_pos.le (small hx) 0)).2
  have b := (abs_le.mp (Clamp.component_bound radius_pos.le (small hy) 0)).1
  simp [point,other,nearEnd,radius] at m
  unfold radius at a b
  linarith

theorem volume : Real.pi/1536 ≤ vol body := by
  have s : tipBall nearEnd ∪ tipBall other ⊆ body :=
    union_subset_union (fun _ h => Or.inr (tipBall_sub _ h)) (tipBall_sub _)
  have m : vol (tipBall nearEnd ∪ tipBall other) = vol (tipBall nearEnd) + vol (tipBall other) :=
    measureReal_union separate (tipBall_compact _).measurableSet
      (tipBall_compact _).measure_ne_top (tipBall_compact _).measure_ne_top
  rw [tipBall_volume,tipBall_volume] at m
  linarith only [m,Grow.mono s properties.1]

#print axioms scale_ball
#print axioms material
#print axioms clears
#print axioms rectangle
#print axioms tipBall_compact
#print axioms tipBall_volume
#print axioms tipBall_sub
#print axioms separate
#print axioms volume

end
end OrourkeSofa.Remote.RailMaterial
