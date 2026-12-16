import RemoteBrunn
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Spending a margin on a Euclidean parallel body

The round ball respects all rotations, so a world translation
allowance of radius r can be used to enlarge the material by
the full Euclidean ball of radius r.
-/

namespace OrourkeSofa.Remote.BallFill

open Set Matrix MeasureTheory Metric Real Clearance Modulus
open scoped Pointwise
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)
def roundBall (r : ℝ) : Set P := WithLp.ofLp '' closedBall (0:E) r
def beta : ℝ := root (π/6)

variable {B : Set P} {x y : P} {M L r w : ℝ} {g : MatrixPose}

theorem compact (r : ℝ) : IsCompact (roundBall r) :=
  (isCompact_closedBall (0:E) r).image (PiLp.continuous_ofLp 2 _)

theorem connected (h : 0 ≤ r) : IsConnected (roundBall r) :=
  ((convex_closedBall (0:E) r).isConnected ⟨0,mem_closedBall_self h⟩).image _
    (PiLp.continuous_ofLp 2 _).continuousOn

theorem preimage (r : ℝ) : roundBall r = WithLp.toLp 2 ⁻¹' closedBall (0:E) r := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    exact h
  exact fun h => ⟨WithLp.toLp 2 x,h,rfl⟩

theorem small (h : y ∈ roundBall r) : sqDist 0 y ≤ r^2 := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [mem_closedBall,dist_zero_right] at hx
  have a := pow_le_pow_left₀ (norm_nonneg x) hx 2
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at a
  simpa [sqDist] using a

theorem size (h : 0 ≤ r) : vol (roundBall r) = (2*r)^3*(π/6) := by
  rw [vol,preimage,(PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    measurableSet_closedBall.nullMeasurableSet,EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal h,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]
  ring

theorem positive : 0 < beta := Real.rpow_pos_of_pos (by positivity : 0 < π/6) _

theorem lower : 4/5 ≤ beta := by
  apply Modulus.compare (by norm_num)
  rw [beta,Modulus.cube (by positivity : 0 ≤ π/6)]
  linarith [Real.pi_gt_d2]

theorem cube_root (h : 0 ≤ r) : root (vol (roundBall r)) = 2*r*beta := by
  have z : (2*r)^3*(π/6) = (2*r*beta)^3 := by
    rw [mul_pow (2*r) beta,beta,Modulus.cube (by positivity : 0 ≤ π/6)]
  have p := positive
  rw [size h]
  apply le_antisymm
  · exact Modulus.compare (BoxSum.pos (by positivity)) (by rw [Modulus.cube (by positivity),z])
  exact Modulus.compare (by positivity) (by rw [Modulus.cube (by positivity),z])

theorem add (hr : 0 ≤ r) (hg : g.1 ∈ SO) {F : P → Prop}
    (h : safe r F (applyPose g x)) (i : y ∈ roundBall r) : F (applyPose g (x+y)) := by
  have b (j) : -(r:ℝ) ≤ applyPose g (x+y) j - applyPose g x j ∧
      applyPose g (x+y) j - applyPose g x j ≤ r := by
    simp only [applyPose,mulVec_add,Pi.add_apply,add_sub_add_right_eq_sub,add_sub_cancel_left]
    exact abs_le.mp (Clamp.rotated_bound hr (small i) hg j)
  obtain ⟨a₀,a₁⟩ := b 0
  obtain ⟨b₀,b₁⟩ := b 1
  obtain ⟨c₀,c₁⟩ := b 2
  let p := applyPose g (x+y)
  have e : ![p 0,p 1,p 2] = applyPose g (x+y) := by ext j; fin_cases j <;> rfl
  rw [← e]
  apply h <;> unfold p <;> linarith

theorem travels_sum (hr : 0 ≤ r) (p : passes M r B) : travels M (B + roundBall r) := by
  obtain ⟨g,t,en,ex,path⟩ := p
  refine ⟨g,t,?_,?_,path.mono ?_⟩
  · intro z hz
    obtain ⟨x,a,y,b,rfl⟩ := Set.mem_add.mp hz
    exact add hr path.source_mem.1 (en _ a) b
  · intro z hz
    obtain ⟨x,a,y,b,rfl⟩ := Set.mem_add.mp hz
    exact (add hr path.target_mem.1 (ex _ a) b).1
  intro f h
  refine ⟨h.1,fun z hz => ?_⟩
  obtain ⟨x,a,y,b,rfl⟩ := Set.mem_add.mp hz
  exact add hr h.1 (h.2 _ a) b

theorem witness (hc : IsCompact B) (hb : IsConnected B) (hr : 0 ≤ r) (p : passes M r B) :
    vol (B + roundBall r) ∈ physicalVolumes M ∧
    root (vol B) + 2*r*beta ≤ root (vol (B + roundBall r)) := by
  have c := compact r
  have b := connected hr
  have z : IsConnected (B + roundBall r) := by
    rw [BoxSum.image_sum]
    have f : Continuous (fun z : P × P => z.1+z.2) := continuous_fst.add continuous_snd
    exact (hb.prod b).image _ f.continuousOn
  refine ⟨⟨_,BoxSum.sum_compact hc c,z,travels_sum hr p,rfl⟩,?_⟩
  rw [← cube_root hr]
  exact Brunn.inequality hc c hb.nonempty b.nonempty

#print axioms compact
#print axioms connected
#print axioms preimage
#print axioms small
#print axioms size
#print axioms positive
#print axioms lower
#print axioms cube_root
#print axioms add
#print axioms travels_sum
#print axioms witness

end
end OrourkeSofa.Remote.BallFill
