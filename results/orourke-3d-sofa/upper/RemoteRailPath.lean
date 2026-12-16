import RemoteRailFrame
import RemoteSwitchPath

/-!
# A continuous passage from the incoming arm to the diagonal

An elbow is a single right-angle turn with the two arms truncated
symmetrically. At each marked point reserve its specified clearance.
-/

namespace OrourkeSofa.Remote.RailPath

open Set Matrix Clearance Rail RailWalls RailBall RailFrame
noncomputable section

def elbow (v : P) : Prop :=
  -7 ≤ v 0 ∧ v 0 ≤ 1 ∧ 0 ≤ v 1 ∧ v 1 ≤ 8 ∧ 0 ≤ v 2 ∧ v 2 ≤ 1 ∧
    (0 ≤ v 0 ∨ v 1 ≤ 1)

def marked (a h e : ℝ) : Prop := (bar a h ∧ e = 0) ∨ (RailBall.cap a e ∧ h = 1/4)

def allowed : Set MatrixPose :=
  {g | g.1 ∈ SO ∧ ∀ a h e, marked a h e → safe e elbow (applyPose g (point a h))}

variable {t p q x y z a h e : ℝ}

theorem box (b : fits (scale t) x y z e) :
    safe e elbow ![1-x*AxisTurns.c t,y*AxisTurns.c t,z] := by
  have pos : 0 < scale t := by unfold scale; positivity
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇⟩ := b
  have c : AxisTurns.c t = (scale t)⁻¹ := rfl
  rw [c,← div_eq_mul_inv,← div_eq_mul_inv]
  intro i j k m n o r s l
  change 1-x/scale t-e ≤ i at m
  change i ≤ 1-x/scale t+e at n
  change y/scale t-e ≤ j at o
  change j ≤ y/scale t+e at r
  change z-e ≤ k at s
  change k ≤ z+e at l
  refine ⟨show -7 ≤ i by linarith [(div_le_iff₀ pos).mpr b₂],
    show i ≤ 1 by linarith [(le_div_iff₀ pos).mpr b₁],
    show 0 ≤ j by linarith [(le_div_iff₀ pos).mpr b₃],
    show j ≤ 8 by linarith [(div_le_iff₀ pos).mpr b₄],
    show 0 ≤ k by linarith,show k ≤ 1 by linarith,?_⟩
  change 0 ≤ i ∨ j ≤ 1
  rcases b₇ with b|b
  · exact Or.inl (by linarith [(div_le_iff₀ pos).mpr b])
  · exact Or.inr (by linarith [(div_le_iff₀ pos).mpr b])

theorem step (r : route t p q) : pose t p q ∈ allowed := by
  have g := data r
  refine ⟨rotation g,fun a h e i => ?_⟩
  rw [pose,land g]
  apply box
  rcases i with ⟨b,rfl⟩|⟨b,rfl⟩
  · exact RailWalls.legal g (Rail.compare r g) b
  · exact guarded r g b

theorem leg {u v : ℝ} {f g h : ℝ → ℝ} (huv : u ≤ v)
    (a : Continuous f) (b : Continuous g) (c : Continuous h)
    (path : ∀ x ∈ Icc u v, route (f x) (g x) (h x)) :
    JoinedIn allowed (pose (f u) (g u) (h u)) (pose (f v) (g v) (h v)) := by
  have j := SwitchPath.segment isPreconnected_Icc (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
  refine (j.map (passage_cont a b c path)).mono ?_
  rintro _ ⟨x,hx,rfl⟩
  exact step (path x hx)

theorem half : JoinedIn allowed (pose 0 0 1) (pose 1 1 0) := by
  have a : JoinedIn allowed (pose 0 0 1) (pose (2/9) 0 1) :=
    leg (f:=id) (g:=fun _ => 0) (h:=fun _ => 1) (u:=0) (v:=2/9)
      (by norm_num) continuous_id continuous_const continuous_const
      (fun _ i => Or.inl ⟨i,rfl,rfl⟩)
  have b : JoinedIn allowed (pose (2/9) 0 1) (pose (2/9) 1 (5/16)) := by
    have k := leg (f:=fun _ => 2/9) (g:=id) (h:=fun p => 1-11/16*p) (u:=0) (v:=1)
      (by norm_num) continuous_const continuous_id (by fun_prop)
      (fun _ i => Or.inr (Or.inl ⟨rfl,i,rfl⟩))
    norm_num at k
    exact k
  have c : JoinedIn allowed (pose (2/9) 1 (5/16)) (pose (4/5) 1 (5/16)) :=
    leg (f:=id) (g:=fun _ => 1) (h:=fun _ => 5/16) (u:=2/9) (v:=4/5)
      (by norm_num) continuous_id continuous_const continuous_const
      (fun _ i => Or.inr (Or.inr (Or.inl ⟨i,rfl,rfl⟩)))
  have d : JoinedIn allowed (pose (4/5) 1 0) (pose (4/5) 1 (5/16)) :=
    leg (f:=fun _ => 4/5) (g:=fun _ => 1) (h:=id) (u:=0) (v:=5/16)
      (by norm_num) continuous_const continuous_const continuous_id
      (fun _ i => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,i⟩))))
  have e : JoinedIn allowed (pose (4/5) 1 0) (pose 1 1 0) :=
    leg (f:=id) (g:=fun _ => 1) (h:=fun _ => 0) (u:=4/5) (v:=1)
      (by norm_num) continuous_id continuous_const continuous_const
      (fun _ i => Or.inr (Or.inr (Or.inr (Or.inr ⟨i,rfl,rfl⟩))))
  exact a.trans (b.trans (c.trans (d.symm.trans e)))

#print axioms box
#print axioms step
#print axioms leg
#print axioms half

end
end OrourkeSofa.Remote.RailPath
