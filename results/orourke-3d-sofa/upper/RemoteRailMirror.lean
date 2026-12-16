import RemoteRailPath

/-!
# Reflecting the half-turn within one elbow

Both the world and the material half-turns are proper rotations.
The material one exchanges the endpoints, fixing the transverse
direction. The affine world map interchanges the two arms.
-/

namespace OrourkeSofa.Remote.RailMirror

open Matrix Set Rail RailFrame RailWalls RailBall RailPath Clearance
noncomputable section

def G : Mat := !![0,-1,0; -1,0,0; 0,0,-1]
def J : Mat := !![-1,0,0; 0,0,-1; 0,-1,0]
def C : Mat := !![0,0,1; 1,0,0; 0,1,0]
def swap (u : P) : P := ![1-u 1,1-u 0,1-u 2]
def mirror (g : MatrixPose) : MatrixPose :=
  (G*g.1*J, swap (applyPose g (point 1 0)))
def start : MatrixPose := (1,![1-D,1,0])

theorem G_mem : G ∈ SO := by
  rw [mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [G,Matrix.mul_apply,Fin.sum_univ_succ]
  · rw [det_fin_three]
    norm_num [G]

theorem J_mem : J ∈ SO := by
  rw [mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J,Matrix.mul_apply,Fin.sum_univ_succ]
  · rw [det_fin_three]
    norm_num [J]

theorem cycle : G*J = C := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [G,J,C,Matrix.mul_apply,Fin.sum_univ_succ]

theorem C_mem : C ∈ SO := cycle ▸ SO.mul_mem G_mem J_mem

theorem swap_map (v : P) : swap v = G *ᵥ v + ![1,1,1] := by
  ext i
  fin_cases i <;> simp [swap,G,dotProduct,Fin.sum_univ_succ] <;> ring

theorem swap_cont : Continuous swap := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [swap] <;> fun_prop

theorem mirror_cont : Continuous mirror :=
  ((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const).prodMk
    (swap_cont.comp (Opposition.action_cont.comp (continuous_id.prodMk continuous_const)))

theorem exchange (a h : ℝ) : point (1-a) h = J *ᵥ point a h + point 1 0 := by
  ext i
  fin_cases i <;> simp [point,J]
  ring

theorem action (g : MatrixPose) (a h : ℝ) :
    applyPose (mirror g) (point a h) = swap (applyPose g (point (1-a) h)) := by
  rw [exchange]
  simp only [applyPose,mirror,swap_map,mulVec_add,← mulVec_mulVec,add_assoc]

theorem reverse_mark {a h e : ℝ} (i : marked a h e) : marked (1-a) h e := by
  rcases i with ⟨⟨b,k,l,v⟩,rfl⟩|⟨⟨b,k⟩,rfl⟩
  · refine Or.inl ⟨⟨b,by linarith,by linarith,?_⟩,rfl⟩
    exact v.elim (fun w => Or.inr (Or.inr (by linarith)))
      (fun w => w.elim (fun j => Or.inr (Or.inl j)) (fun j => Or.inl (by linarith)))
  · refine Or.inr ⟨⟨b,?_⟩,rfl⟩
    rcases k with rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl (by ring)

theorem reflect_box {e : ℝ} {u : P} (i : safe e elbow u) :
    safe e elbow (swap u) := by
  intro x y z a b c d f g
  simp [swap] at a b c d f g
  obtain ⟨p,q,r,s,t,v,w⟩ := i (1-y) (1-x) (1-z)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  simp at p q r s t v w
  change -7 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 8 ∧ 0 ≤ z ∧ z ≤ 1 ∧ (0 ≤ x ∨ y ≤ 1)
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
  rcases w with w|w
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem reflected {g : MatrixPose} (h : g ∈ RailPath.allowed) : mirror g ∈ RailPath.allowed := by
  refine ⟨SO.mul_mem (SO.mul_mem G_mem h.1) J_mem,fun a b e i => ?_⟩
  rw [action]
  exact reflect_box (h.2 _ _ _ (reverse_mark i))

theorem base : pose 0 0 1 = start := by
  have v : D ≠ 0 := positive.ne'
  have f : run 0 = D := by norm_num [run,D]
  have d : depth 0 1 = 1 := by norm_num [depth,offset]
  have m : pitch D 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pitch,v]
  have n : RailFrame.spin 1 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [RailFrame.spin]
  unfold pose RailFrame.placement frame
  rw [AxisTurns.Z_zero,f,d,m,show rise D 1 = 1 by simp [rise,v],n]
  norm_num [offset,AxisTurns.c,Wing.floorGap,start]

theorem last : mirror start = (C,![0,0,1]) := by
  refine Prod.ext (by simp [mirror,start,cycle]) ?_
  ext i
  fin_cases i <;> simp [mirror,swap,start,applyPose,point]

theorem symmetry (L d : ℝ) : G*frame 1 1 0 L d*J = frame 1 1 0 L d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G,frame,J,pitch,RailFrame.spin,rise,AxisTurns.Z,AxisTurns.d,
      Matrix.mul_apply,Fin.sum_univ_succ]

theorem diagonal : mirror (pose 1 1 0) = pose 1 1 0 := by
  have r : route 1 1 0 := Or.inr (Or.inr (Or.inr (Or.inr ⟨by norm_num,rfl,rfl⟩)))
  have g := data r
  have z : Wing.floorGap 1 (left (run 1) (offset 1 0)) (depth 1 0) = 0 := by
    unfold Wing.floorGap left
    exact max_eq_left (by linarith [g.long,g.pos,g.high])
  refine Prod.ext (symmetry _ _) ?_
  change swap (applyPose (RailFrame.placement _ _ _ _ _ _) (point 1 0)) = _
  rw [land g]
  ext i
  fin_cases i <;> simp [swap,X,Y,Z,pose,RailFrame.placement,z]

theorem turn : JoinedIn RailPath.allowed start (C,![0,0,1]) := by
  have a := half
  rw [base] at a
  have b : JoinedIn RailPath.allowed (mirror (pose 1 1 0)) (mirror start) := by
    refine (a.symm.map mirror_cont.continuousOn).mono ?_
    rintro _ ⟨g,hg,rfl⟩
    exact reflected hg
  rw [diagonal,last] at b
  exact a.trans b

#print axioms G_mem
#print axioms J_mem
#print axioms cycle
#print axioms C_mem
#print axioms swap_map
#print axioms swap_cont
#print axioms mirror_cont
#print axioms exchange
#print axioms action
#print axioms reverse_mark
#print axioms reflect_box
#print axioms reflected
#print axioms base
#print axioms last
#print axioms symmetry
#print axioms diagonal
#print axioms turn

end
end OrourkeSofa.Remote.RailMirror
