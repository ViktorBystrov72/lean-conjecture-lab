import ConjectureLab.Orourke.Distant

/-!
# Small rotations with a fixed first or third row

A fixed small preliminary turn avoids a singular coordinate at the
identity. Three plane rotations then eliminate the subdiagonal entries.
The parameters of the elimination are continuous at the identity.
-/

namespace OrourkeSofa.Remote.AxisTurns

open Matrix Set Filter Topology
noncomputable section

def c (s : ℝ) := (Real.sqrt (1+s^2))⁻¹
def d (s : ℝ) := s*c s
def X (s : ℝ) : Mat := !![1,0,0; 0,c s,-d s; 0,d s,c s]
def Z (s : ℝ) : Mat := !![c s,-d s,0; d s,c s,0; 0,0,1]

theorem c_pos (s : ℝ) : 0 < c s := by unfold c; positivity

theorem circle (s : ℝ) : c s ^ 2+d s ^ 2 = 1 := by
  have h : 0 < 1+s^2 := by positivity
  unfold d c
  rw [mul_pow,inv_pow,Real.sq_sqrt h.le]
  field_simp

theorem X_mem (s : ℝ) : X s ∈ SO := by
  rw [mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X,Matrix.mul_apply,Fin.sum_univ_succ] <;>
      nlinarith only [circle s]
  · rw [det_fin_three]
    simp [X]
    nlinarith only [circle s]

theorem Z_mem (s : ℝ) : Z s ∈ SO := by
  rw [mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z,Matrix.mul_apply,Fin.sum_univ_succ] <;>
      nlinarith only [circle s]
  · rw [det_fin_three]
    simp [Z]
    nlinarith only [circle s]

theorem X_zero : X 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [X,c,d,Matrix.one_apply]

theorem Z_zero : Z 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Z,c,d,Matrix.one_apply]

theorem Z_neg (s : ℝ) : Z (-s) = (Z s)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Z,c,d]

theorem keep_x (s : ℝ) (p : P) : (X s *ᵥ p) 0 = p 0 := by
  simp [X,mulVec,dotProduct,Fin.sum_univ_succ]

theorem keep_z (s : ℝ) (p : P) : (Z s *ᵥ p) 2 = p 2 := by
  simp [Z,mulVec,dotProduct,Fin.sum_univ_succ]

theorem c_cont : Continuous c :=
  (continuous_const.add (continuous_id.pow 2)).sqrt.inv₀
    (fun x => (Real.sqrt_pos.mpr (by change (0:ℝ) < 1+x^2; positivity)).ne')

theorem X_cont : Continuous X := by
  apply continuous_matrix
  intro i j
  have hc := c_cont
  fin_cases i <;> fin_cases j <;> simp [X,d] <;> fun_prop

theorem Z_cont : Continuous Z := by
  apply continuous_matrix
  intro i j
  have hc := c_cont
  fin_cases i <;> fin_cases j <;> simp [Z,d] <;> fun_prop

variable {R : Mat}

theorem triangle (hr : R ∈ SO) (a : R 1 0 = 0) (b : R 2 0 = 0) (e : R 2 1 = 0)
    (h : ∀ i, 0 < R i i) : R = 1 := by
  have g (i j : Fin 3) := congrArg (fun U : Mat => U i j) (left_rot hr)
  have u := g 0 0
  have v := g 0 1
  have w := g 0 2
  have k := g 1 1
  have l := g 1 2
  have m := g 2 2
  simp [Matrix.mul_apply,Fin.sum_univ_succ,a,b,e] at u v w k l m
  have h₀ : R 0 0 = 1 := by nlinarith [h 0]
  have h₁ : R 0 1 = 0 := by simpa [h₀] using v
  have h₂ : R 0 2 = 0 := by simpa [h₀] using w
  have h₃ : R 1 1 = 1 := by simp [h₁] at k; nlinarith [h 1]
  have h₄ : R 1 2 = 0 := by simpa [h₁,h₃] using l
  have h₅ : R 2 2 = 1 := by simp [h₂,h₄] at m; nlinarith [h 2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a,b,e,h₀,h₁,h₂,h₃,h₄,h₅]

def xp (R : Mat) (i : Fin 3) := -(R 2 i)/R 1 i
def zp (R : Mat) := -(R 1 0)/R 0 0

theorem kill_x (i : Fin 3) (h : R 1 i ≠ 0) : (X (xp R i)*R) 2 i = 0 := by
  simp [X,Matrix.mul_apply,Fin.sum_univ_succ,d,xp]
  field_simp
  ring

theorem kill_z (h : R 0 0 ≠ 0) : (Z (zp R)*R) 1 0 = 0 := by
  simp [Z,Matrix.mul_apply,Fin.sum_univ_succ,d,zp]
  field_simp
  ring

theorem finish {A U V : Mat} (ha : A ∈ SO)
    (h₁ : A 1 0 ≠ 0) (eu : U = X (xp A 0)*A) (h₂ : U 0 0 ≠ 0)
    (ev : V = Z (zp U)*U) (h₃ : V 1 1 ≠ 0)
    (h : ∀ i, 0 < (X (xp V 1)*V) i i) : X (xp V 1)*V = 1 := by
  have u : U 2 0 = 0 := eu ▸ kill_x 0 h₁
  have v : V 1 0 = 0 := ev ▸ kill_z h₂
  have w : V 2 0 = 0 := by rw [ev]; simp [Z,Matrix.mul_apply,Fin.sum_univ_succ,u]
  apply triangle _ _ _ (kill_x 1 h₃) h
  · rw [ev,eu]
    exact SO.mul_mem (X_mem _) (SO.mul_mem (Z_mem _) (SO.mul_mem (X_mem _) ha))
  · simp [X,Matrix.mul_apply,Fin.sum_univ_succ,v,w]
  · simp [X,Matrix.mul_apply,Fin.sum_univ_succ,v,w]

theorem entry {f : Mat → Mat} {A : Mat} (h : Tendsto f (𝓝 (1:Mat)) (𝓝 A)) (i j : Fin 3) :
    Tendsto (fun R => f R i j) (𝓝 (1:Mat)) (𝓝 (A i j)) :=
  ((continuous_id.matrix_elem i j).tendsto A).comp h

theorem small_turns {ε δ : ℝ} (hd : 0 < δ) (he : δ < ε) :
    ∀ᶠ R in 𝓝 (1:Mat), R ∈ SO → ∃ u v w : ℝ, |u| < ε ∧ |v| < ε ∧ |w| < ε ∧
      X w*(Z v*(X u*(Z δ*R))) = 1 := by
  let T := fun R : Mat => Z δ * R
  let u := fun R => xp (T R) 0
  let U := fun R => X (u R)*T R
  let v := fun R => zp (U R)
  let V := fun R => Z (v R)*U R
  let w := fun R => xp (V R) 1
  let W := fun R => X (w R)*V R
  have hT : Tendsto T (𝓝 (1:Mat)) (𝓝 (Z δ)) := by
    simpa only [mul_one] using!
      (tendsto_const_nhds (x:=Z δ)).mul (tendsto_id (x:=𝓝 (1:Mat)))
  have a : (Z δ) 1 0 ≠ 0 := (mul_pos hd (c_pos δ)).ne'
  have b : (Z δ) 0 0 ≠ 0 := (c_pos δ).ne'
  have g : (1:Mat) 1 1 ≠ 0 := by simp
  have hu : Tendsto u (𝓝 (1:Mat)) (𝓝 0) := by
    simpa only [show (Z δ) 2 0 = 0 from rfl,neg_zero,zero_div] using!
      (entry hT 2 0).neg.div (entry hT 1 0) a
  have hU : Tendsto U (𝓝 (1:Mat)) (𝓝 (Z δ)) := by
    simpa only [X_zero,one_mul] using! ((X_cont.tendsto _).comp hu).mul hT
  have hv : Tendsto v (𝓝 (1:Mat)) (𝓝 (-δ)) := by
    have hj : -(Z δ 1 0)/Z δ 0 0 = -δ := by
      change -(δ*c δ)/c δ = -δ
      field_simp [(c_pos δ).ne']
    simpa only [hj] using! (entry hU 1 0).neg.div (entry hU 0 0) b
  have hV : Tendsto V (𝓝 (1:Mat)) (𝓝 1) := by
    simpa only [Z_neg,left_rot (Z_mem δ)] using! ((Z_cont.tendsto _).comp hv).mul hU
  have hw : Tendsto w (𝓝 (1:Mat)) (𝓝 0) := by
    simpa only [show (1:Mat) 2 1 = 0 by simp,neg_zero,zero_div] using!
      (entry hV 2 1).neg.div (entry hV 1 1) g
  have hW : Tendsto W (𝓝 (1:Mat)) (𝓝 1) := by
    simpa only [X_zero,one_mul] using! ((X_cont.tendsto _).comp hw).mul hV
  have hh : ∀ᶠ R in 𝓝 (1:Mat), ∀ i, 0 < W R i i := by
    apply eventually_all.mpr
    intro i
    exact (entry hW i i).eventually (lt_mem_nhds (by simp))
  have e : |(0:ℝ)| < ε := by rw [abs_zero]; exact hd.trans he
  have f : |-δ| < ε := by rwa [abs_neg,abs_of_pos hd]
  filter_upwards [hu.abs.eventually (gt_mem_nhds e),hv.abs.eventually (gt_mem_nhds f),
      hw.abs.eventually (gt_mem_nhds e),(entry hT 1 0).eventually (eventually_ne_nhds a),
      (entry hU 0 0).eventually (eventually_ne_nhds b),
      (entry hV 1 1).eventually (eventually_ne_nhds g),hh] with R i j k m n p q
  intro hr
  exact ⟨u R,v R,w R,i,j,k,finish (A:=T R) (U:=U R) (V:=V R)
    (SO.mul_mem (Z_mem _) hr) m rfl n rfl p q⟩

#print axioms c_pos
#print axioms circle
#print axioms X_mem
#print axioms Z_mem
#print axioms X_zero
#print axioms Z_zero
#print axioms Z_neg
#print axioms keep_x
#print axioms keep_z
#print axioms c_cont
#print axioms X_cont
#print axioms Z_cont
#print axioms triangle
#print axioms kill_x
#print axioms kill_z
#print axioms finish
#print axioms entry
#print axioms small_turns

end
end OrourkeSofa.Remote.AxisTurns
