import RemoteRailBall

/-!
# A moving orthonormal frame for the sharp diameter example

First spin about the material diameter. The pitch sends its right
endpoint down by p. Finally yaw by the angle with tangent t.
-/

namespace OrourkeSofa.Remote.RailFrame

open Matrix Rail RailWalls Wing
noncomputable section

def D : ℝ := Real.sqrt 33
def point (a h : ℝ) : P := ![D*a,-h,h]
def spin (d e : ℝ) : Mat :=
  !![1,0,0; 0,(d+e)/2,-((d-e)/2); 0,(d-e)/2,(d+e)/2]
def pitch (L p : ℝ) : Mat :=
  !![L/D,0,p/D; 0,1,0; -(p/D),0,L/D]
def rise (L q : ℝ) := D*q/L
def frame (t p q L d : ℝ) : Mat :=
  AxisTurns.Z t * (pitch L p * spin d (rise L q))
def placement (t p q L u d : ℝ) : MatrixPose :=
  (frame t p q L d,![1-L*AxisTurns.c t,floorGap t (left L u) d*AxisTurns.c t,p])
def pose (t p q : ℝ) := placement t p q (run p) (offset p q) (depth p q)

variable {t p q L u d s : ℝ}

theorem length_sq : D^2 = 33 := Real.sq_sqrt (by norm_num)

theorem positive : 0 < D := by unfold D; positivity

theorem elevation (g : Data t p q L u d s) :
    d^2 + rise L q ^ 2 = 2 ∧ L/D * rise L q = q ∧ p/D * rise L q = u := by
  have l : 0 < L := by linarith [g.long]
  have v := positive
  unfold rise
  refine ⟨?_,by field_simp,?_⟩
  · rw [div_pow,mul_pow,length_sq]
    apply (mul_right_inj' (pow_ne_zero 2 l.ne')).mp
    rw [mul_add,mul_div_cancel₀ _ (pow_ne_zero 2 l.ne')]
    have i := congrArg (fun x : ℝ => x^2) g.shift
    linarith only [i,congrArg (fun x : ℝ => x*q^2) g.length,
      congrArg (fun x : ℝ => x*L^2) g.transv]
  · field_simp
    linarith [g.shift]

theorem spin_mem {e : ℝ} (h : d^2+e^2 = 2) : spin d e ∈ SO := by
  rw [mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spin,Matrix.mul_apply,Fin.sum_univ_succ] <;> linarith only [h]
  · rw [det_fin_three]
    simp [spin]
    linarith only [h]

theorem pitch_mem (h : L^2+p^2 = 33) : pitch L p ∈ SO := by
  have z : (L/D)^2+(p/D)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,h,length_sq]
    norm_num
  rw [mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pitch,Matrix.mul_apply,Fin.sum_univ_succ] <;> linarith only [z]
  · rw [det_fin_three]
    simp [pitch]
    linarith only [z]

theorem rotation (g : Data t p q L u d s) : frame t p q L d ∈ SO :=
  SO.mul_mem (AxisTurns.Z_mem _) (SO.mul_mem (pitch_mem g.length)
    (spin_mem (elevation g).1))

theorem roll_point (a h d e : ℝ) :
    spin d e *ᵥ point a h = ![D*a,-h*d,h*e] := by
  ext i
  fin_cases i <;> simp [point,spin,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem incline (g : Data t p q L u d s) (a h : ℝ) :
    pitch L p *ᵥ (spin d (rise L q) *ᵥ point a h) =
      ![a*L+h*u,-h*d,-a*p+h*q] := by
  obtain ⟨_,j,k⟩ := elevation g
  have i := mul_div_cancel₀ L positive.ne'
  have b := mul_div_cancel₀ p positive.ne'
  rw [roll_point]
  ext r
  fin_cases r <;> simp [pitch,mulVec,dotProduct,Fin.sum_univ_succ]
  · linarith only [congrArg (fun x : ℝ => x*a) i,congrArg (fun x : ℝ => x*h) k]
  · linarith only [congrArg (fun x : ℝ => x*a) b,congrArg (fun x : ℝ => x*h) j]

theorem land (g : Data t p q L u d s) (a h : ℝ) :
    applyPose (placement t p q L u d) (point a h) =
      ![1-X t L u d a h*AxisTurns.c t,Y t L u d a h*AxisTurns.c t,Z p q a h] := by
  simp only [applyPose,placement,frame,← mulVec_mulVec,incline g]
  ext i
  fin_cases i <;>
    simp [AxisTurns.Z,AxisTurns.d,X,Y,Z] <;> ring

theorem spin_cont : Continuous (fun z : ℝ × ℝ => spin z.1 z.2) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [spin] <;> fun_prop

theorem pitch_cont : Continuous (fun z : ℝ × ℝ => pitch z.1 z.2) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pitch] <;> fun_prop

theorem translation_cont : Continuous (fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
    ![1-z.2.2.1*AxisTurns.c z.1,
      floorGap z.1 (left z.2.2.1 z.2.2.2.1) z.2.2.2.2*AxisTurns.c z.1,z.2.1]) := by
  have hc := AxisTurns.c_cont
  apply continuous_pi
  intro i
  fin_cases i <;> simp [floorGap,left] <;> fun_prop

theorem rotation_cont : Continuous (fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
    AxisTurns.Z z.1 * (pitch z.2.1 z.2.2.1 * spin z.2.2.2.1 z.2.2.2.2)) :=
  (AxisTurns.Z_cont.comp continuous_fst).matrix_mul
    ((pitch_cont.comp (continuous_snd.fst.prodMk continuous_snd.snd.fst)).matrix_mul
      (spin_cont.comp continuous_snd.snd.snd))

theorem passage_cont {f g h : ℝ → ℝ} {I : Set ℝ}
    (a : Continuous f) (b : Continuous g) (c : Continuous h)
    (path : ∀ x ∈ I, route (f x) (g x) (h x)) :
    ContinuousOn (fun x => pose (f x) (g x) (h x)) I := by
  have l : Continuous (fun x => run (g x)) := by unfold run; fun_prop
  have ne : ∀ x ∈ I, run (g x) ≠ 0 := by
    intro x hx
    linarith [(data (path x hx)).long]
  have u : ContinuousOn (fun x => offset (g x) (h x)) I :=
    (b.mul c).continuousOn.div l.continuousOn ne
  have e : ContinuousOn (fun x => rise (run (g x)) (h x)) I :=
    ((continuous_const (y:=D)).mul c).continuousOn.div l.continuousOn ne
  have d : ContinuousOn (fun x => depth (g x) (h x)) I :=
    (((continuous_const (y:=(2:ℝ))).sub (c.pow 2)).continuousOn.sub (u.pow 2)).sqrt
  have r := rotation_cont.comp_continuousOn (a.continuousOn.prodMk
    (l.continuousOn.prodMk (b.continuousOn.prodMk (d.prodMk e))))
  have w := translation_cont.comp_continuousOn (a.continuousOn.prodMk
    (b.continuousOn.prodMk (l.continuousOn.prodMk (u.prodMk d))))
  unfold pose placement frame
  simp only [Function.comp_def] at r w
  exact r.prodMk w

#print axioms length_sq
#print axioms positive
#print axioms elevation
#print axioms spin_mem
#print axioms pitch_mem
#print axioms rotation
#print axioms roll_point
#print axioms incline
#print axioms land
#print axioms spin_cont
#print axioms pitch_cont
#print axioms translation_cont
#print axioms rotation_cont
#print axioms passage_cont

end
end OrourkeSofa.Remote.RailFrame
