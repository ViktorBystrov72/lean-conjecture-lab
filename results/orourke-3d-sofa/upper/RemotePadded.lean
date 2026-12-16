import RemoteUniversalBox

/-!
# Rounding in the actual two-turn corridor

We use unlabelled cells and keep all wall disjunctions. The sites and
the bodies are in half-size material coordinates. Their world positions
are computed after doubling. Each of the two roundings costs 4/n.
-/

namespace OrourkeSofa.Remote.Padded

open Set Matrix Transfer Limit Clearance
noncomputable section

def room (M e : ℝ) (p : P) :=
  p 0 ≤ 1+e ∧ -e ≤ p 1 ∧ p 1 ≤ M+2+e ∧ -e ≤ p 2 ∧
  (-e ≤ p 0 ∨ p 1 ≤ 1+e) ∧ (M+1-e ≤ p 1 ∨ p 2 ≤ 1+e)

def start (e : ℝ) (p : P) :=
  p 0 ≤ 1+e ∧ -e ≤ p 1 ∧ p 1 ≤ 1+e ∧ -e ≤ p 2 ∧ p 2 ≤ 1+e

def finish (M e : ℝ) (p : P) :=
  -e ≤ p 0 ∧ p 0 ≤ 1+e ∧ M+1-e ≤ p 1 ∧ p 1 ≤ M+2+e ∧ -e ≤ p 2

def error (n : ℕ) := 4*step n
def width (n : ℕ) := 1+2*(error n+error n)
def gap (M : ℝ) (n : ℕ) := (M+1)/width n-1

variable {n : ℕ} {M e d w L : ℝ} {p q : P}

theorem cost (hn : 0 < n) : width n = 1+16/(n:ℝ) ∧ 1 < width n := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have a : width n = 1+16/(n:ℝ) := by unfold width error step; ring
  exact ⟨a,by rw [a]; exact lt_add_of_pos_right _ (by positivity)⟩

theorem initial (hm : 0 < M) (p : P) :
    (corridor M p → room M 0 p) ∧ (inlet p → start 0 p) ∧ (outlet M p → finish M 0 p) := by
  simp only [room,start,finish,add_zero,sub_zero,neg_zero]
  exact ⟨(walls hm p).mp,fun h => ⟨h.1.trans zero_le_one,h.2⟩,id⟩

theorem perturb (near : Near p q d) (M e : ℝ) :
    (room M e p → room M (e+d) q) ∧ (start e p → start (e+d) q) ∧
    (finish M e p → finish M (e+d) q) := by
  obtain ⟨a,b⟩ := abs_le.mp (near 0)
  obtain ⟨c,f⟩ := abs_le.mp (near 1)
  obtain ⟨i,j⟩ := abs_le.mp (near 2)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y,z,t,u,v⟩
    refine ⟨by linarith,by linarith,by linarith,by linarith,u.imp ?_ ?_,v.imp ?_ ?_⟩ <;>
      intro <;> linarith
  · rintro ⟨x,y,z,t,u⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨x,y,z,t,u⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem rescale (hw : 0 < w) (hl : 0 < L) (he : w*(1+2*e) = 1)
    (hM : w*(M+1) = L+1) (p : P) :
    (room M e p → corridor L (shift (w*e) w p)) ∧
    (start e p → inlet (shift (w*e) w p - ![1,0,0])) ∧
    (finish M e p → outlet L (shift (w*e) w p)) := by
  have lo {x : ℝ} (h : -e ≤ x) : 0 ≤ w*x+w*e := by
    linarith [mul_le_mul_of_nonneg_left h hw.le]
  have hi {x : ℝ} (h : x ≤ 1+e) : w*x+w*e ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left h hw.le]
  have low {x : ℝ} (h : M+1-e ≤ x) : L+1 ≤ w*x+w*e := by
    linarith [mul_le_mul_of_nonneg_left h hw.le]
  have top {x : ℝ} (h : x ≤ M+2+e) : w*x+w*e ≤ L+2 := by
    linarith [mul_le_mul_of_nonneg_left h hw.le]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y,z,t,u,v⟩
    exact (walls hl _).mpr ⟨hi x,lo y,top z,lo t,u.imp lo hi,v.imp low hi⟩
  · rintro ⟨x,y,z,t,u⟩
    change w*p 0+w*e-1 ≤ 0 ∧ 0 ≤ w*p 1+w*e-0 ∧ w*p 1+w*e-0 ≤ 1 ∧
      0 ≤ w*p 2+w*e-0 ∧ w*p 2+w*e-0 ≤ 1
    simp only [sub_zero]
    exact ⟨sub_nonpos.mpr (hi x),lo y,hi z,lo t,hi u⟩
  · rintro ⟨x,y,z,t,u⟩
    exact ⟨lo x,hi y,low z,top t,lo u⟩

theorem moved (M : ℝ) (v : P) (s : start e v) (hm : 0 < M) :
    room M e v := ⟨s.1,s.2.1,by linarith [s.2.2.1],s.2.2.2.1,
      Or.inr s.2.2.1,Or.inr s.2.2.2.2⟩

theorem ended (M : ℝ) (v : P) (s : finish M e v) (hm : 0 < M) :
    room M e v := ⟨s.2.1,by linarith [s.2.2.1],s.2.2.2.1,s.2.2.2.2,Or.inl s.1,Or.inl s.2.2.1⟩

variable {I J : Type} (G : SolidGrid n I) (R : RotationGrid n J)

/-- A cell is represented by its compact image in the rotation group.
Antipodal quaternion cells automatically have the same image. -/
def cell (j : J) := matrixOf '' R.cell j
def center (j : J) := matrixOf (R.center j)

theorem cell_closed (j : J) : IsClosed (cell R j) :=
  ((face_compact.of_isClosed_subset (R.closed j) (R.inside j)).image_of_continuousOn
    (matrix_cont.mono (R.inside j))).isClosed

theorem cell_path (j : J) : IsPathConnected (cell R j) :=
  (R.path j).image' (matrix_cont.mono (R.inside j))

theorem cell_cover {A : Mat} (h : A ∈ SO) : ∃ j, A ∈ cell R j := by
  obtain ⟨k,hk⟩ := some_chart A
  obtain ⟨a,b⟩ := rep_matrix h hk
  obtain ⟨j,hj⟩ := R.cover _ a
  exact ⟨j,_,hj,b⟩

theorem cell_center (j : J) : center R j ∈ cell R j := mem_image_of_mem _ (R.marked j)

theorem cell_so {j : J} {A : Mat} (h : A ∈ cell R j) : A ∈ SO := by
  obtain ⟨q,hq,rfl⟩ := h
  exact matrix_mem (R.inside j hq)

theorem rounding {i : I} {j : J} (hp : p ∈ G.cube i) {A : Mat} (hA : A ∈ cell R j) (t : P) :
    Near (applyPose (A,t) ((2:ℝ) • p))
      (applyPose (center R j,t) ((2:ℝ) • G.site i)) (error n) := by
  obtain ⟨q,hq,rfl⟩ := hA
  have a := R.inside j hq
  have b := R.inside j (R.marked j)
  have d := step_nonneg n
  have z : (0:P) ∈ box := by simp [box]
  have nz : Near 0 0 (step n/2) := fun i => by simp; positivity
  have p' := G.radius i p hp
  have r := R.radius j q hq
  intro k
  have high := difference_error d a b r (G.inside i (G.marked i)) z p' nz k
  have low := difference_error d b a (by rw [norm_sub_rev]; exact r)
    (G.inside i hp) z p'.symm nz k
  simp only [← matrix_action a,← matrix_action b,mulVec_zero,Pi.zero_apply,sub_zero] at high low
  simp only [applyPose,center,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,error]
  rw [abs_le]
  constructor <;> linarith

#print axioms cost
#print axioms initial
#print axioms perturb
#print axioms rescale
#print axioms moved
#print axioms ended
#print axioms cell_closed
#print axioms cell_path
#print axioms cell_cover
#print axioms cell_center
#print axioms cell_so
#print axioms rounding

end
end OrourkeSofa.Remote.Padded
