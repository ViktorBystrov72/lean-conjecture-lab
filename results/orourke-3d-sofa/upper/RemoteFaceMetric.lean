import RemoteMaxWedge
import RemoteShellMetric

/-!
# Boundary perturbation for a maximum relative to the pose data

A missing open wedge supplies an exterior direction at Euclidean
distance sqrt(2) times the perturbation, with arbitrarily small slack.
-/

namespace OrourkeSofa.Remote.FaceMetric

open Set Matrix ShellMetric MaxWedge
noncomputable section

variable {B C : Set P} {p : P} {r t : ℝ} {R : Mat} {i j : Fin 3}

theorem wedge (m : maximal B) (c : IsCompact B) (b : IsConnected B)
    (hp : p ∈ frontier B) :
    ∃ R ∈ SO, ∃ i j : Fin 3, i ≠ j ∧ ¬Wedges.seen B p R i j := by
  by_contra! bad
  apply hp.2
  exact filled m c b (c.isClosed.closure_eq ▸ hp.1) (fun R h =>
    ⟨bad R h 0 1 (by decide),bad R h 1 2 (by decide),bad R h 2 0 (by decide)⟩)

theorem step (e : i ≠ j) (t : ℝ) :
    ∃ v : P, v i = -t ∧ v j = t ∧ sqDist 0 v = 2*t^2 := by
  let k := FaceDiagonals.spike i (-1) + FaceDiagonals.spike j 1
  have f : sqDist 0 k = 2 :=
    (FaceDiagonals.step e (by norm_num : |(-1:ℝ)| = 1) (by norm_num : |(1:ℝ)| = 1)).2
  refine ⟨t • k,by simp [k,FaceDiagonals.spike,Ne.symm e],
    by simp [k,FaceDiagonals.spike,e],?_⟩
  simp [sqDist,mul_pow] at f ⊢
  rw [← f]
  ring

theorem outside (h : R ∈ SO) (e : i ≠ j) (w : ¬ Wedges.seen B p R i j)
    (d : near C B r) (a : 0 ≤ r) (g : r < t) :
    ∃ y ∉ C, sqDist p y = 2*t^2 := by
  obtain ⟨v,l,u,z⟩ := step e t
  let y := p + Rᵀ *ᵥ v
  have eq : R *ᵥ y = R *ᵥ p + v := by simp [y,mulVec_add,mulVec_mulVec,right_rot h]
  refine ⟨y,fun f => ?_,?_⟩
  · obtain ⟨x,b,c⟩ := d _ f
    have a0 : sqDist 0 (x-y) ≤ r^2 := by simpa [sqDist] using c
    have bound (k) := Clamp.rotated_bound (g:=(R,0)) a a0 h k
    simp only [mulVec_sub,eq,Pi.sub_apply,Pi.add_apply] at bound
    have hi := (abs_le.mp (bound i)).2
    have hj := (abs_le.mp (bound j)).1
    exact w ⟨x,b,by linarith,by linarith⟩
  rw [← rotation_rigid h,eq]
  simpa [sqDist] using z

theorem boundary (m : maximal B) (c : IsCompact B) (b : IsConnected B)
    (e : IsCompact C) (x : near B C r) (d : near C B r) (a : 0 ≤ r) (hp : p ∈ frontier B) :
    ∃ q ∈ frontier C, sqDist p q ≤ 2*r^2 := by
  obtain ⟨R,h,i,j,ne,w⟩ := wedge m c b hp
  obtain ⟨z,l,u⟩ := x p (c.isClosed.closure_eq ▸ hp.1)
  have f (t : ℝ) (g : r < t) : ∃ q ∈ frontier C, sqDist p q ≤ 2*t^2 := by
    obtain ⟨y,v,s⟩ := outside h ne w d a g
    exact cross e.isClosed l (show y ∉ interior C from fun k => v (interior_subset k))
      (u.trans (by nlinarith)) s.le
  obtain ⟨y,v,_⟩ := f _ (lt_add_one r)
  have g : Continuous (sqDist p) := by unfold sqDist; fun_prop
  obtain ⟨q,k,mn⟩ := (Shell.compact e).exists_isMinOn ⟨y,v⟩ g.continuousOn
  refine ⟨q,k,?_⟩
  by_contra! bad
  have s : r < Real.sqrt (sqDist p q / 2) := (Real.lt_sqrt a).mpr (by linarith)
  obtain ⟨t,r1,r2⟩ := exists_between s
  obtain ⟨o,ho,po⟩ := f t r1
  have t2 : t^2 < sqDist p q / 2 := (Real.lt_sqrt (a.trans r1.le)).mp r2
  linarith [show sqDist p q ≤ sqDist p o from mn ho]

#print axioms wedge
#print axioms step
#print axioms outside
#print axioms boundary

end
end OrourkeSofa.Remote.FaceMetric
