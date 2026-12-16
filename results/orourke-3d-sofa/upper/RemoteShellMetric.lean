import RemoteRaySum

/-!
# Boundary stability for the Euclidean Hausdorff distance

At a saturated boundary there is a missing octant. A point a little
way along its diagonal is outside any sufficiently close second body.
-/

namespace OrourkeSofa.Remote.ShellMetric

open Set Matrix SafeCore Octants Saturation
noncomputable section

def near (B C : Set P) (r : ℝ) :=
  ∀ p ∈ B, ∃ q ∈ C, sqDist p q ≤ r^2

variable {B C : Set P} {x y p : P} {r v : ℝ}

theorem blend {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1)
    (h : sqDist p x ≤ v) (i : sqDist p y ≤ v) :
    sqDist p ((1-t) • x + t • y) ≤ v := by
  have g : 0 ≤ sqDist x y := by unfold sqDist; positivity
  calc
    _ = (1-t)*sqDist p x + t*sqDist p y - t*(1-t)*sqDist x y := by
      simp [sqDist]
      ring
    _ ≤ (1-t)*v + t*v := by
      exact (sub_le_self _ (mul_nonneg (mul_nonneg a (sub_nonneg.mpr b)) g)).trans
        (add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr b))
          (mul_le_mul_of_nonneg_left i a))
    _ = v := by ring

theorem cross (c : IsClosed C) (a : x ∈ C) (b : y ∉ interior C)
    (h : sqDist p x ≤ v) (i : sqDist p y ≤ v) :
    ∃ q ∈ frontier C, sqDist p q ≤ v := by
  let f := fun t : ℝ => (1-t) • x + t • y
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨t,ht,g,u⟩ := isPreconnected_closed_iff.mp (isPreconnected_Icc (a:=(0:ℝ)) (b:=1))
    _ _ (c.preimage cf) (isOpen_interior.isClosed_compl.preimage cf)
    (fun t _ => (em (f t ∈ interior C)).imp (fun l => show f t ∈ C from interior_subset l) id)
    ⟨0,⟨le_rfl,zero_le_one⟩,by simpa [f] using a⟩
    ⟨1,⟨zero_le_one,le_rfl⟩,by simpa [f] using b⟩
  exact ⟨f t,⟨subset_closure g,u⟩,blend ht.1 ht.2 h i⟩

theorem border (c : IsClosed C) (a : near B C r) (h : p ∈ B) (b : p ∉ C) :
    ∃ q ∈ frontier C, sqDist p q ≤ r^2 := by
  obtain ⟨q,u,i⟩ := a p h
  exact cross c u (show p ∉ interior C from fun t => b (interior_subset t)) i
    (by simp [sqDist]; positivity)

theorem outside (s : saturated B) (c : IsCompact B) (k : IsConnected B)
    (b : p ∈ frontier B) (u : near C B r) (hr : 0 ≤ r) {t : ℝ} (h : r < t) :
    ∃ y ∉ C, sqDist p y = 3*t^2 := by
  obtain ⟨A,a,i⟩ := octant s c k b
  let d : P := Aᵀ *ᵥ ![t,-t,t]
  have d' : A *ᵥ d = ![t,-t,t] := by simp [d,mulVec_mulVec,right_rot a]
  have v : sqDist p (p+d) = 3*t^2 ∧ sqDist p (p-d) = 3*t^2 := by
    rw [← rotation_rigid a,← rotation_rigid a p (p-d),mulVec_add,mulVec_sub,d']
    simp [sqDist]
    ring
  by_cases l : p-d ∈ C
  · refine ⟨p+d,fun j => ?_,v.1⟩
    obtain ⟨x,hx,z⟩ := u _ l
    obtain ⟨y,hy,w⟩ := u _ j
    have f (x q : P) (g : sqDist x q ≤ r^2) (j : Fin 3) :
        |(A *ᵥ q) j - (A *ᵥ x) j| ≤ r := by
      have m : sqDist 0 (q-x) ≤ r^2 := by simpa [sqDist] using g
      simpa [mulVec_sub] using Clamp.rotated_bound (g:=(A,0)) hr m a j
    have l0 := (abs_le.mp (f _ _ z 0)).2
    have l1 := (abs_le.mp (f _ _ z 1)).1
    have l2 := (abs_le.mp (f _ _ z 2)).2
    have j0 := (abs_le.mp (f _ _ w 0)).1
    have j1 := (abs_le.mp (f _ _ w 1)).2
    have j2 := (abs_le.mp (f _ _ w 2)).1
    simp [mulVec_add,mulVec_sub,d'] at l0 l1 l2 j0 j1 j2
    exact i ⟨x,hx,y,hy,⟨by linarith,by linarith,by linarith⟩,
      ⟨by linarith,by linarith,by linarith⟩⟩
  exact ⟨p-d,l,v.2⟩

theorem boundary (s : saturated B) (c : IsCompact B) (k : IsConnected B)
    (d : IsCompact C) (v : near B C r) (u : near C B r) (hr : 0 ≤ r) (b : p ∈ frontier B) :
    ∃ q ∈ frontier C, sqDist p q ≤ 3*r^2 := by
  obtain ⟨x,l,h⟩ := v p (c.isClosed.closure_eq ▸ b.1)
  have e (t : ℝ) (j : r < t) : ∃ q ∈ frontier C, sqDist p q ≤ 3*t^2 := by
    obtain ⟨y,g,f⟩ := outside s c k b u hr j
    exact cross d.isClosed l (show y ∉ interior C from fun a => g (interior_subset a))
      (h.trans (by nlinarith)) f.le
  obtain ⟨z,n,_⟩ := e _ (lt_add_one r)
  have a : Continuous (sqDist p) := by unfold sqDist; fun_prop
  obtain ⟨q,i,m⟩ := (Shell.compact d).exists_isMinOn ⟨z,n⟩ a.continuousOn
  refine ⟨q,i,?_⟩
  by_contra! bad
  have f : r < Real.sqrt (sqDist p q / 3) := (Real.lt_sqrt hr).mpr (by linarith)
  obtain ⟨t,g,j⟩ := exists_between f
  obtain ⟨w,bw,bh⟩ := e t g
  have h' : t^2 < sqDist p q/3 := (Real.lt_sqrt (hr.trans g.le)).mp j
  linarith [show sqDist p q ≤ sqDist p w from m bw]

#print axioms blend
#print axioms cross
#print axioms border
#print axioms outside
#print axioms boundary

end
end OrourkeSofa.Remote.ShellMetric
