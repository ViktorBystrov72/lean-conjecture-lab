import RemoteViews

/-!
# Recovering a volume or a whole body from shadows

Use the component through a maximizer of a linear functional
computed on the intersection itself. The same point belongs to
every compact body giving that intersection.
-/

namespace OrourkeSofa.Remote.ViewRecovery

open Set Matrix FiveLines Views MaxWedge PoseClass MeasureTheory
noncomputable section

variable {D B C : Set P} {p k : P} {M : ℝ}

def inclusionMaximal (B : Set P) :=
  ∀ T, IsCompact T → IsConnected T → B ⊆ T → keeps B T → T ⊆ B

theorem extension (hm : 0 < M) (b : IsConnected B) (h : Limit.physicalContinuum M B) :
    ∃ T, IsCompact T ∧ IsConnected T ∧ B ⊆ T ∧ same B T ∧ inclusionMaximal T := by
  obtain ⟨T,i,j⟩ := Containers.extend b
    (Containers.keeps_iff.mp (PoseClass.restrict (Subset.refl B)))
  obtain ⟨c,e,s⟩ := Containers.part i (Containers.compact_envelope hm h)
  have a := Containers.keeps_iff.mpr s
  refine ⟨T,c,e,j,⟨a,PoseClass.restrict j⟩,?_⟩
  rintro U _ w z g
  obtain ⟨x,hx,rfl⟩ := i
  exact w.2.subset_connectedComponentIn (z (mem_connectedComponentIn hx))
    (Containers.keeps_iff.mp (compose a g))

theorem maximum (m : inclusionMaximal B) (c : IsCompact B) : maximal B :=
  fun T a i s h => Grow.mono (m T a i s h) c

theorem common (d : weak D) (nz : (0:P) ∉ D) (c : IsCompact B) (b : IsConnected B)
    (eq : views D B = views D C) : (B ∩ C).Nonempty := by
  obtain ⟨k,hk,_,_⟩ := d ((1:Mat) 0) ((1:Mat) 1) (row SO.one_mem _) (row SO.one_mem _)
    (by simp [Wedges.rows SO.one_mem])
  have kn : k ≠ 0 := fun i => nz (i ▸ hk)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp kn
  change k i ≠ 0 at hi
  let f := fun q : P => q i * k i
  have a : Continuous f := (continuous_apply _).mul continuous_const
  obtain ⟨x,hx,u⟩ := (compact d nz c).exists_isMaxOn (b.nonempty.mono (contains D B)) a.continuousOn
  have g (Z : Set P) (e : views D B = views D Z) : x ∈ Z := by
    obtain ⟨t,l,s⟩ := (show x ∈ views D Z from e ▸ hx) k hk
    have m : f (x+t • k) ≤ f x := u (e.symm ▸ contains D Z s)
    simp [f] at m
    have t0 : t = 0 := by
      by_contra h
      linarith [mul_pos (l.lt_of_ne (Ne.symm h)) (sq_pos_of_ne_zero hi)]
    simpa [t0] using s
  exact ⟨x,g B rfl,g C eq⟩

theorem piece (d : weak D) (nz : (0:P) ∉ D) (c : IsCompact B) (b : IsConnected B)
    (x : p ∈ B) :
    Grow.piece (views D B) (connectedComponentIn (views D B) p) ∧
    B ⊆ connectedComponentIn (views D B) p ∧ keeps B (connectedComponentIn (views D B) p) := by
  have a := Containers.part (show Containers.component (views D B)
    (connectedComponentIn (views D B) p) from ⟨p,contains D B x,rfl⟩) (compact d nz c)
  exact ⟨a,b.2.subset_connectedComponentIn x (contains D B),
    compose (equivalent d B).1 (PoseClass.restrict a.2.2)⟩

theorem exact_body (d : weak D) (nz : (0:P) ∉ D) (m : inclusionMaximal B)
    (c : IsCompact B) (b : IsConnected B) (x : p ∈ B) :
    connectedComponentIn (views D B) p = B := by
  obtain ⟨⟨a,z,_⟩,i,j⟩ := piece d nz c b x
  exact Subset.antisymm (m _ a z i j) i

theorem exact_volume (d : weak D) (nz : (0:P) ∉ D) (m : maximal B)
    (c : IsCompact B) (b : IsConnected B) (x : p ∈ B) :
    vol (connectedComponentIn (views D B) p) = vol B := by
  obtain ⟨⟨a,z,_⟩,i,j⟩ := piece d nz c b x
  exact le_antisymm (m _ a z i j) (Grow.mono i a)

theorem null_extra (d : weak D) (nz : (0:P) ∉ D) (m : maximal B)
    (c : IsCompact B) (b : IsConnected B) (x : p ∈ B) :
    volume (connectedComponentIn (views D B) p \ B) = 0 := by
  obtain ⟨⟨a,_,_⟩,i,_⟩ := piece d nz c b x
  have z := exact_volume d nz m c b x
  by_contra h
  have pos := ENNReal.toReal_pos h (measure_ne_top_of_subset sdiff_subset
    (show volume _ ≠ ⊤ from a.measure_ne_top))
  apply pos.ne'
  change volume.real _ = 0
  rw [measureReal_sdiff i c.measurableSet a.measure_ne_top]
  exact sub_eq_zero.mpr z

theorem recover (d : covers D) (nz : (0:P) ∉ D) (m : maximal B)
    (c : IsCompact B) (b : IsConnected B) (x : p ∈ B) :
    connectedComponentIn (views D B) p = B := by
  obtain ⟨⟨a,z,u⟩,i,_⟩ := piece (relax d) nz c b x
  exact Subset.antisymm (exact_extension m c ⟨a,z,u.trans (safe d B)⟩ i) i

theorem unique (d : covers D) (nz : (0:P) ∉ D) (m : maximal B) (c : IsCompact B)
    (b : IsConnected B) (l : maximal C) (h : IsCompact C) (k : IsConnected C)
    (e : views D B = views D C) : B = C := by
  obtain ⟨p,i,j⟩ := common (relax d) nz c b e
  exact (recover d nz m c b i).symm.trans
    ((congrArg (fun T => connectedComponentIn T p) e).trans (recover d nz l h k j))

theorem ten (m : maximal B) (c : IsCompact B) (b : IsConnected B) (x : p ∈ B) :
    connectedComponentIn (views (FiveLines.signed frame) (frontier B)) p = B := by
  rw [Views.boundary c FiveLines.nonzero]
  exact recover FiveLines.cover FiveLines.nonzero m c b x

#print axioms extension
#print axioms maximum
#print axioms common
#print axioms piece
#print axioms exact_body
#print axioms exact_volume
#print axioms null_extra
#print axioms recover
#print axioms unique
#print axioms ten

end
end OrourkeSofa.Remote.ViewRecovery
