import RemoteOctants

/-!
# The orthographic shadows of a saturated body

For each of the 26 directions retain all the half lines behind
the body. Their intersection determines every pose test. For a
saturated body its component through any visible point recovers
the body exactly, without knowing any of the motions.
-/

namespace OrourkeSofa.Remote.Visibility

open Set Matrix Octants PoseClass SafeCore Saturation
noncomputable section

variable {B Z : Set P} {p k : P}

def hit (k : P) (B : Set P) := {x | ∃ t : ℝ, 0 ≤ t ∧ x+t • k ∈ B}
def shadow (B : Set P) := {x | ∀ k, direction k → x ∈ hit k B}

theorem contains (B : Set P) : B ⊆ shadow B :=
  fun _ h _ _ => ⟨0,le_rfl,by simpa using h⟩

theorem visible (s : B ⊆ Z) : shadow B ⊆ shadow Z := by
  intro p h k i
  obtain ⟨t,a,b⟩ := h k i
  exact ⟨t,a,s b⟩

theorem ray_closed (c : IsCompact B) (e : k ≠ 0) : IsClosed (hit k B) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  change k i ≠ 0 at hi
  let f := fun x y : P => (y i-x i)/k i
  have eq : hit k B = {x | ∃ y ∈ B, 0 ≤ f x y ∧ x+f x y • k = y} := by
    ext x
    constructor
    · rintro ⟨t,a,b⟩
      have h : f x (x+t • k) = t := by
        simp [f,hi]
      exact ⟨_,b,h.symm ▸ a,by rw [h]⟩
    · rintro ⟨y,a,b,h⟩
      exact ⟨_,b,h.symm ▸ a⟩
  rw [eq]
  have a : Continuous (fun z : P × P => f z.1 z.2) := by unfold f; fun_prop
  exact CompactFamily.project_closed c ((isClosed_le continuous_const a).inter
    (isClosed_eq (continuous_fst.add (a.smul continuous_const)) continuous_snd))

theorem closed (c : IsCompact B) : IsClosed (shadow B) := by
  simp only [shadow,ofPred_forall]
  exact isClosed_iInter fun k => isClosed_iInter fun i => ray_closed c i.1

theorem allowed (B : Set P) : shadow B ⊆ B ∪ core B := by
  intro x hx
  by_cases h : x ∈ B
  · exact Or.inl h
  refine Or.inr (sufficient _ (wider _ ?_))
  intro k hk
  obtain ⟨t,a,b⟩ := hx k hk
  exact ⟨t,a.lt_of_ne (fun e => h (by simpa [← e] using b)),b⟩

theorem compact (c : IsCompact B) : IsCompact (shadow B) :=
  (bounded c).of_isClosed_subset (closed c) ((allowed B).trans subset_closure)

theorem equivalent (B : Set P) : same B (shadow B) :=
  ⟨fun _ hm => inherits hm (allowed B),PoseClass.restrict (contains _)⟩

theorem past (c : IsCompact B) (h : p ∈ B) (i : direction k) : p ∈ hit k (frontier B) := by
  by_cases g : p ∈ interior B
  · obtain ⟨t,a,b⟩ := ray_hit c g i.1
    exact ⟨t,a.le,b⟩
  exact contains (frontier B) (show p ∈ frontier B from ⟨subset_closure h,g⟩) k i

theorem through_boundary (c : IsCompact B) (i : direction k) :
    hit k (frontier B) = hit k B := by
  have j : frontier B ⊆ B := frontier_subset_closure.trans_eq c.isClosed.closure_eq
  apply Subset.antisymm
  · rintro _ ⟨t,a,b⟩
    exact ⟨t,a,j b⟩
  · rintro p ⟨t,a,b⟩
    obtain ⟨u,r,f⟩ := past c b i
    exact ⟨t+u,add_nonneg a r,by rwa [add_smul,← add_assoc]⟩

theorem boundary (c : IsCompact B) : shadow (frontier B) = shadow B := by
  ext p
  exact forall_congr' fun k => forall_congr' fun i => by rw [through_boundary c i]

theorem recover (s : saturated B) (c : IsCompact B) (b : IsConnected B)
    (x : p ∈ B) : connectedComponentIn (shadow B) p = B := by
  have z := (contains B) x
  have j := b.2.subset_connectedComponentIn x (contains B)
  obtain ⟨a,e,f⟩ := Containers.part (show Containers.component (shadow B)
    (connectedComponentIn (shadow B) p) from ⟨p,z,rfl⟩) (compact c)
  exact Subset.antisymm (Reconstruct.maximal s c ⟨a,e,f.trans (allowed B)⟩ j) j

theorem visible_point (c : IsCompact B) (b : IsConnected B) (s : shadow B = shadow Z)
    (i : direction k) : (B ∩ Z).Nonempty := by
  obtain ⟨p,a⟩ := b.nonempty
  let A := {t : ℝ | 0 ≤ t ∧ p+t • k ∈ B}
  have h : IsClosed A :=
    isClosed_Ici.inter (c.isClosed.preimage (show Continuous (fun t : ℝ => p+t • k) by fun_prop))
  have u : BddAbove A := by
    obtain ⟨r,d⟩ := c.exists_bound_of_continuousOn continuous_id.continuousOn
    refine ⟨(r+‖p‖)/‖k‖,?_⟩
    rintro t ⟨e,f⟩
    rw [le_div_iff₀ (norm_pos_iff.mpr i.1)]
    have l := norm_sub_le (p+t • k) p
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg e] at l
    exact l.trans (add_le_add (d _ f) le_rfl)
  have m := h.csSup_mem (show A.Nonempty from ⟨0,le_rfl,by simpa using a⟩) u
  obtain ⟨t,g,w⟩ := (show p+sSup A • k ∈ shadow Z from s ▸ contains _ m.2) k i
  obtain ⟨v,l,j⟩ := (show p+sSup A • k+t • k ∈ shadow B from s.symm ▸ contains _ w) k i
  have e : sSup A+t+v ≤ sSup A := by
    apply le_csSup u
    exact ⟨add_nonneg (add_nonneg m.1 g) l,by rwa [add_smul,add_smul,← add_assoc,← add_assoc]⟩
  have t0 : t = 0 := by linarith
  exact ⟨_,m.2,by simpa [t0] using w⟩

theorem unique (s : saturated B) (c : IsCompact B) (b : IsConnected B)
    (z : saturated Z) (a : IsCompact Z) (e : IsConnected Z) (h : shadow B = shadow Z) :
    B = Z := by
  obtain ⟨x,i,j⟩ := visible_point c b h (show direction (1:P) from
    ⟨one_ne_zero,fun _ => Or.inr (by simp)⟩)
  exact (recover s c b i).symm.trans
    ((congrArg (fun T => connectedComponentIn T x) h).trans (recover z a e j))

#print axioms contains
#print axioms visible
#print axioms ray_closed
#print axioms closed
#print axioms allowed
#print axioms compact
#print axioms equivalent
#print axioms past
#print axioms through_boundary
#print axioms boundary
#print axioms recover
#print axioms visible_point
#print axioms unique

end
end OrourkeSofa.Remote.Visibility
