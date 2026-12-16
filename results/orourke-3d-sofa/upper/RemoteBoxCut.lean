import RemoteBoxSum

/-!
# Parallel cuts with prescribed volumes

A slab estimate works with the ordinary product measure on the
three coordinates. Nullity on a separating plane allows both
pieces to include that plane.
-/

namespace OrourkeSofa.Remote.BoxCut

open Set MeasureTheory Metric BoxSum CompactFamily
noncomputable section

def low (i : Fin 3) (t : ℝ) := {p : P | p i ≤ t}
def high (i : Fin 3) (t : ℝ) := {p : P | t ≤ p i}

variable {A B : Set P} {i : Fin 3} {s t r : ℝ}

theorem closed_low (i : Fin 3) (t : ℝ) : IsClosed (low i t) :=
  isClosed_le (continuous_apply i) continuous_const

theorem closed_high (i : Fin 3) (t : ℝ) : IsClosed (high i t) :=
  isClosed_le continuous_const (continuous_apply i)

theorem split (A : Set P) (i : Fin 3) (t : ℝ) : A ∩ low i t ∪ A ∩ high i t = A :=
  Subset.antisymm (union_subset inter_subset_left inter_subset_left)
    (fun x hx => (le_total (x i) t).imp (fun m => ⟨hx,m⟩) (fun m => ⟨hx,m⟩))

theorem box (c : IsCompact A) : ∃ r, 0 ≤ r ∧ A ⊆ cube r := by
  obtain ⟨r,b⟩ := c.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max r 0,le_max_right _ _,fun x hx => ?_⟩
  have g (i) : |x i| ≤ max r 0 :=
    (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x i).trans ((b x hx).trans (le_max_left _ _)))
  exact ⟨fun i => (abs_le.mp (g i)).1,fun i => (abs_le.mp (g i)).2⟩

def edge (i : Fin 3) (s r : ℝ) : P := fun j => if j = i then s else r

theorem slab (a : 0 ≤ r) (h : s ≤ t) (i : Fin 3) :
    vol (Icc (edge i s (-r)) (edge i t r)) = (t-s)*(2*r)^2 := by
  have f : edge i s (-r) ≤ edge i t r := by
    intro j
    unfold edge
    split <;> linarith
  rw [volume_box f]
  fin_cases i <;> simp [edge,times3] <;> ring

theorem covered (h : A ⊆ cube r) (l : A ⊆ high i s) (u : A ⊆ low i t) :
    A ⊆ Icc (edge i s (-r)) (edge i t r) := by
  intro x hx
  constructor
  · intro j
    by_cases e : j = i
    · subst j
      simpa [edge] using (show s ≤ x i from l hx)
    simpa [edge,e] using ((h hx).1 j)
  intro j
  by_cases e : j = i
  · subst j
    simpa [edge] using (show x i ≤ t from u hx)
  simpa [edge,e] using ((h hx).2 j)

theorem add (a : IsCompact A) (b : IsCompact B) (u : A ⊆ low i t) (l : B ⊆ high i t) :
    vol (A ∪ B) = vol A + vol B := by
  obtain ⟨r,hr,d⟩ := box a
  have z := Grow.mono (covered (inter_subset_left.trans d) (inter_subset_right.trans l)
    (inter_subset_left.trans u)) isCompact_Icc
  rw [slab hr le_rfl,sub_self,zero_mul] at z
  have e : vol (A ∪ B) + vol (A ∩ B) = vol A + vol B :=
    measureReal_union_add_inter b.measurableSet a.measure_ne_top b.measure_ne_top
  linarith only [e,z,nonneg (A ∩ B)]

theorem step (c : IsCompact A) (d : A ⊆ cube r) (a : 0 ≤ r) (e : s ≤ t) (i : Fin 3) :
    dist (vol (A ∩ low i s)) (vol (A ∩ low i t)) ≤ dist (s*(2*r)^2) (t*(2*r)^2) := by
  have v := c.inter_right (closed_low i t)
  have w := c.inter_right (closed_low i s)
  have sub : A ∩ low i s ⊆ A ∩ low i t :=
    fun x hx => ⟨hx.1,(show x i ≤ s from hx.2).trans e⟩
  have less := Grow.mono sub v
  have f : (A ∩ low i t) \ (A ∩ low i s) ⊆ high i s :=
    fun x hx => show s ≤ x i from le_of_not_ge (fun g => hx.2 ⟨hx.1.1,g⟩)
  have up := Grow.mono (covered (sdiff_subset.trans (inter_subset_left.trans d)) f
    (sdiff_subset.trans inter_subset_right)) isCompact_Icc
  rw [slab a e] at up
  change volume.real _ ≤ _ at up
  rw [measureReal_sdiff sub w.measurableSet v.measure_ne_top] at up
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr less)]
  apply le_trans _ (neg_le_abs _)
  change vol _ - vol _ ≤ _ at up
  linarith

theorem continuous (c : IsCompact A) (i : Fin 3) :
    Continuous (fun t => vol (A ∩ low i t)) := by
  obtain ⟨r,a,d⟩ := box c
  have f : Continuous (fun t => t*(2*r)^2) := continuous_id.mul continuous_const
  apply Metric.continuous_iff.mpr
  intro t δ h
  obtain ⟨ε,b,e⟩ := Metric.continuous_iff.mp f t δ h
  refine ⟨ε,b,fun s hs => ?_⟩
  rcases le_total s t with l|l
  · exact (step c d a l i).trans_lt (e s hs)
  rw [dist_comm]
  exact (step c d a l i).trans_lt (by rw [dist_comm]; exact e s hs)

theorem divide (c : IsCompact A) (i : Fin 3) (l : 0 ≤ s) (h : s ≤ vol A) :
    ∃ t, vol (A ∩ low i t) = s ∧ vol (A ∩ high i t) = vol A - s := by
  obtain ⟨r,a,d⟩ := box c
  have start : A ∩ low i (-(r+1)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,b⟩
    have u : -r ≤ x i := (d hx).1 i
    have v : x i ≤ -(r+1) := b
    linarith
  have stop : A ∩ low i r = A := inter_eq_left.mpr (fun _ hx => (d hx).2 i)
  obtain ⟨t,_,e⟩ := intermediate_value_Icc (show -(r+1) ≤ r by linarith)
    (continuous c i).continuousOn (show s ∈ Icc (vol (A ∩ low i (-(r+1)))) (vol (A ∩ low i r))
      from by rw [start,stop]; simpa [vol] using And.intro l h)
  have k := add (c.inter_right (closed_low i t)) (c.inter_right (closed_high i t))
    inter_subset_right inter_subset_right
  change vol (A ∩ low i t) = s at e
  rw [split,e] at k
  exact ⟨t,e,by linarith⟩

#print axioms closed_low
#print axioms closed_high
#print axioms split
#print axioms box
#print axioms slab
#print axioms covered
#print axioms add
#print axioms step
#print axioms continuous
#print axioms divide

end
end OrourkeSofa.Remote.BoxCut
