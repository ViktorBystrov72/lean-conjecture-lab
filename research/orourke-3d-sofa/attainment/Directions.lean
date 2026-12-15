import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

open Set Metric Topology Filter
noncomputable section

/-!
# Scalar projections of a continuum approached from outside

A dense set of base points has external short secants as close to the
kernel of any prescribed real linear functional as desired. The base
point works simultaneously for all functionals. See LOCAL_GEOMETRY.md.
-/

namespace OrourkeSofa.Directions

variable {E : Type*} [MetricSpace E] {C T : Set E}

private lemma local_interval [PreconnectedSpace E] (f : E → ℝ) (hf : Continuous f)
    {p z : E} {r b : ℝ} (hr : 0 < r) (hz : r < dist z p) (hb : 0 < b)
    (gap : ∀ q, dist q p = r → b ≤ |f q - f p|) :
    (interior (f '' closedBall p r)).Nonempty := by
  by_contra no
  have missing (s : Set ℝ) (hs : IsOpen s) (ne : s.Nonempty) :
      ∃ u ∈ s, u ∉ f '' closedBall p r := by
    by_contra! h
    exact no (ne.mono (interior_maximal h hs))
  obtain ⟨l,⟨hl,hl'⟩,nl⟩ := missing (Ioo (f p - b) (f p))
    isOpen_Ioo (nonempty_Ioo.mpr (by linarith))
  obtain ⟨u,⟨hu,hu'⟩,nu⟩ := missing (Ioo (f p) (f p + b))
    isOpen_Ioo (nonempty_Ioo.mpr (by linarith))
  have e : ball p r ∩ f ⁻¹' Ioo l u = closedBall p r ∩ f ⁻¹' Icc l u := by
    refine Subset.antisymm (inter_subset_inter ball_subset_closedBall
      (preimage_mono Ioo_subset_Icc_self)) ?_
    rintro q ⟨hq,h₁,h₂⟩
    have h₃ : dist q p ≠ r := by
      intro h
      exact (gap q h).not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)
    exact ⟨mem_ball.mpr ((mem_closedBall.mp hq).lt_of_ne h₃),
      h₁.lt_of_ne (fun h => nl ⟨q,hq,h.symm⟩),
      h₂.lt_of_ne (fun h => nu ⟨q,hq,h⟩)⟩
  have cl : IsClopen (ball p r ∩ f ⁻¹' Ioo l u) := by
    exact ⟨e.symm ▸ (isClosed_closedBall.inter (isClosed_Icc.preimage hf)),
      isOpen_ball.inter (isOpen_Ioo.preimage hf)⟩
  have hz' : z ∈ ball p r ∩ f ⁻¹' Ioo l u := by
    rw [cl.eq_univ ⟨p, mem_ball_self hr,hl',hu⟩]
    exact mem_univ _
  exact (mem_ball.mp hz'.1).not_ge hz.le

/-- External witnesses of failure of a scalar lower bound. -/
def small (C T : Set E) (f : E → ℝ) (r b : ℝ) : Set C :=
  {p | ∃ q ∈ T \ C, dist q p.val < r ∧ |f q - f p.val| < b * dist q p.val}

theorem small_open (f : E → ℝ) (hf : Continuous f) (r b : ℝ) :
    IsOpen (small C T f r b) := by
  have eq : small C T f r b = ⋃ q ∈ T \ C,
      {p : C | dist q p.val < r} ∩ {p : C | |f q - f p.val| < b * dist q p.val} := by
    ext
    simp [small,and_comm,and_assoc]
  rw [eq]
  refine isOpen_biUnion (fun q _ => IsOpen.inter ?_ ?_)
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt (by fun_prop) (by fun_prop)

theorem small_dense [PreconnectedSpace C] [Nontrivial C]
    (h : C ⊆ closure (T \ C)) (f : E → ℝ) (hf : Continuous f)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    Dense (small C T f r b) := by
  refine dense_iff_inter_open.mpr ?_
  rintro U ho ⟨p,hp⟩
  obtain ⟨s,hs,hU⟩ := Metric.isOpen_iff.mp ho _ hp
  obtain ⟨z,hz⟩ := exists_ne p
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hs (lt_min (show 0 < r/3 by linarith)
    (dist_pos.mpr hz)))
  obtain ⟨ts,tr,tz⟩ := show t < s ∧ t < r/3 ∧ t < dist z p by
    simpa only [lt_min_iff] using ht'
  by_contra miss
  have lb (x : C) (hx : x ∈ closedBall p t) (q : E) (hq : q ∈ T \ C)
      (near : dist q x.val < r) : b * dist q x.val ≤ |f q - f x.val| := by
    by_contra! lt
    exact miss ⟨x,hU (closedBall_subset_ball ts hx),q,hq,near,lt⟩
  let g : C → ℝ := fun y => f y.val
  have hg : Continuous g := hf.comp continuous_subtype_val
  have outer (x : C) (hx : x ∈ closedBall p t) :
      b * dist x.val p.val ≤ |f x.val - f p.val| := by
    have hc : IsClosed {q : E | r ≤ dist q p.val ∨
        b * dist q p.val ≤ |f q - f p.val|} := by
      change IsClosed ({q : E | r ≤ dist q p.val} ∪
        {q : E | b * dist q p.val ≤ |f q - f p.val|})
      apply IsClosed.union
      · exact isClosed_le continuous_const (by fun_prop)
      · exact isClosed_le (by fun_prop) (by fun_prop)
    have sub : T \ C ⊆ {q : E | r ≤ dist q p.val ∨
        b * dist q p.val ≤ |f q - f p.val|} := by
      intro q hq
      exact or_iff_not_imp_left.mpr (fun hn => lb p (mem_closedBall_self ht.le)
        q hq (lt_of_not_ge hn))
    exact (closure_minimal sub hc (h x.property)).resolve_left
      (not_le.mpr (lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith : t < r)))
  obtain ⟨v,hv⟩ := local_interval g hg ht tz (mul_pos hb ht) (by
    intro q eq
    have H := outer q (mem_closedBall.mpr eq.le)
    rw [← Subtype.dist_eq, eq] at H
    exact H)
  obtain ⟨x,hx,he⟩ := interior_subset hv
  have nh : f ⁻¹' interior (g '' closedBall p t) ∩ ball x.val (r/3) ∈ 𝓝 x.val :=
    inter_mem ((isOpen_interior.preimage hf).mem_nhds (show f x.val ∈ _ from he ▸ hv))
      (ball_mem_nhds _ (by linarith))
  obtain ⟨q,⟨⟨y,hy,eq⟩,hn⟩,hq⟩ :=
    let ⟨q,hq,hq'⟩ := mem_closure_iff_nhds.mp (h x.property) _ nh
    show ∃ q ∈ (f ⁻¹' (g '' closedBall p t)) ∩ ball x.val (r/3), q ∈ T \ C from
      ⟨q,⟨show f q ∈ g '' closedBall p t from interior_subset hq.1,hq.2⟩,hq'⟩
  have near : dist q y.val < r := by
    have h₁ : dist x.val p.val ≤ t := mem_closedBall.mp hx
    have h₂ : dist p.val y.val ≤ t := by rw [dist_comm]; exact mem_closedBall.mp hy
    linarith [mem_ball.mp hn,dist_triangle q x.val p.val,dist_triangle q p.val y.val]
  have neq : q ≠ y.val := by rintro rfl; exact hq.2 y.property
  have hl := lb y hy q hq near
  change f y.val = f q at eq
  rw [eq, sub_self, abs_zero] at hl
  exact (mul_pos hb (dist_pos.mpr neq)).not_ge hl

section Linear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {B S : Set F}

/-- A point where external secants approach every scalar kernel. -/
def slices (B S : Set F) (x : F) : Prop :=
  ∀ (f : F →L[ℝ] ℝ) (r : ℝ), 0 < r →
    ∃ y ∈ S \ B, dist y x < r ∧ |f (y - x)| < r * dist y x

/-- One dense set of base points works for all scalar linear projections. -/
theorem dense_slices [CompactSpace B] [PreconnectedSpace B] [Nontrivial B]
    (h : B ⊆ closure (S \ B)) :
    Dense {x : B | slices B S x.val} := by
  let g := TopologicalSpace.denseSeq (F →L[ℝ] ℝ)
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  let U (i : ℕ × ℕ) := small B S (g i.1) (d i.2) (d i.2)
  have G : Dense (⋂ i, U i) := dense_iInter_of_isOpen
    (fun i => small_open _ (g i.1).continuous _ _)
    (fun i => small_dense h _ (g i.1).continuous (hd i.2) (hd i.2))
  refine G.mono ?_
  intro x hx f r hr
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0 < r/2 by linarith)
  obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq (F →L[ℝ] ℝ)).exists_dist_lt
    f (show 0 < r/2 by linarith)
  change dist f (g i) < r/2 at hi
  rw [dist_eq_norm] at hi
  change d j < r/2 at hj
  obtain ⟨y,hy,hr',hg⟩ := mem_iInter.mp hx (i,j)
  refine ⟨y,hy,hr'.trans (show d j < r by linarith),?_⟩
  have nd : 0 < dist y x.val :=
    dist_pos.mpr (fun he => hy.2 (he.symm ▸ x.property))
  have h₁ := (f - g i).le_opNorm (y - x.val)
  rw [sub_apply,Real.norm_eq_abs,← dist_eq_norm y x.val] at h₁
  have h₂ := (h₁.trans_lt (mul_lt_mul_of_pos_right hi nd))
  change |g i y - g i x.val| < d j * dist y x.val at hg
  rw [← map_sub] at hg
  have h₃ := hg.trans (mul_lt_mul_of_pos_right hj nd)
  have h₄ := abs_add_le (f (y-x.val) - g i (y-x.val)) (g i (y-x.val))
  rw [sub_add_cancel] at h₄
  linarith

/-- Unit limits of secants at x going to points of A. -/
def directions (A : Set F) (x : F) : Set F :=
  {v | ‖v‖ = 1 ∧ ∃ y : ℕ → F, (∀ n, y n ∈ A ∧ y n ≠ x) ∧
     Tendsto y atTop (𝓝 x) ∧
     Tendsto (fun n => (dist (y n) x)⁻¹ • (y n - x)) atTop (𝓝 v)}

/-- Every plane through zero contains a unit limiting direction,
even when the approximating points must be outside the continuum. -/
theorem kernel {x : F} (hx : x ∈ B) (h : slices B S x) (f : F →L[ℝ] ℝ) :
    ∃ v ∈ directions (S \ B) x, f v = 0 := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have pos (n : ℕ) : 0 < r n :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  have lim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose y hy hd hs using fun n => h f _ (pos n)
  have hn (n : ℕ) : y n ≠ x := fun eq => (hy n).2 (eq.symm ▸ hx)
  have dp (n : ℕ) := dist_pos.mpr (hn n)
  have ly : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le) lim)
  let z (n : ℕ) := (dist (y n) x)⁻¹ • (y n - x)
  have hz (n : ℕ) : z n ∈ sphere (0 : F) 1 := by
    rw [mem_sphere,dist_zero_right]
    dsimp [z]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (dp n).le),
      ← dist_eq_norm (y n) x,inv_mul_cancel₀ (dp n).ne']
  obtain ⟨v,hv,φ,hφ,conv⟩ := (isCompact_sphere (0 : F) 1).tendsto_subseq hz
  have lf : Tendsto (fun n => f (z n)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) ?_ lim
    intro n
    simp only [z,map_smul,smul_eq_mul,dist_zero_right,Real.norm_eq_abs,abs_mul,
      abs_of_pos (inv_pos.mpr (dp n))]
    exact (inv_mul_le_iff₀ (dp n)).mpr (by rw [mul_comm]; exact (hs n).le)
  refine ⟨v,⟨by simpa only [mem_sphere,dist_zero_right] using hv,
    y ∘ φ,fun n => ⟨hy _,hn _⟩,ly.comp hφ.tendsto_atTop,conv⟩,?_⟩
  exact tendsto_nhds_unique ((f.continuous.tendsto v).comp conv)
    (lf.comp hφ.tendsto_atTop)

end Linear

#print axioms small_dense
#print axioms dense_slices
#print axioms kernel

end OrourkeSofa.Directions
