import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two possibly disjoint half turns

The comparison uses one preconnected set of poses at each end.
Different rotations and time parameters are allowed. The same real
station coordinate is used on both sides, so the short starting
window changes sides in the second comparison.
-/

namespace OrourkeSofa.HalfTurns

open Set MeasureTheory
noncomputable section

/-- Only the height and *one* transverse coordinate at a time are
needed. A displacement (a,M) is a station displacement along (x,y)
plus a projected entrance-square error (u,v). -/
theorem planar {a M x y t u v : ℝ} (ha : |a| ≤ 1) (hm : 3 ≤ M)
    (h₁ : a = t*x+u) (h₂ : M = t*y+v) (sq : u^2+v^2 ≤ 2) : |x| ≤ |y| := by
  have det : (M*x-a*y)^2 ≤ 2*(x^2+y^2) := by
    have e : (M*x-a*y)^2+(u*x+v*y)^2 = (u^2+v^2)*(x^2+y^2) := by
      rw [h₁,h₂]
      ring
    linarith only [e,sq_nonneg (u*x+v*y),
      mul_le_mul_of_nonneg_right sq (show 0 ≤ x^2+y^2 by positivity)]
  by_contra! h
  have p : 0 < |x| := (abs_nonneg y).trans_lt h
  have r : 2*|x| < |M*x-a*y| := by
    have k := abs_sub_abs_le_abs_sub (M*x) (a*y)
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ M by linarith)] at k
    linarith only [k,mul_le_mul_of_nonneg_right hm p.le,
      mul_le_mul_of_nonneg_right ha (abs_nonneg y),h]
  have e := pow_lt_pow_left₀ r (by positivity) (by decide : 2 ≠ 0)
  have f := pow_lt_pow_left₀ h (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [mul_pow,sq_abs,sq_abs] at e
  rw [sq_abs,sq_abs] at f
  linarith

theorem anchors {a b M x y z t u v w : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hm : 3 ≤ M) (h₁ : a = t*x+u) (h₂ : M = t*y+v) (h₃ : b = t*z+w)
    (sq : u^2+v^2+w^2 ≤ 2) (norm : x^2+y^2+z^2 = 1) :
    |x| ≤ |y| ∧ |z| ≤ |y| ∧ y ≠ 0 := by
  have h := planar ha hm h₁ h₂ (by linarith [sq_nonneg w])
  have k := planar hb hm h₃ h₂ (by linarith [sq_nonneg u])
  refine ⟨h,k,?_⟩
  rintro rfl
  simp only [abs_zero,abs_nonpos_iff] at h k
  norm_num [h,k] at norm

/-- One station escapes the two short starting intervals. -/
theorem escape {S : Set ℝ} {t l r a b : ℝ} (big : ENNReal.ofReal t < volume S)
    (ht : 0 ≤ t) (small : a ≤ t/2) (tiny : b ≤ t/2) :
    ∃ s ∈ S, s ∉ Icc (r-b) r ∧ s ∉ Icc l (l+a) := by
  by_contra! h
  have sub : S ⊆ Icc (r-b) r ∪ Icc l (l+a) := by
    intro s hs
    exact or_iff_not_imp_left.mpr (h s hs)
  refine big.not_ge ((measure_mono sub).trans ((measure_union_le _ _).trans ?_))
  rw [Real.volume_Icc,Real.volume_Icc]
  calc
    _ ≤ ENNReal.ofReal (t/2) + ENNReal.ofReal (t/2) :=
      add_le_add (ENNReal.ofReal_le_ofReal (by linarith))
        (ENNReal.ofReal_le_ofReal (by linarith))
    _ = _ := by
      have h₂ : 0 ≤ t/2 := by linarith
      rw [← ENNReal.ofReal_add h₂ h₂,add_halves]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

structure Windows (X : Type*) [TopologicalSpace X] (S : Set ℝ) where
  K : Set X
  start : X
  mark : X
  L : X → ℝ
  R : X → ℝ
  a : X → ℝ
  b : X → ℝ
  first : start ∈ K
  last : mark ∈ K
  conn : IsPreconnected K
  cont : ContinuousOn (fun s => L s + a s + (R s - b s)) K
  cover : ∀ s ∈ K, S ⊆ Icc (L s) (L s+a s) ∪ Icc (R s-b s) (R s)

variable {S : Set ℝ}

def split (A : Windows X S) : Prop :=
  ∀ s ∈ A.K, A.L s + A.a s < A.R s - A.b s

theorem side (A : Windows X S) (gap : split A) {x : ℝ} (hx : x ∈ S)
    {i j : X} (hi : i ∈ A.K) (hj : j ∈ A.K)
    (left : x ∈ Icc (A.L i) (A.L i+A.a i)) (right : x ∈ Icc (A.R j-A.b j) (A.R j)) :
    False := by
  have f : 2*x ≤ A.L i + A.a i + (A.R i - A.b i) := by linarith [left.2,gap i hi]
  have g : A.L j + A.a j + (A.R j - A.b j) ≤ 2*x := by linarith [right.1,gap j hj]
  obtain ⟨s,hs,e⟩ := A.conn.intermediate_value hj hi A.cont ⟨g,f⟩
  rcases A.cover s hs hx with h|h
  · linarith [h.2,gap s hs]
  · linarith [h.1,gap s hs]

/-- At both marked diagonals there is a common occupied station in
the indicated pair of windows if no meeting has already occurred. -/
theorem common (A : Windows X S) (B : Windows Y S) {t : ℝ}
    (big : ENNReal.ofReal t < volume S) (ht : 0 ≤ t)
    (h : A.b A.start ≤ t/2) (k : B.a B.start ≤ t/2)
    (ha : split A) (hb : split B) :
    ∃ x ∈ S, x ∈ Icc (A.L A.mark) (A.L A.mark + A.a A.mark) ∧
      x ∈ Icc (B.R B.mark - B.b B.mark) (B.R B.mark) := by
  obtain ⟨x,hx,i,j⟩ := escape (r:=A.R A.start) (l:=B.L B.start) big ht k h
  have a := (A.cover _ A.first hx).resolve_right i
  have b := (B.cover _ B.first hx).resolve_left j
  exact ⟨x,hx,(A.cover _ A.last hx).resolve_right (side A ha hx A.first A.last a),
    (B.cover _ B.last hx).resolve_left (fun u => side B hb hx B.last B.first u b)⟩

theorem mixed_span (A : Windows X S) (B : Windows Y S) {t : ℝ}
    (big : ENNReal.ofReal t < volume S) (ht : 0 ≤ t)
    (h : A.b A.start ≤ t/2) (k : B.a B.start ≤ t/2)
    (ha : split A) (hb : split B) :
    B.R B.mark - A.L A.mark ≤ A.a A.mark + B.b B.mark := by
  obtain ⟨_,_,i,j⟩ := common A B big ht h k ha hb
  linarith only [i.2,j.1]

theorem wall_slope {F p q h r cap : ℝ} (hf : 0 < F) (hh : 1 ≤ F*h)
    (hp : |p| ≤ cap) (hq : |q| ≤ r*h) (pay : cap*r < 1) :
    1-cap*r ≤ F*(h+p*q) := by
  have hc := (abs_nonneg p).trans hp
  have g : -(cap*(r*h)) ≤ p*q := by
    have e := mul_le_mul hp hq (abs_nonneg _) hc
    rw [← abs_mul] at e
    exact (abs_le.mp e).1
  linarith only [mul_le_mul_of_nonneg_left g hf.le,
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr pay.le)]

/-- l and r are the reciprocals of the two planar lengths.
The mixed outer span at the other line is at least t. -/
theorem slice {k t m c F d g l r f h A B : ℝ} (ht : 0 ≤ t) (hf : 0 < F) (hd : 0 ≤ d)
    (hg : 0 < g) (hl : 0 < l) (hr : 0 < r) (scale : k*t = 2*m)
    (k₁ : k*l ≤ 1) (k₂ : k*r ≤ 1) (a : g ≤ F*f) (b : g ≤ F*h)
    (left : A ≤ c*l+c*r) (right : t ≤ B) (slope : A-B = d*(l*f+r*h)) :
    d ≤ F*(c-m)/g := by
  have room : m*(l+r) ≤ t := by
    linarith only [mul_le_mul_of_nonneg_right k₁ ht,mul_le_mul_of_nonneg_right k₂ ht,
      congrArg (fun z : ℝ => z*(l+r)) scale]
  have flow : d*g*(l+r) ≤ F*(A-B) := by
    rw [slope]
    linarith only [mul_le_mul_of_nonneg_left a (mul_nonneg hd hl.le),
      mul_le_mul_of_nonneg_left b (mul_nonneg hd hr.le)]
  apply (le_div_iff₀ hg).mpr
  apply le_of_mul_le_mul_right _ (add_pos hl hr)
  linarith only [flow,mul_le_mul_of_nonneg_left left hf.le,
    mul_le_mul_of_nonneg_left (room.trans right) hf.le]

/-- Consistent signs on finitely many closed pieces glue even on
a preconnected set without paths. Include i = j in the overlap test. -/
theorem sign_cover {ι : Type*} [Finite ι] {K : Set X} (hk : IsPreconnected K)
    (E : ι → Set X) (f : ι → X → ℝ) (closed : ∀ i, IsClosed (E i))
    (cont : ∀ i, Continuous (f i)) (cover : K ⊆ ⋃ i, E i)
    (agree : ∀ s ∈ K, ∀ i j, s ∈ E i → s ∈ E j → 0 < f i s * f j s)
    {x : X} {i : ι} (hx : x ∈ K) (hi : x ∈ E i) (start : 0 < f i x) :
    ∀ s ∈ K, ∀ j, s ∈ E j → 0 < f j s := by
  let P := ⋃ i, E i ∩ {s | 0 ≤ f i s}
  let N := ⋃ i, E i ∩ {s | f i s ≤ 0}
  have p : IsClosed P := isClosed_iUnion_of_finite (fun i =>
    (closed i).inter (isClosed_le continuous_const (cont i)))
  have n : IsClosed N := isClosed_iUnion_of_finite (fun i =>
    (closed i).inter (isClosed_le (cont i) continuous_const))
  have sub : K ⊆ P ∪ N := by
    intro y hy
    obtain ⟨k,hk'⟩ := mem_iUnion.mp (cover hy)
    rcases le_total 0 (f k y) with h|h
    · exact Or.inl (mem_iUnion.mpr ⟨k,hk',h⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨k,hk',h⟩)
  intro s hs j hj
  by_contra! h
  obtain ⟨y,hy,a,b⟩ := isPreconnected_closed_iff.mp hk P N p n sub
    ⟨x,hx,mem_iUnion.mpr ⟨i,hi,start.le⟩⟩ ⟨s,hs,mem_iUnion.mpr ⟨j,hj,h⟩⟩
  obtain ⟨u,hu,f₁⟩ := mem_iUnion.mp a
  obtain ⟨v,hv,f₂⟩ := mem_iUnion.mp b
  exact (agree y hy u v hu hv).not_ge (mul_nonpos_of_nonneg_of_nonpos f₁ f₂)

/-- Cut a continuum into two closed pieces. Each component of the
first piece has a point in the second. This chooses a single diagonal
mark, and then a smaller connected set for each starting yaw. -/
theorem cut [T2Space X] {A B : Set X} {x : X} (compact : IsCompact A)
    (closed : IsClosed B) (conn : IsPreconnected (A ∪ B)) (hx : x ∈ A) (hb : B.Nonempty) :
    ∃ T ⊆ A, IsCompact T ∧ IsConnected T ∧ x ∈ T ∧ (T ∩ B).Nonempty := by
  let _ := isCompact_iff_compactSpace.mp compact
  let p : A := ⟨x,hx⟩
  let f : A → X := Subtype.val
  have cf : Continuous f := continuous_subtype_val
  have m : p ∈ connectedComponent p := mem_connectedComponent
  refine ⟨f '' connectedComponent p,?_,isClosed_connectedComponent.isCompact.image cf,
    isConnected_connectedComponent.image _ cf.continuousOn,mem_image_of_mem f m,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact z.2
  by_contra h
  have d : Disjoint (f ⁻¹' B) (connectedComponent p) := by
    exact disjoint_left.mpr fun y hy ha => h ⟨f y,mem_image_of_mem _ ha,hy⟩
  rw [connectedComponent_eq_iInter_isClopen] at d
  obtain ⟨s,hs⟩ := (closed.preimage cf).isCompact.elim_finite_subfamily_closed
    _ (fun v : { v : Set A // IsClopen v ∧ p ∈ v } => v.2.1.1) d
  let U := ⋂ (i : { v : Set A // IsClopen v ∧ p ∈ v }) (_ : i ∈ s), i.val
  have hu : IsClopen U := isClopen_biInter_finset fun i _ => i.2.1
  have hp : p ∈ U := mem_iInter₂.mpr fun i _ => i.2.2
  have j : A ∪ B ⊆ (f '' U) ∪ ((f '' Uᶜ) ∪ B) := by
    rintro y (ha|hy)
    · by_cases k : (⟨y,ha⟩ : A) ∈ U
      · exact Or.inl (mem_image_of_mem f k)
      · exact Or.inr (Or.inl ⟨⟨y,ha⟩,k,rfl⟩)
    · exact Or.inr (Or.inr hy)
  obtain ⟨b,bb⟩ := hb
  obtain ⟨_,_,⟨z,hz,rfl⟩,hb'⟩ := isPreconnected_closed_iff.mp conn _ _
    (hu.isClosed.isCompact.image cf).isClosed
    ((hu.compl.isClosed.isCompact.image cf).isClosed.union closed) j
    ⟨x,Or.inl hx,mem_image_of_mem f hp⟩ ⟨b,Or.inr bb,Or.inr bb⟩
  rcases hb' with ⟨v,hv,e⟩|hB
  · exact hv ((show v = z from Subtype.ext e).symm ▸ hz)
  · exact disjoint_left.mp hs hB hz

#print axioms planar
#print axioms anchors
#print axioms escape
#print axioms side
#print axioms common
#print axioms mixed_span
#print axioms wall_slope
#print axioms slice
#print axioms sign_cover
#print axioms cut

end
end OrourkeSofa.HalfTurns
