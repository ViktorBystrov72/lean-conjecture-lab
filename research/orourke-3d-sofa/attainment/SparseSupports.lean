import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sparse positive heights control contact selections

A point of a graph may have its own sequence of available heights.
No uniform bound on the ratio of successive heights is assumed.
This file checks the scalar argument in LIPSCHITZ_CONTACTS.md.
-/

open Set Metric

namespace OrourkeSofa.SparseSupports

/-- The same bound holds on a whole interval if it holds on balls of
arbitrarily small radii at each point, using the radius on the right. -/
theorem propagate {a b C : ℝ} (hab : a ≤ b) (pos : 0 < C) (u : ℝ → ℝ)
    (localBound : ∀ x ∈ Icc a b, ∀ ε : ℝ, 0 < ε →
      ∃ h ∈ Ioo 0 ε, ∀ y ∈ Icc a b, |y-x| ≤ h → |u y - u x| ≤ C*h) :
    |u b - u a| ≤ C*(b-a) := by
  have cont : ContinuousOn u (Icc a b) := by
    intro x hx
    refine Metric.continuousWithinAt_iff.mpr ?_
    intro ε hε
    obtain ⟨h,⟨hp,hl⟩,bound⟩ := localBound x hx (ε/C) (by positivity)
    refine ⟨h,hp,?_⟩
    intro y hy hyx
    rw [Real.dist_eq] at hyx ⊢
    exact (bound y hy hyx.le).trans_lt (by
      rw [mul_comm]
      exact (lt_div_iff₀ pos).mp hl)
  let S := {x ∈ Icc a b | |u x - u a| ≤ C*(x-a)}
  have ha : a ∈ S := ⟨⟨le_rfl,hab⟩,by simp⟩
  have comp : IsCompact S := by
    refine (isCompact_Icc (a := a) (b := b)).of_isClosed_subset ?_ (fun _ h => h.1)
    exact isClosed_Icc.isClosed_le (cont.sub continuousOn_const).abs
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  obtain ⟨x,hx,mx⟩ := comp.exists_isMaxOn ⟨a,ha⟩ continuousOn_id
  rcases hx.1.2.eq_or_lt with eq|lt
  · rw [← eq]
    exact hx.2
  obtain ⟨h,⟨hp,hl⟩,bound⟩ := localBound x hx.1 (b-x) (sub_pos.mpr lt)
  have hy : x+h ∈ Icc a b := ⟨by linarith [hx.1.1],by linarith⟩
  have step := bound (x+h) hy (by rw [add_sub_cancel_left,abs_of_pos hp])
  have ok : x+h ∈ S := by
    refine ⟨hy,?_⟩
    linarith only [step,hx.2,abs_sub_le (u (x+h)) (u x) (u a)]
  exact ((show x+h ≤ x from mx ok).not_gt (by linarith)).elim

/-- At each available height, the two supporting-plane estimates give
a local modulus on a horizontal interval of that same radius. -/
lemma atHeight {K h t U V : ℝ} (hk : 1 ≤ K) (hp : 0 < h) (d : |t| ≤ h)
    (sum : |U+V| ≤ K*|t|)
    (upper : h*U ≤ (h^2 + K^2*t^2)/2)
    (lower : h*V ≤ (h^2 + K^2*t^2)/2) :
    |U| ≤ (K^2+K)*h := by
  have kp : 0 ≤ K := by linarith
  have c : t^2 ≤ h^2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) d 2
  have p := mul_le_mul_of_nonneg_left c (sq_nonneg K)
  have m := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ K^2 by nlinarith) (sq_nonneg h)
  have q := mul_le_mul_of_nonneg_left (abs_le.mp
    (sum.trans (mul_le_mul_of_nonneg_left d kp))).1 hp.le
  have kh := mul_nonneg kp (sq_nonneg h)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    nlinarith only [upper,lower,p,m,q,kh]

theorem vertical {a b K : ℝ} (hab : a ≤ b) (hk : 1 ≤ K) (u v : ℝ → ℝ)
    (sum : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |(u y-u x) + (v y-v x)| ≤ K*|y-x|)
    (heights : ∀ x ∈ Icc a b, ∀ ε : ℝ, 0 < ε →
      ∃ h ∈ Ioo 0 ε, ∀ y ∈ Icc a b,
        h*(u y-u x) ≤ (h^2 + K^2*(y-x)^2)/2 ∧
        h*(v y-v x) ≤ (h^2 + K^2*(y-x)^2)/2) :
    |u b - u a| ≤ (K^2+K)*(b-a) := by
  refine propagate hab (by nlinarith) u ?_
  intro x hx ε hε
  obtain ⟨h,hh,m⟩ := heights x hx ε hε
  exact ⟨h,hh,fun y hy d =>
    atHeight hk hh.1 d (sum x hx y hy) (m y hy).1 (m y hy).2⟩

/-- Recover the horizontal estimate from monotonicity in the
direction joining two slopes and control of the vertical component. -/
lemma horizontal {K t s x y : ℝ} (hk : 1 ≤ K) (ht : 0 < t)
    (hs : |s| ≤ K*t) (hy : |y| ≤ (K^2+K)*t)
    (mono : 0 ≤ t*x+s*y) (total : t*x+s*y ≤ K^2*t^2) :
    |x| ≤ (K^2+K*(K^2+K))*t := by
  have kp : 0 < K := by linarith
  have p : |s*y| ≤ (K*t)*((K^2+K)*t) := by
    rw [abs_mul]
    exact mul_le_mul hs hy (abs_nonneg _) (by positivity)
  have q := abs_le.mp p
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ ht <;>
    nlinarith only [mono,total,q.1,q.2,sq_nonneg (K*t)]

/-- The mixed product in the inverse Hessian metric, multiplied
by the determinant, is the transverse coefficient times a*b. -/
lemma transverse (a b l m d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a*(d*b-(l+m)*m) + l*((a+b)*m-(l+m)*b) =
      a*b*(d-l^2/a-m^2/b) := by
  field_simp
  ring

#print axioms vertical
#print axioms horizontal
#print axioms transverse

end OrourkeSofa.SparseSupports
