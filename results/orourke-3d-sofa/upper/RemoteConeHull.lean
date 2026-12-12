import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A fixed list of cones for all rigid poses

For two orthonormal vectors a,b in real three-space, some nonzero k
with entries in {-1,0,1} satisfies both a·k > 1/3 and b·k > 1/3.
Consequently every closed right-angle clause valid on a set remains
valid at every point that sees that set through all 26 forward cones.
-/

namespace OrourkeSofa.RemoteConeHull

open scoped RealInnerProductSpace
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma sorted {x y z : ℝ} (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (h1 : x ≤ 13/10) (h2 : x+y ≤ 43/25) (h3 : x+y+z ≤ 103/50) :
    x^2 + y^2 + z^2 < 2 := by
  have h : x^2 + y^2 + z^2 ≤ 13/10*x + 21/50*y + 17/50*z := by
    linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left h3 hz]
  linarith

private lemma large_sum {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hn : x^2 + y^2 + z^2 = 2) :
    13/10 < x ∨ 13/10 < y ∨ 13/10 < z ∨ 43/25 < x+y ∨ 43/25 < x+z ∨
      43/25 < y+z ∨ 103/50 < x+y+z := by
  by_contra! h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  rcases le_total y x with hyx | hxy
  · rcases le_total z y with hzy | hyz
    · linarith [sorted hz hzy hyx h1 h4 h7]
    · rcases le_total z x with hzx | hxz
      · linarith [sorted hy hyz hzx h1 h5 (by linarith)]
      · linarith [sorted hy hyx hxz h3 (by linarith) (by linarith)]
  · rcases le_total z x with hzx | hxz
    · linarith [sorted hz hzx hxy h2 (by linarith) (by linarith)]
    · rcases le_total z y with hzy | hyz
      · linarith [sorted hx hxz hzy h2 h6 (by linarith)]
      · linarith [sorted hx hxy hyz h3 (by linarith) (by linarith)]

def Direction (k : E) : Prop := k ≠ 0 ∧ ∀ i, k i = 0 ∨ |k i| = 1

private def sign (x : ℝ) : ℝ := if x < 0 then -1 else 1

private lemma sign_abs (x : ℝ) : |sign x| = 1 := by
  unfold sign
  split <;> norm_num

private lemma sign_mul (x : ℝ) : sign x * x = |x| := by
  unfold sign
  split
  · next h => rw [abs_of_neg h]; ring
  · next h => rw [abs_of_nonneg (not_lt.mp h), one_mul]

private lemma sign_sq (x : ℝ) : sign x ^ 2 = 1 := by
  rw [← sq_abs, sign_abs, one_pow]

private def vec (x y z : ℝ) : E := WithLp.toLp 2 ![x, y, z]

private lemma vec_sq (x y z : ℝ) : ‖vec x y z‖ ^ 2 = x^2+y^2+z^2 := by
  simp [vec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma vec_dot (x y z : ℝ) (a : E) :
    ⟪a, vec x y z⟫ = x * a 0 + y * a 1 + z * a 2 := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_three]

private def Large (r t : ℝ) : Prop :=
  (r = 1 ∧ 13/10 < t) ∨ (r = 2 ∧ 43/25 < t) ∨ (r = 3 ∧ 103/50 < t)

private lemma chosen (s : E) (hs : ‖s‖ ^ 2 = 2) :
    ∃ k : E, Direction k ∧ Large (‖k‖ ^ 2) ⟪s, k⟫ := by
  have h : |s 0|^2 + |s 1|^2 + |s 2|^2 = 2 := by
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] using hs
  suffices h' : ∃ k : E, (∀ i, k i = 0 ∨ |k i| = 1) ∧ Large (‖k‖ ^ 2) ⟪s, k⟫ by
    obtain ⟨k, hk, hl⟩ := h'
    refine ⟨k, ⟨?_, hk⟩, hl⟩
    intro h0
    rw [h0, norm_zero] at hl
    norm_num [Large] at hl
  rcases large_sum (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) h with
    h0 | h1 | h2 | h01 | h02 | h12 | h012
  · refine ⟨vec (sign (s 0)) 0 0, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [vec, sign_abs]
    · exact Or.inl (by simp [vec_sq, vec_dot, sign_sq, sign_mul, h0])
  · refine ⟨vec 0 (sign (s 1)) 0, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [vec, sign_abs]
    · exact Or.inl (by simp [vec_sq, vec_dot, sign_sq, sign_mul, h1])
  · refine ⟨vec 0 0 (sign (s 2)), ?_, ?_⟩
    · intro i; fin_cases i <;> simp [vec, sign_abs]
    · exact Or.inl (by simp [vec_sq, vec_dot, sign_sq, sign_mul, h2])
  · refine ⟨vec (sign (s 0)) (sign (s 1)) 0, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [vec, sign_abs]
    · exact Or.inr (Or.inl (by norm_num [vec_sq, vec_dot, sign_sq, sign_mul]; exact h01))
  · refine ⟨vec (sign (s 0)) 0 (sign (s 2)), ?_, ?_⟩
    · intro i; fin_cases i <;> simp [vec, sign_abs]
    · exact Or.inr (Or.inl (by norm_num [vec_sq, vec_dot, sign_sq, sign_mul]; exact h02))
  · refine ⟨vec 0 (sign (s 1)) (sign (s 2)), ?_, ?_⟩
    · intro i; fin_cases i <;> simp [vec, sign_abs]
    · exact Or.inr (Or.inl (by norm_num [vec_sq, vec_dot, sign_sq, sign_mul]; exact h12))
  · refine ⟨vec (sign (s 0)) (sign (s 1)) (sign (s 2)), ?_, ?_⟩
    · intro i; fin_cases i <;> simp [vec, sign_abs]
    · exact Or.inr (Or.inr (by norm_num [vec_sq, vec_dot, sign_sq, sign_mul]; exact h012))


private lemma bessel (a b k : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    ⟪a, k⟫ ^ 2 + ⟪b, k⟫ ^ 2 ≤ ‖k‖ ^ 2 := by
  have h := sq_nonneg ‖k - ⟪a, k⟫ • a - ⟪b, k⟫ • b‖
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, inner_sub_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hab, real_inner_comm a k,
    real_inner_comm b k, norm_smul, norm_smul, ha, hb, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs] at h
  linarith

private lemma margin {x y r : ℝ} (hs : Large r (x+y)) (hb : x^2 + y^2 ≤ r) :
    1/3 < x := by
  by_contra! h
  rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · linarith [sq_nonneg (x-1/3), sq_nonneg (y-(13/10-1/3))]
  · linarith [sq_nonneg (x-1/3), sq_nonneg (y-(43/25-1/3))]
  · linarith [sq_nonneg (x-1/3), sq_nonneg (y-(103/50-1/3))]

theorem wedge_direction (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    ∃ k : E, Direction k ∧ 1/3 < ⟪a, k⟫ ∧ 1/3 < ⟪b, k⟫ := by
  have hs : ‖a+b‖ ^ 2 = 2 := by rw [norm_add_sq_real, ha, hb, hab]; norm_num
  obtain ⟨k, hk, hl⟩ := chosen (a+b) hs
  rw [inner_add_left] at hl
  have h := bessel a b k ha hb hab
  refine ⟨k, hk, margin hl h, ?_⟩
  rw [add_comm] at h
  rw [add_comm] at hl
  exact margin hl h

/-- Euclidean error is enough, so integer height codes may use the larger
sum of the absolute values of the two residual coordinates. -/
def Forward (k v : E) : Prop := ∃ t : ℝ, 3 * ‖v - t • k‖ ≤ t

lemma forward_dot {k v a : E} (ha : ‖a‖ = 1) (hk : 1/3 < ⟪a, k⟫)
    (h : Forward k v) : 0 ≤ ⟪a, v⟫ := by
  obtain ⟨t,ht⟩ := h
  have ht' : 0 ≤ t := le_trans (by positivity) ht
  have h₁ := (abs_le.mp (abs_real_inner_le_norm a (v - t • k))).1
  rw [inner_sub_right, real_inner_smul_right, ha, one_mul] at h₁
  linarith [mul_le_mul_of_nonneg_left hk.le ht']

def Sees (B : Set E) (p : E) : Prop :=
  ∀ k, Direction k → ∃ q ∈ B, Forward k (q-p)

theorem preserve_clause {B : Set E} {p a b : E} {c d : ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (hp : Sees B p)
    (hB : ∀ q ∈ B, ⟪a, q⟫ ≤ c ∨ ⟪b, q⟫ ≤ d) :
    ⟪a, p⟫ ≤ c ∨ ⟪b, p⟫ ≤ d := by
  obtain ⟨k, hk, hka, hkb⟩ := wedge_direction a b ha hb hab
  obtain ⟨q,hq,hs⟩ := hp k hk
  have h1 := forward_dot ha hka hs
  have h2 := forward_dot hb hkb hs
  rw [inner_sub_right] at h1 h2
  rcases hB q hq with h | h
  · left; linarith
  · right; linarith

theorem preserve_halfspace {B : Set E} {p a b : E} {c : ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (hp : Sees B p)
    (hB : ∀ q ∈ B, ⟪a, q⟫ ≤ c) : ⟪a, p⟫ ≤ c := by
  obtain ⟨k, hk, hka, _⟩ := wedge_direction a b ha hb hab
  obtain ⟨q,hq,hs⟩ := hp k hk
  have h1 := forward_dot ha hka hs
  rw [inner_sub_right] at h1
  exact (sub_nonneg.mp h1).trans (hB q hq)

#print axioms wedge_direction
#print axioms preserve_clause
#print axioms preserve_halfspace

end
end OrourkeSofa.RemoteConeHull
