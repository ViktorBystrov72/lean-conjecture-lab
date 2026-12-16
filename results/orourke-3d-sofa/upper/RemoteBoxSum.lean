import RemoteModulus
import RemoteGrow

/-!
# Volume of a sum of two solid boxes

The cubed sum of the two cube roots is homogeneous of degree one.
The rectangular case follows by applying AM–GM to the six mixed
terms in two triples.
-/

namespace OrourkeSofa.Remote.BoxSum

open Set MeasureTheory Modulus
open scoped Pointwise
noncomputable section

variable {a b c t : ℝ} {l u p q : P} {A B : Set P}

def gain (a b : ℝ) := (root a + root b)^3

theorem nonneg (A : Set P) : 0 ≤ vol A := ENNReal.toReal_nonneg

theorem pos (h : 0 ≤ a) : 0 ≤ root a := Real.rpow_nonneg h _

theorem mono (ha : 0 ≤ a) (h : a ≤ b) : root a ≤ root b :=
  compare (pos ha) (by rw [cube ha,cube (ha.trans h)]; exact h)

theorem times (ha : 0 ≤ a) (hb : 0 ≤ b) : root (a*b) = root a * root b :=
  Real.mul_rpow ha hb

theorem homogeneous (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gain (t*a) (t*b) = t * gain a b := by
  rw [gain,gain,times ht ha,times ht hb,← mul_add,mul_pow,cube ht]

theorem symmetric (a b : ℝ) : gain a b = gain b a := by rw [gain,gain,add_comm]

theorem triple (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3*root (a*b*c) ≤ a+b+c := by
  let x := root a
  let y := root b
  let z := root c
  have t : 0 ≤ x+y+z := add_nonneg (add_nonneg (pos ha) (pos hb)) (pos hc)
  have h := mul_nonneg t (add_nonneg (add_nonneg (sq_nonneg (x-y)) (sq_nonneg (y-z)))
    (sq_nonneg (z-x)))
  rw [times (mul_nonneg ha hb) hc,times ha hb]
  unfold x y z at h
  linarith only [h,cube ha,cube hb,cube hc]

def times3 (x : P) := x 0*x 1*x 2

theorem mixed {x y : P} (a : 0 ≤ x) (b : 0 ≤ y) :
    3*root (times3 x)^2 * root (times3 y) ≤
    x 0*x 1*y 2 + x 1*x 2*y 0 + x 2*x 0*y 1 := by
  have n : 0 ≤ times3 x := mul_nonneg (mul_nonneg (a 0) (a 1)) (a 2)
  have m : 0 ≤ times3 y := mul_nonneg (mul_nonneg (b 0) (b 1)) (b 2)
  have t := triple (mul_nonneg (mul_nonneg (a 0) (a 1)) (b 2))
    (mul_nonneg (mul_nonneg (a 1) (a 2)) (b 0))
    (mul_nonneg (mul_nonneg (a 2) (a 0)) (b 1))
  rw [show x 0*x 1*y 2*(x 1*x 2*y 0)*(x 2*x 0*y 1) =
    times3 x * times3 x * times3 y by unfold times3; ring,
    times (mul_nonneg n n) m,times n n] at t
  linarith

theorem product {x y : P} (a : 0 ≤ x) (b : 0 ≤ y) :
    gain (times3 x) (times3 y) ≤ times3 (x+y) := by
  have n : 0 ≤ times3 x := mul_nonneg (mul_nonneg (a 0) (a 1)) (a 2)
  have m : 0 ≤ times3 y := mul_nonneg (mul_nonneg (b 0) (b 1)) (b 2)
  have t := mixed a b
  have s := mixed b a
  have i := cube n
  have j := cube m
  simp only [gain,times3,Pi.add_apply] at *
  linarith only [i,j,t,s]

theorem image_sum (A B : Set P) :
    A+B = (fun x : P × P => x.1+x.2) '' (A ×ˢ B) := by
  ext r
  rw [Set.mem_add]
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    exact ⟨(x,y),⟨hx,hy⟩,e⟩
  rintro ⟨⟨x,y⟩,⟨hx,hy⟩,e⟩
  exact ⟨x,hx,y,hy,e⟩

theorem sum_compact (a : IsCompact A) (b : IsCompact B) : IsCompact (A+B) := by
  rw [image_sum]
  have f : Continuous (fun x : P × P => x.1+x.2) := continuous_fst.add continuous_snd
  exact (a.prod b).image f

theorem split (a : l ≤ u) (b : p ≤ q) : Icc (l+p) (u+q) ⊆ Icc l u + Icc p q := by
  intro x h
  let y : P := fun i => max (l i) (x i-q i)
  have h1 (i) : l i + p i ≤ x i := h.1 i
  have h2 (i) : x i ≤ u i + q i := h.2 i
  apply Set.mem_add.mpr
  refine ⟨y,⟨fun i => le_max_left _ _,fun i => max_le (a i) (by linarith [h2 i])⟩,x-y,⟨?_,?_⟩,
    by abel⟩
  · intro i
    change p i ≤ x i - y i
    rw [le_sub_comm]
    exact max_le (by linarith [h1 i]) (by linarith [b i])
  · intro i
    change x i - y i ≤ q i
    exact sub_le_comm.mp (le_max_right _ _)

theorem volume_box (h : l ≤ u) : vol (Icc l u) = times3 (u-l) := by
  simp [vol,Real.volume_Icc_pi_toReal h,Fin.prod_univ_three,times3]

theorem boxes (a : l ≤ u) (b : p ≤ q) :
    gain (vol (Icc l u)) (vol (Icc p q)) ≤ vol (Icc l u + Icc p q) := by
  apply le_trans _ (Grow.mono (split a b) (sum_compact isCompact_Icc isCompact_Icc))
  rw [volume_box a,volume_box b,volume_box (add_le_add a b),
    show u+q-(l+p) = (u-l)+(q-p) by abel]
  exact product (sub_nonneg.mpr a) (sub_nonneg.mpr b)

#print axioms nonneg
#print axioms pos
#print axioms mono
#print axioms times
#print axioms homogeneous
#print axioms symmetric
#print axioms triple
#print axioms mixed
#print axioms product
#print axioms image_sum
#print axioms sum_compact
#print axioms split
#print axioms volume_box
#print axioms boxes

end
end OrourkeSofa.Remote.BoxSum
