import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OrourkeSofa.Motion

/-- Interior Bernstein controls are stored multiplied by three. -/
def cubic (u v a b c d : ℝ) : ℝ := u^3*a + u^2*v*b + u*v^2*c + v^3*d

/-- The homogeneous rotation numerator, elevated to degree three, plus the
product of the squared quaternion norm with the linear translation. -/
theorem wall_coefficients (u v l m r a b c p q : ℝ) (h : u+v=1) :
    (u^2*l + u*v*m + v^2*r) + (u^2*a + 2*u*v*b + v^2*c)*(u*p+v*q)
    = cubic u v (l+a*p) (l+m+a*q+2*b*p)
                (m+r+2*b*q+c*p) (r+c*q) := by
  unfold cubic
  have hv : v = 1-u := by linarith
  subst v
  ring

theorem cubic_nonneg (u v a b c d : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : 0 ≤ cubic u v a b c d := by
  unfold cubic
  positivity

theorem norm_polynomial_pos (u v a b c : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u+v=1) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < u^2*a + 2*u*v*b + v^2*c := by
  by_cases h : u = 0
  · subst u
    have : v = 1 := by linarith
    simpa [this] using hc
  · have : 0 < u := lt_of_le_of_ne hu (Ne.symm h)
    positivity

/-- Normalizing a Bernstein control of a positive denominator times a
linear translation gives a weighted mean of the endpoint shifts. -/
theorem shift_control_bound (a b x y margin : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hden : 0 < a+b) (hx : x ≤ margin) (hy : y ≤ margin) :
    (a*x+b*y)/(a+b) ≤ margin := by
  apply (div_le_iff₀ hden).mpr
  linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- Rounding the affine coefficients down by at most one unit each
costs at most seven units over the four-by-one-by-one material block. -/
theorem material_rounding_loss (u v w e a b c d A B C D : ℝ)
    (hu : 0 ≤ u ∧ u ≤ 4) (hv : 0 ≤ v ∧ v ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1)
    (he : 0 ≤ e) (ha : a-e ≤ A) (hb : b-e ≤ B) (hc : c-e ≤ C) (hd : d-e ≤ D) :
    a*u+b*v+c*w+d-7*e ≤ A*u+B*v+C*w+D := by
  have total : u+v+w+1 ≤ 7 := by linarith [hu.2, hv.2, hw.2]
  have loss := mul_le_mul_of_nonneg_right total he
  linarith only [mul_le_mul_of_nonneg_right ha hu.1, mul_le_mul_of_nonneg_right hb hv.1,
    mul_le_mul_of_nonneg_right hc hw.1, hd, loss]

/-- Scaled quadratic Bernstein controls for a rational half-angle rotation. -/
theorem half_angle_controls (u v a b d : ℝ) (h : u+v=1) :
    d^2+(u*a+v*b)^2 = u^2*(d^2+a^2)+2*u*v*(d^2+a*b)+v^2*(d^2+b^2) ∧
    d^2-(u*a+v*b)^2 = u^2*(d^2-a^2)+2*u*v*(d^2-a*b)+v^2*(d^2-b^2) ∧
    2*d*(u*a+v*b) = u^2*(2*d*a)+u*v*(2*d*(a+b))+v^2*(2*d*b) := by
  have hv : v = 1-u := by linarith
  subst v
  refine ⟨?_,?_,?_⟩ <;> ring

/-- The lower and upper elbow regions used for the length-four corridor. -/
def Lower (x y z : ℝ) : Prop :=
  x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 5 ∧ 0 ≤ z ∧ z ≤ 1 ∧ (0 ≤ x ∨ y ≤ 1)

def Upper (x y z : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ 1 ≤ y ∧ y ≤ 6 ∧ 0 ≤ z ∧ (5 ≤ y ∨ z ≤ 1)

def Corridor (M x y z : ℝ) : Prop :=
  (x ≤ 0 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1) ∨
  (0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ M+1 ∧ 0 ≤ z ∧ z ≤ 1) ∨
  (0 ≤ x ∧ x ≤ 1 ∧ M+1 ≤ y ∧ y ≤ M+2 ∧ 0 ≤ z)

private theorem straight (M x y z : ℝ) (h : 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧
    y ≤ M+2 ∧ 0 ≤ z ∧ z ≤ 1) : Corridor M x y z := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  rcases le_total y (M+1) with h | h
  · exact Or.inr (Or.inl ⟨h1,h2,h3,h,h5,h6⟩)
  · exact Or.inr (Or.inr ⟨h1,h2,h,h4,h5⟩)

theorem first_elbow (M x y z : ℝ) (hm : 3 ≤ M) (h : Lower x y z) :
    Corridor M x y z := by
  rcases h with ⟨hx,hy,hy',hz,hz',h⟩
  rcases le_total 0 x with hpos | hneg
  · exact straight M x y z ⟨hpos,hx,hy,by linarith,hz,hz'⟩
  · rcases h with he | he
    · exact straight M x y z ⟨he,hx,hy,by linarith,hz,hz'⟩
    · exact Or.inl ⟨hneg,hy,he,hz,hz'⟩

theorem second_elbow (M x y z : ℝ) (hm : 3 ≤ M) (h : Upper x y z) :
    Corridor M x (y+(M-4)) z := by
  rcases h with ⟨hx,hx',hy,hy',hz,he | he⟩
  · exact Or.inr (Or.inr ⟨hx,hx',by linarith,by linarith,hz⟩)
  · exact straight M x _ z ⟨hx,hx',by linarith,by linarith,hz,he⟩

theorem transfer (M x y z t : ℝ) (hm : 3 ≤ M) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hl : Lower x y z) (hu : Upper x y z) : Corridor M x (y+t*(M-4)) z := by
  rcases hl with ⟨_,_,hy',hz,hz',_⟩
  rcases hu with ⟨hx,hx',hy,_,_,_⟩
  apply straight
  refine ⟨hx,hx',?_,?_,hz,hz'⟩
  · nlinarith [mul_nonneg ht (by linarith : 0 ≤ M-3)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1-t) (by linarith : 0 ≤ M-3)]

/-- A full lower slab through K4 also fits the longer corridor. -/
theorem lower_slab_lengthening {M x y z : ℝ} (hM : 4 ≤ M) (hz : z ≤ 1)
    (h : Corridor 4 x y z) : Corridor M x y z := by
  rcases h with h | h | h
  · exact Or.inl h
  · rcases h with ⟨hx,hx',hy,hy',hz₀,hz₁⟩
    exact Or.inr (Or.inl ⟨hx,hx',hy,by linarith,hz₀,hz₁⟩)
  · rcases h with ⟨hx,hx',hy,hy',hz₀⟩
    exact straight M x y z ⟨hx,hx',by linarith,by linarith,hz₀,hz⟩

/-- The upper slab motion transfers by translating its height by the
increase in clear length. -/
theorem upper_slab_lengthening {M x y z : ℝ} (hM : 4 ≤ M) (hx : 0 ≤ x)
    (h : Corridor 4 x y z) : Corridor M x (y+M-4) z := by
  rcases h with h | h | h
  · rcases h with ⟨hx',hy,hy',hz,hz'⟩
    exact straight M x _ z ⟨hx,by linarith,by linarith,by linarith,hz,hz'⟩
  · rcases h with ⟨hx,hx',hy,hy',hz,hz'⟩
    exact straight M x _ z ⟨hx,hx',by linarith,by linarith,hz,hz'⟩
  · rcases h with ⟨hx,hx',hy,hy',hz⟩
    exact Or.inr (Or.inr ⟨hx,hx',by linarith,by linarith,hz⟩)

theorem slide_between_full_slabs {M x y z t : ℝ} (hM : 4 ≤ M) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : 0 ≤ x) (hz : z ≤ 1) (h : Corridor 4 x y z) :
    Corridor M x (y+t*(M-4)) z := by
  have hlo := mul_nonneg ht (sub_nonneg.mpr hM)
  have hhi := mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hM)
  apply straight
  rcases h with ⟨hx',hy,hy',hz₀,_⟩ | ⟨_,hx',hy,hy',hz₀,_⟩ | ⟨_,hx',hy,hy',hz₀⟩ <;>
    exact ⟨hx,by linarith,by linarith,by linarith,hz₀,hz⟩

theorem double_screw_count_arithmetic :
    (5766 : ℕ)*8^7 + 8249*8^6 + 34815*8^5 + 144501*8^4 + 570980*8^3
      + 2284897*8^2 + 9125100*8 + 36722851 = 16535597123 ∧
    (16535597123 : ℕ) = 8*2060414523+52280939 ∧
    (1923975/1000000 : ℝ) < 16535597123/8589934592 := by
  norm_num

theorem double_screw_diagonal_fill_arithmetic :
    (2 : ℕ)*16535597123 + 3649777 = 33074844023 ∧
    (1925/1000 : ℝ) < 33074844023/17179869184 := by
  norm_num

theorem double_screw_cross_fill_arithmetic :
    (66149688046:ℕ)+5242594=66154930640 ∧
    (66154930640:ℝ)/34359738368=4134683165/2147483648 ∧
    (192536/100000:ℝ)<66154930640/34359738368 ∧
    66154930640/34359738368-33074844023/17179869184=
      2621297/17179869184 := by
  norm_num

theorem double_screw_variable_cross_fill_arithmetic :
    (198464791920:ℕ)+6792283=198471584203 ∧
    (198471584203:ℝ)/103079215104=198471584203/103079215104 ∧
    (192542/100000:ℝ)<198471584203/103079215104 ∧
    198471584203/103079215104-4134683165/2147483648=
      6792283/103079215104 := by
  norm_num

theorem double_screw_slope_grid_fill_arithmetic :
    (4134683165:ℝ)/2147483648+
        53498488418719/688225903108423680=
          1325137420756925119/688225903108423680 ∧
    1325137420756925119/688225903108423680-
        198471584203/103079215104=
          8148656281109/688225903108423680 ∧
    (1925439/1000000:ℝ)<1325137420756925119/688225903108423680 := by
  norm_num

theorem double_screw_slope_union_fill_arithmetic :
    (33074844023:ℝ)/17179869184+
        9859260333443/42717469848109056=
          82249929726018575/42717469848109056 ∧
    82249929726018575/42717469848109056-
        1325137420756925119/688225903108423680=
          29071734301/59558010845921280 ∧
    (1925440/1000000:ℝ)<82249929726018575/42717469848109056 := by
  norm_num

theorem variable_cross_triangle_area_coefficients :
    (1/3:ℝ)/2=1/6 ∧ (1/2:ℝ)/2=1/4 ∧ (2/3:ℝ)/2=1/3 ∧
      1/(2*(3/2:ℝ))=1/3 := by
  norm_num

noncomputable def crossTriangleAreaRatio (k : ℝ) : ℝ :=
  if k≤1 then k/2 else 1/(2*k)

theorem slope_grid_triangle_area_ratios :
    crossTriangleAreaRatio (21/20)=10/21 ∧
    crossTriangleAreaRatio (11/10)=5/11 ∧
    crossTriangleAreaRatio (23/20)=10/23 ∧
    crossTriangleAreaRatio (6/5)=5/12 ∧
    crossTriangleAreaRatio (5/4)=2/5 ∧
    crossTriangleAreaRatio (13/10)=5/13 ∧
    crossTriangleAreaRatio (27/20)=10/27 ∧
    crossTriangleAreaRatio (7/5)=5/14 ∧
    crossTriangleAreaRatio (29/20)=10/29 ∧
    crossTriangleAreaRatio (3/2)=1/3 ∧
    crossTriangleAreaRatio (2/5)=1/5 ∧
    crossTriangleAreaRatio (9/20)=9/40 ∧
    crossTriangleAreaRatio (1/2)=1/4 ∧
    crossTriangleAreaRatio (11/20)=11/40 ∧
    crossTriangleAreaRatio (3/5)=3/10 ∧
    crossTriangleAreaRatio (13/20)=13/40 ∧
    crossTriangleAreaRatio (7/10)=7/20 ∧
    crossTriangleAreaRatio (3/4)=3/8 ∧
    crossTriangleAreaRatio (4/5)=2/5 ∧
    crossTriangleAreaRatio (17/20)=17/40 ∧
    crossTriangleAreaRatio (9/10)=9/20 ∧
    crossTriangleAreaRatio (19/20)=19/40 := by
  norm_num [crossTriangleAreaRatio]

noncomputable def crossSlopeUnionArea (shallow steep : ℝ) : ℝ :=
  if shallow=1 ∨ steep=1 then 1/2 else
  if shallow=0 ∧ steep=0 then 0 else
  if shallow=0 then 1/(2*steep) else
  if steep=0 then shallow/2 else
  let crossing := (1-shallow)/(steep-shallow)
  crossing-steep*crossing^2/2+shallow*(1-crossing)^2/2

theorem slope_union_area_ratios :
    crossSlopeUnionArea 1 0=1/2 ∧
    crossSlopeUnionArea 0 (21/20)=10/21 ∧
    crossSlopeUnionArea 0 (11/10)=5/11 ∧
    crossSlopeUnionArea 0 (23/20)=10/23 ∧
    crossSlopeUnionArea 0 (6/5)=5/12 ∧
    crossSlopeUnionArea 0 (5/4)=2/5 ∧
    crossSlopeUnionArea 0 (13/10)=5/13 ∧
    crossSlopeUnionArea 0 (27/20)=10/27 ∧
    crossSlopeUnionArea (3/10) (27/20)=23/60 ∧
    crossSlopeUnionArea (3/10) (7/5)=41/110 ∧
    crossSlopeUnionArea (3/10) (29/20)=167/460 ∧
    crossSlopeUnionArea (7/20) (29/20)=323/880 ∧
    crossSlopeUnionArea (7/20) (3/2)=33/92 ∧
    crossSlopeUnionArea (2/5) (3/2)=4/11 ∧
    crossSlopeUnionArea (2/5) 0=1/5 ∧
    crossSlopeUnionArea (9/20) 0=9/40 ∧
    crossSlopeUnionArea (1/2) 0=1/4 ∧
    crossSlopeUnionArea (11/20) 0=11/40 ∧
    crossSlopeUnionArea (3/5) 0=3/10 ∧
    crossSlopeUnionArea (13/20) 0=13/40 ∧
    crossSlopeUnionArea (7/10) 0=7/20 ∧
    crossSlopeUnionArea (3/4) 0=3/8 ∧
    crossSlopeUnionArea (4/5) 0=2/5 ∧
    crossSlopeUnionArea (17/20) 0=17/40 ∧
    crossSlopeUnionArea (9/10) 0=9/20 ∧
    crossSlopeUnionArea (19/20) 0=19/40 ∧
    crossSlopeUnionArea 1 0=1/2 ∧
    crossSlopeUnionArea 1 0=1/2 := by
  norm_num [crossSlopeUnionArea]

/-- Every point in a lower half-square lies on a segment joining its two
opposite full edges. -/
theorem lower_diagonal_triangle_segments {h y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hys : y+z ≤ h) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, y=t*(y+z) ∧ z=(1-t)*(y+z) := by
  have hs : 0 ≤ y+z := by linarith
  by_cases hzero : y+z=0
  · have hyzero : y=0 := by nlinarith only [hy,hz,hzero]
    have hzzero : z=0 := by nlinarith only [hy,hz,hzero]
    subst y
    subst z
    exact ⟨0,⟨by norm_num,⟨by norm_num,by norm_num⟩⟩⟩
  · have hspos : 0 < y+z := lt_of_le_of_ne hs (Ne.symm hzero)
    refine ⟨y/(y+z),?_,?_,?_⟩
    · constructor
      · positivity
      · apply (div_le_iff₀ hspos).2
        nlinarith only [hz]
    · field_simp
    · have hfirst : y/(y+z)*(y+z)=y := by field_simp
      nlinarith only [hfirst]

/-- The opposite half-square is filled by segments joining its other pair
of complete faces. -/
theorem upper_diagonal_triangle_segments {h y z : ℝ} (_hh : 0 ≤ h)
    (_hy : 0 ≤ y) (hy' : y ≤ h) (_hz : 0 ≤ z) (hz' : z ≤ h) (hs : h ≤ y+z) :
    ∃ t ∈ Set.Icc (0:ℝ) 1,
      y=h-t*(2*h-y-z) ∧ z=h-(1-t)*(2*h-y-z) := by
  have hleft : 0 ≤ h-y := by linarith
  have hright : 0 ≤ h-z := by linarith
  have hsum : (h-y)+(h-z) ≤ h := by linarith
  obtain ⟨t,ht,hfirst,hsecond⟩ := lower_diagonal_triangle_segments hleft hright hsum
  refine ⟨t,ht,?_,?_⟩ <;> nlinarith only [hfirst,hsecond]

/-- Two complementary diagonal half-prisms fill the open cube up to their
shared diagonal plane. -/
theorem complementary_diagonal_prism_volume (h : ℝ) : h^3/2+h^3/2=h^3 := by
  ring

/-- Binary clauses between all pairs of controls certify one complete wall. -/
theorem uniform_control_choice {ι κ : Type*} (p : ι → Prop) (q : κ → Prop)
    (h : ∀ i j, p i ∨ q j) : (∀ i, p i) ∨ (∀ j, q j) := by
  classical
  by_cases hp : ∀ i, p i
  · exact Or.inl hp
  · obtain ⟨i, hi⟩ := not_forall.mp hp
    exact Or.inr (fun j => (h i j).resolve_left hi)

/-- A nonnegative linear combination certifies a binary wall clause
when its weights are nonnegative and their sum is positive. -/
theorem wall_choice_of_combination (a b x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (positive : 0 < a+b) (h : 0 ≤ a*x+b*y) :
    0 ≤ x ∨ 0 ≤ y := by
  by_contra! hbad
  have hx := mul_nonpos_of_nonneg_of_nonpos ha hbad.1.le
  have hy := mul_nonpos_of_nonneg_of_nonpos hb hbad.2.le
  rcases lt_or_eq_of_le ha with hapos | hzero
  · have hstrict := mul_neg_of_pos_of_neg hapos hbad.1
    linarith only [hstrict, hy, h]
  · have hbpos : 0 < b := by linarith
    have hstrict := mul_neg_of_pos_of_neg hbpos hbad.2
    linarith only [hx, hstrict, h]

/-- If the two endpoints of a line segment satisfy opposite branches,
their determinant gives a certificate for the entire segment. -/
theorem two_wall_segment (x₀ y₀ x₁ y₁ t : ℝ) (hx₀ : 0 ≤ x₀) (hy₀ : y₀ < 0)
    (hdet : y₀*x₁ ≤ x₀*y₁) (ht : 0 ≤ t) :
    0 ≤ (1-t)*x₀+t*x₁ ∨ 0 ≤ (1-t)*y₀+t*y₁ := by
  apply wall_choice_of_combination (-y₀) x₀ _ _ (by linarith) hx₀ (by linarith)
  have positive := mul_nonneg (sub_nonneg.mpr hdet) ht
  nlinarith only [positive]

/-- At a fixed material section in a positive planar-axis yaw, both
reentrant alternatives bound the same scalar coordinate from above. -/
theorem ordered_walls_on_segment (A B u v t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : u ≤ A ∨ u ≤ B) (hv : v ≤ A ∨ v ≤ B) :
    (1-t)*u+t*v ≤ A ∨ (1-t)*u+t*v ≤ B := by
  have band (C : ℝ) (hu' : u ≤ C) (hv' : v ≤ C) : (1-t)*u+t*v ≤ C := by
    have h₁ := mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr ht')
    have h₂ := mul_le_mul_of_nonneg_left hv' ht
    linarith [h₁, h₂]
  rcases le_total A B with h | h
  · exact Or.inr (band B (hu.elim (fun hs => hs.trans h) id) (hv.elim (fun hs => hs.trans h) id))
  · exact Or.inl (band A (hu.elim id (fun hs => hs.trans h)) (hv.elim id (fun hs => hs.trans h)))

/-- A wall row on a prism extended along a fixed transverse tangent is
controlled by the two ends of the displacement interval. -/
theorem wall_along_tangent (base drift t lo hi : ℝ)
    (htlo : lo ≤ t) (hthi : t ≤ hi)
    (hlo : 0 ≤ base+lo*drift) (hhi : 0 ≤ base+hi*drift) :
    0 ≤ base+t*drift := by
  by_cases hd : 0 ≤ drift
  · exact hlo.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right htlo hd))
  · exact hhi.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hthi (le_of_not_ge hd)))

/-- Two signed wall rows having the same weak slope sign give a convex
accepted set on the line. -/
theorem parallel_wall_clauses (a b c d lo hi t : ℝ)
    (htlo : lo ≤ t) (hthi : t ≤ hi)
    (hslopes : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0))
    (hlo : 0 ≤ a*lo+c ∨ 0 ≤ b*lo+d)
    (hhi : 0 ≤ a*hi+c ∨ 0 ≤ b*hi+d) :
    0 ≤ a*t+c ∨ 0 ≤ b*t+d := by
  rcases hslopes with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact hlo.imp (fun h => h.trans (add_le_add (mul_le_mul_of_nonneg_left htlo ha) le_rfl))
      (fun h => h.trans (add_le_add (mul_le_mul_of_nonneg_left htlo hb) le_rfl))
  · exact hhi.imp (fun h => h.trans (add_le_add (mul_le_mul_of_nonpos_left hthi ha) le_rfl))
      (fun h => h.trans (add_le_add (mul_le_mul_of_nonpos_left hthi hb) le_rfl))

/-- A binary wall clause remains valid along an interval when one branch has
constant sign: it is either always accepted, or always rejected and the other
branch is accepted at both endpoints. -/
theorem fixed_wall_sign_clause_segment (f₀ f₁ g₀ g₁ t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hfixed : (0 ≤ f₀ ∧ 0 ≤ f₁) ∨ (f₀ < 0 ∧ f₁ < 0))
    (hlo : 0 ≤ f₀ ∨ 0 ≤ g₀) (hhi : 0 ≤ f₁ ∨ 0 ≤ g₁) :
    0 ≤ (1-t)*f₀+t*f₁ ∨ 0 ≤ (1-t)*g₀+t*g₁ := by
  rcases hfixed with ⟨hf₀,hf₁⟩ | ⟨hf₀,hf₁⟩
  · left
    have hleft := mul_nonneg (sub_nonneg.mpr ht') hf₀
    have hright := mul_nonneg ht hf₁
    exact add_nonneg hleft hright
  · have hg₀ : 0 ≤ g₀ := hlo.resolve_left (not_le_of_gt hf₀)
    have hg₁ : 0 ≤ g₁ := hhi.resolve_left (not_le_of_gt hf₁)
    right
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr ht') hg₀)
      (mul_nonneg ht hg₁)

/-- Every point of a square section lies on a segment joining its two z-faces,
so a certified z-line fill covers the whole cell. -/
theorem square_section_z_segment {h y z : ℝ} (hh : 0 < h)
    (_hy : 0 ≤ y) (_hy' : y ≤ h) (hz : 0 ≤ z) (hz' : z ≤ h) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, y=(1-t)*y+t*y ∧ z=(1-t)*0+t*h := by
  refine ⟨z/h, ?_, ?_⟩
  · constructor
    · exact div_nonneg hz hh.le
    · apply (div_le_one hh).2
      exact hz'
  · constructor
    · ring
    · field_simp [ne_of_gt hh]
      ring

/-- The triangle y<=z is swept by lines from the negative-y face to the
positive-z face. -/
theorem cross_lower_triangle_segments {h y z : ℝ}
    (_h0 : 0 ≤ h) (hy0 : 0 ≤ y) (hyh : y ≤ h)
    (hz0 : 0 ≤ z) (hzh : z ≤ h) (hyz : y ≤ z) :
    ∃ t ∈ Set.Icc (0:ℝ) 1,
      y=(1-t)*0+t*(h-z+y) ∧ z=(1-t)*(z-y)+t*h := by
  let L : ℝ := h-z+y
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hyL : y ≤ L := by dsimp [L]; linarith
  by_cases hzero : L=0
  · have hyzero : y=0 := by dsimp [L] at hzero; nlinarith
    have hzeq : z=h := by dsimp [L] at hzero; nlinarith
    subst y
    subst z
    refine ⟨0, ⟨by norm_num, by norm_num⟩, ⟨?_,?_⟩⟩
    · ring
    · ring
  · have hLpos : 0<L := by
      by_contra hnot
      have hle : L≤0 := le_of_not_gt hnot
      exact hzero (le_antisymm hle hL)
    let t : ℝ := y/L
    have ht0 : 0≤t := by dsimp [t]; exact div_nonneg hy0 hL
    have ht1 : t≤1 := by
      dsimp [t]
      exact (div_le_one hLpos).2 hyL
    have htL : t*L=y := by
      dsimp [t]
      field_simp [ne_of_gt hLpos]
    refine ⟨t, ⟨ht0,ht1⟩, ⟨?_,?_⟩⟩
    · change y=(1-t)*0+t*L
      calc
        y=t*L := htL.symm
        _=(1-t)*0+t*L := by ring
    · calc
        z=(z-y)+y := by ring
        _=(z-y)+t*L := by rw [htL]
        _=(1-t)*(z-y)+t*h := by dsimp [L]; ring

/-- The triangle y>=z is swept by lines from the negative-z face to the
positive-y face. -/
theorem cross_upper_triangle_segments {h y z : ℝ}
    (_h0 : 0 ≤ h) (hy0 : 0 ≤ y) (hyh : y ≤ h)
    (hz0 : 0 ≤ z) (hzh : z ≤ h) (hzy : z ≤ y) :
    ∃ t ∈ Set.Icc (0:ℝ) 1,
      y=(1-t)*(y-z)+t*h ∧ z=(1-t)*0+t*(h-y+z) := by
  let L : ℝ := h-y+z
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hzL : z ≤ L := by dsimp [L]; linarith
  by_cases hzero : L=0
  · have hzeq : z=0 := by dsimp [L] at hzero; nlinarith
    have hyeq : y=h := by dsimp [L] at hzero; nlinarith
    subst y
    subst z
    refine ⟨0, ⟨by norm_num, by norm_num⟩, ⟨?_,?_⟩⟩
    · ring
    · ring
  · have hLpos : 0<L := by
      by_contra hnot
      have hle : L≤0 := le_of_not_gt hnot
      exact hzero (le_antisymm hle hL)
    let t : ℝ := z/L
    have ht0 : 0≤t := by dsimp [t]; exact div_nonneg hz0 hL
    have ht1 : t≤1 := by
      dsimp [t]
      exact (div_le_one hLpos).2 hzL
    have htL : t*L=z := by
      dsimp [t]
      field_simp [ne_of_gt hLpos]
    refine ⟨t, ⟨ht0,ht1⟩, ⟨?_,?_⟩⟩
    · calc
        y=(y-z)+z := by ring
        _=(y-z)+t*L := by rw [htL]
        _=(1-t)*(y-z)+t*h := by dsimp [L]; ring
    · change z=(1-t)*0+t*L
      calc
        z=t*L := htL.symm
        _=(1-t)*0+t*L := by ring

/-- A cross triangle of rational slope k>0 is swept from the negative-y face
to the positive-z face. The two returned intervals locate both endpoints on
those faces. -/
theorem cross_lower_slope_segments {h k y z : ℝ}
    (hk : 0<k) (hy0 : 0≤y) (_hz0 : 0≤z) (hzh : z≤h)
    (hstart : 0≤z-k*y) (hend : h-z+k*y≤k*h)
    (hinterior : 0<h-z+k*y) :
    ∃ t ∈ Set.Icc (0:ℝ) 1,
      y=(1-t)*0+t*((h-z+k*y)/k) ∧ z=(1-t)*(z-k*y)+t*h ∧
        z-k*y∈Set.Icc (0:ℝ) h ∧ ((h-z+k*y)/k)∈Set.Icc (0:ℝ) h := by
  let N : ℝ := h-z+k*y
  have hky : 0≤k*y := mul_nonneg hk.le hy0
  have hnumLow : 0≤N := by dsimp [N]; linarith [hzh,hky]
  have hnumHigh : k*y≤N := by dsimp [N]; linarith [hzh]
  have hL : N/k≤h := by
    apply (div_le_iff₀ hk).2
    dsimp [N]
    nlinarith [hend]
  have hstartHi : z-k*y≤h := by nlinarith [hky,hzh]
  let t : ℝ := k*y/N
  have ht0 : 0≤t := by dsimp [t]; exact div_nonneg hky hinterior.le
  have ht1 : t≤1 := by dsimp [t]; exact (div_le_one hinterior).2 hnumHigh
  have htN : t*N=k*y := by dsimp [t]; exact div_mul_cancel₀ _ (ne_of_gt hinterior)
  have htL : t*(N/k)=y := by
    calc
      t*(N/k)=(t*N)/k := by ring
      _=(k*y)/k := by rw [htN]
      _=y := by field_simp [ne_of_gt hk]
  have hyEq : y=(1-t)*0+t*(N/k) := by
    calc
      y=t*(N/k) := htL.symm
      _=(1-t)*0+t*(N/k) := by ring
  have hzEq : z=(1-t)*(z-k*y)+t*h := by
    calc
      z=(z-k*y)+k*y := by ring
      _=(z-k*y)+t*N := by rw [htN]
      _=(1-t)*(z-k*y)+t*h := by dsimp [N]; ring
  have hstartMem : z-k*y∈Set.Icc (0:ℝ) h := ⟨hstart,hstartHi⟩
  have hLlo : 0≤N/k := div_nonneg hnumLow hk.le
  have hLmem : N/k∈Set.Icc (0:ℝ) h := ⟨hLlo,hL⟩
  exact ⟨t,⟨ht0,ht1⟩,hyEq,hzEq,hstartMem,hLmem⟩

/-- The opposite rational-slope cross triangle is swept from the negative-z
face to the positive-y face. -/
theorem cross_upper_slope_segments {h k y z : ℝ}
    (hk : 0<k) (hyh : y≤h) (hz0 : 0≤z)
    (hstart : 0≤k*y-z) (hend : z+k*(h-y)≤h)
    (hinterior : 0<z+k*(h-y)) :
    ∃ t ∈ Set.Icc (0:ℝ) 1,
      y=(1-t)*(y-z/k)+t*h ∧ z=(1-t)*0+t*(z+k*(h-y)) ∧
        (y-z/k)∈Set.Icc (0:ℝ) h ∧ (z+k*(h-y))∈Set.Icc (0:ℝ) h := by
  let N : ℝ := z+k*(h-y)
  have hhy : 0≤h-y := sub_nonneg.mpr hyh
  have hkhy : 0≤k*(h-y) := mul_nonneg hk.le hhy
  have hnumLow : 0≤N := by dsimp [N]; linarith [hz0,hkhy]
  have hnumHigh : z≤N := by dsimp [N]; linarith [hkhy]
  have hstart' : z/k≤y := by
    apply (div_le_iff₀ hk).2
    nlinarith [hstart]
  have hlen : h-(y-z/k)=N/k := by dsimp [N]; field_simp [ne_of_gt hk]; ring
  let t : ℝ := z/N
  have ht0 : 0≤t := by dsimp [t]; exact div_nonneg hz0 hnumLow
  have ht1 : t≤1 := by dsimp [t]; exact (div_le_one hinterior).2 hnumHigh
  have htN : t*N=z := by dsimp [t]; exact div_mul_cancel₀ _ (ne_of_gt hinterior)
  have htL : t*(N/k)=z/k := by
    calc
      t*(N/k)=(t*N)/k := by ring
      _=z/k := by rw [htN]
  have hyEq : y=(1-t)*(y-z/k)+t*h := by
    calc
      y=(y-z/k)+z/k := by ring
      _=(y-z/k)+t*(N/k) := by rw [htL]
      _=(1-t)*(y-z/k)+t*h := by rw [← hlen]; ring
  have hzEq : z=(1-t)*0+t*N := by
    calc
      z=t*N := htN.symm
      _=(1-t)*0+t*N := by ring
  have hyStart : 0≤y-z/k := sub_nonneg.mpr hstart'
  have hyEnd : y-z/k≤h := by
    have hzdiv : 0≤z/k := div_nonneg hz0 hk.le
    linarith
  have hNmem : N∈Set.Icc (0:ℝ) h := ⟨hnumLow, hend⟩
  have hyMem : y-z/k∈Set.Icc (0:ℝ) h := ⟨hyStart,hyEnd⟩
  have hzEq' : z=(1-t)*0+t*(z+k*(h-y)) := by simpa [N] using hzEq
  exact ⟨t,⟨ht0,ht1⟩,hyEq,hzEq',hyMem,hNmem⟩

/-- For a shallow positive slope, the cross triangle bounded by z=h and the
line from (0,(1-k)h) to (h,h) satisfies the lower-slope segment hypotheses. -/
theorem cross_lower_shallow_constraints {h k y z : ℝ}
    (h0 : 0≤h) (_hk0 : 0<k) (hk1 : k≤1)
    (_hy0 : 0≤y) (_hyh : y≤h) (_hz0 : 0≤z) (_hzh : z≤h)
    (htri : (1-k)*h+k*y≤z) :
    0≤z-k*y ∧ h-z+k*y≤k*h := by
  have hbase : 0≤(1-k)*h := mul_nonneg (by linarith) h0
  constructor <;> nlinarith [htri,hbase]

/-- For a steep positive slope, the cross triangle bounded by z=h and the
diagonal line from (0,0) to (h/k,h) satisfies the lower-slope hypotheses. -/
theorem cross_lower_steep_constraints {h k y z : ℝ}
    (h0 : 0≤h) (hk : 1≤k)
    (_hy0 : 0≤y) (_hyh : y≤h) (_hz0 : 0≤z) (_hzh : z≤h)
    (htri : k*y≤z) :
    0≤z-k*y ∧ h-z+k*y≤k*h := by
  constructor
  · linarith
  · have hkh : h≤k*h := by nlinarith [h0,hk]
    nlinarith [htri,hkh]

/-- For a shallow positive slope, the cross triangle between z=0 and y=h
satisfies the upper-slope segment hypotheses. -/
theorem cross_upper_shallow_constraints {h k y z : ℝ}
    (h0 : 0≤h) (_hk0 : 0<k) (hk1 : k≤1)
    (_hy0 : 0≤y) (_hyh : y≤h) (_hz0 : 0≤z) (_hzh : z≤h)
    (htri : z≤k*y) :
    0≤k*y-z ∧ z+k*(h-y)≤h := by
  have hkh : k*h≤h := by nlinarith [h0,hk1]
  constructor
  · linarith
  · nlinarith [htri,hkh]

/-- For a steep positive slope, the cross triangle between z=0 and y=h
satisfies the upper-slope segment hypotheses. -/
theorem cross_upper_steep_constraints {h k y z : ℝ}
    (h0 : 0≤h) (hk : 1≤k)
    (_hy0 : 0≤y) (_hyh : y≤h) (_hz0 : 0≤z) (_hzh : z≤h)
    (htri : z≤k*y-(k-1)*h) :
    0≤k*y-z ∧ z+k*(h-y)≤h := by
  have hleft : 0≤(k-1)*h := by nlinarith [h0,hk]
  constructor
  · nlinarith [htri,hleft]
  · nlinarith [htri]

/-- A rational discriminant comparison allows a negative middle coefficient. -/
theorem interpolation_quadratic_nonneg (a b c u v : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : 0 ≤ b ∨ b^2 ≤ 4*a*c) : 0 ≤ a*u^2+b*u*v+c*v^2 := by
  by_cases hpos : 0 ≤ b
  · positivity
  have hdiscr := hb.resolve_left hpos
  have hroot : ((2 : ℝ)*Real.sqrt a*Real.sqrt c)^2 = 4*a*c := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hc]
    ring
  have hmiddle : -b ≤ 2*Real.sqrt a*Real.sqrt c := by
    apply (sq_le_sq₀ (by linarith) (by positivity)).1
    rw [hroot]
    nlinarith only [hdiscr]
  have hsafe : 0 ≤ (b+2*Real.sqrt a*Real.sqrt c)*u*v :=
    mul_nonneg (mul_nonneg (by linarith) hu) hv
  calc
    0 ≤ (Real.sqrt a*u-Real.sqrt c*v)^2+(b+2*Real.sqrt a*Real.sqrt c)*u*v :=
      add_nonneg (sq_nonneg _) hsafe
    _ = (Real.sqrt a)^2*u^2+b*u*v+(Real.sqrt c)^2*v^2 := by ring
    _ = _ := by rw [Real.sq_sqrt ha, Real.sq_sqrt hc]

/-- The two endpoints can use different branches of a reentrant clause. -/
theorem blended_wall_certificate (f₀ f₁ g₀ g₁ s k : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hk : 0 < k)
    (hf : 0 ≤ f₀) (hg : 0 ≤ g₁)
    (hm : 0 ≤ k*f₁+g₀ ∨ (k*f₁+g₀)^2 ≤ 4*(k*f₀)*g₁) :
    0 ≤ (1-s)*f₀+s*f₁ ∨ 0 ≤ (1-s)*g₀+s*g₁ := by
  have hpoly := interpolation_quadratic_nonneg (k*f₀) (k*f₁+g₀) g₁ (1-s) s
    (mul_nonneg hk.le hf) hg (sub_nonneg.mpr hs') hs hm
  have hblend : 0 ≤ k*(1-s)*((1-s)*f₀+s*f₁)+s*((1-s)*g₀+s*g₁) := by
    convert hpoly using 1
    ring
  by_contra! h
  by_cases hz : s=0
  · subst s
    simp at h
    simp at hblend
    exact (not_le_of_gt (mul_neg_of_pos_of_neg hk h.1)) hblend
  · have hleft := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hk.le (sub_nonneg.mpr hs')) h.1.le
    have hright := mul_neg_of_pos_of_neg (lt_of_le_of_ne hs (Ne.symm hz)) h.2
    exact (not_le_of_gt (add_neg_of_nonpos_of_neg hleft hright)) hblend

theorem face_extension_gain :
    (40881008755335610781275/81129638414606681695789005144064 : ℝ) > 1/2000000000 ∧
    (2075908025784/1099511627776 : ℝ)
        +40881008755335610781275/81129638414606681695789005144064
      = 153174976329669397045713238249051/81129638414606681695789005144064 := by
  norm_num

theorem slab_union_gain :
    (5784556642/2^64 : ℝ) = 2892278321/9223372036854775808 ∧
    (153174976329669397045713238249051/81129638414606681695789005144064 : ℝ)
        +2892278321/9223372036854775808
      = 153174976355110146203344808201819/81129638414606681695789005144064 := by
  norm_num

#print axioms uniform_control_choice
#print axioms wall_coefficients
#print axioms shift_control_bound
#print axioms material_rounding_loss
#print axioms half_angle_controls
#print axioms two_wall_segment
#print axioms ordered_walls_on_segment
#print axioms wall_along_tangent
#print axioms parallel_wall_clauses
#print axioms fixed_wall_sign_clause_segment
#print axioms square_section_z_segment
#print axioms cross_lower_triangle_segments
#print axioms cross_upper_triangle_segments
#print axioms cross_lower_slope_segments
#print axioms cross_upper_slope_segments
#print axioms cross_lower_shallow_constraints
#print axioms cross_lower_steep_constraints
#print axioms cross_upper_shallow_constraints
#print axioms cross_upper_steep_constraints
#print axioms variable_cross_triangle_area_coefficients
#print axioms slope_grid_triangle_area_ratios
#print axioms double_screw_slope_grid_fill_arithmetic
#print axioms slope_union_area_ratios
#print axioms double_screw_slope_union_fill_arithmetic
#print axioms blended_wall_certificate
#print axioms face_extension_gain
#print axioms slab_union_gain
#print axioms transfer
end OrourkeSofa.Motion
