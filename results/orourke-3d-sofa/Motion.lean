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

/-- The two elbow predicates are the clauses in constraints.py. -/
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
theorem upper_diagonal_triangle_segments {h y z : ℝ} (hh : 0 ≤ h)
    (hy : 0 ≤ y) (hy' : y ≤ h) (hz : 0 ≤ z) (hz' : z ≤ h) (hs : h ≤ y+z) :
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
#print axioms blended_wall_certificate
#print axioms face_extension_gain
#print axioms slab_union_gain
#print axioms transfer
end OrourkeSofa.Motion
