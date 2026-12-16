import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A family of excluded balls from three displacement tests

The two displacement triples start at the tested material point and
end at the marked endpoints. The frame can vary with the tested point.
The resulting bound uses only the three squared distances.
-/

namespace OrourkeSofa.Separation
noncomputable section

def den (l k : ℝ) := 2*l*k+l+k
def weight (l k : ℝ) := l*(k+1)/den l k
def radiusSq (l k d H : ℝ) := (l*k-1)*((d-H)*l*k/den l k-l-k)/den l k

variable {l k : ℝ}

theorem one_axis (hl : 0 < l) (hk : 0 < k) (prod : 1 < l*k)
    (u v : ℝ) (limit : v^2 ≤ 1 ∨ 0 ≤ u*v) :
    1/k-l ≤ u^2/l+v^2/k+2*u*v := by
  rcases limit with limit|same
  case inr =>
    have sign : 1/k-l ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hk).mpr prod.le)
    exact sign.trans (add_nonneg (by positivity) (by linarith only [same]))
  have a := mul_nonneg hk.le (sq_nonneg (u+l*v))
  have b := mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr prod.le))
    (sub_nonneg.mpr limit)
  field_simp
  linarith only [a,b]

theorem last_axis (hl : 0 < l) (hk : 0 < k) (prod : 1 < l*k)
    (u v : ℝ) {H : ℝ} (limit : (u-v)^2 ≤ H) :
    -(l*k-1)*H/den l k ≤ u^2/l+v^2/k+2*u*v := by
  have a := sq_nonneg (k*(l+1)*u+l*(k+1)*v)
  have b := mul_nonneg (mul_nonneg (mul_pos hl hk).le (sub_nonneg.mpr prod.le))
    (sub_nonneg.mpr limit)
  have hn : 0 < den l k := by unfold den; positivity
  field_simp
  unfold den
  linarith only [a,b]

theorem weighted_distances (hl : 0 < l) (hk : 0 < k) (prod : 1 < l*k)
    {x y z X Y Z U V d H : ℝ}
    (left : y^2 ≤ 1 ∨ 0 ≤ Y*y) (right : X^2 ≤ 1 ∨ 0 ≤ x*X)
    (slab : (z-Z)^2 ≤ H) (a : U = x^2+y^2+z^2) (b : V = X^2+Y^2+Z^2)
    (c : d = (x-X)^2+(y-Y)^2+(z-Z)^2) :
    d+(1/k-l)+(1/l-k)-(l*k-1)*H/den l k ≤ (1+1/l)*U+(1+1/k)*V := by
  rw [a,b,c]
  have hx := one_axis hl hk prod x X right
  have hy := one_axis hk hl (by rwa [mul_comm]) Y y left
  have hz := last_axis hl hk prod z Z slab
  simp only [div_eq_mul_inv] at hx hy hz ⊢
  linarith only [hx,hy,hz]

/-- Here d = D² and the right side is the squared distance to the
point at fraction weight l k on the chord. -/
theorem ball (hl : 0 < l) (hk : 0 < k) {U V d H : ℝ}
    (h : d+(1/k-l)+(1/l-k)-(l*k-1)*H/den l k ≤ (1+1/l)*U+(1+1/k)*V) :
    radiusSq l k d H ≤ (1-weight l k)*U+weight l k*V-weight l k*(1-weight l k)*d := by
  have hn : 0 < den l k := by unfold den; positivity
  have eq : (1-weight l k)*U+weight l k*V-weight l k*(1-weight l k)*d - radiusSq l k d H =
      l*k/den l k * ((1+1/l)*U+(1+1/k)*V-
        (d+(1/k-l)+(1/l-k)-(l*k-1)*H/den l k)) := by
    unfold weight radiusSq
    field_simp
    unfold den
    ring
  exact sub_nonneg.mp (eq.symm ▸ mul_nonneg (div_pos (mul_pos hl hk) hn).le
    (sub_nonneg.mpr h))

theorem midpoint (hl : 1 < l) {d : ℝ} (hs : d-1 = 2*(l+1)^2) :
    weight l l = 1/2 ∧ radiusSq l l d 1 = (l-1)^2/2 := by
  have hp : 0 < l := by linarith
  have hn : 0 < den l l := by unfold den; positivity
  unfold weight radiusSq
  rw [hs]
  constructor <;> field_simp <;> unfold den <;> ring

/-- The slab displacement in the actual crossing can be larger
than the reference one in proportion to chord length. -/
theorem longer_chord (hl : 0 < l) (hk : 0 < k) (prod : 1 < l*k)
    {r t d₀ d H₀ H s : ℝ} (pos : 0 < d₀) (le : d₀ ≤ d) (span : s ≤ d)
    (tilt : H*d₀ ≤ H₀*d)
    (h : r^2 + (t-weight l k)^2*d₀ < radiusSq l k d₀ H₀) :
    r^2 + (t-weight l k)^2*s < radiusSq l k d H := by
  have hn : 0 < den l k := by unfold den; positivity
  have a := sub_pos.mpr prod
  have b := sub_nonneg.mpr le
  have cmp : radiusSq l k d₀ H₀*d ≤ radiusSq l k d H*d₀ := by
    have i := mul_nonneg (mul_pos hl hk).le (sub_nonneg.mpr tilt)
    have j := mul_nonneg (mul_pos (add_pos hl hk) hn).le b
    unfold radiusSq
    field_simp
    linarith only [i,j]
  apply lt_of_mul_lt_mul_right _ pos.le
  linarith only [cmp, mul_lt_mul_of_pos_right h (pos.trans_le le),
    mul_nonneg (sq_nonneg r) b, mul_nonneg (mul_nonneg (sq_nonneg (t-weight l k)) pos.le)
      (sub_nonneg.mpr span)]

theorem corner_budget {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 1)
    (near : r ≤ (1-x)^2+(1-y)^2) (far : 1+(67/100 : ℝ)^2 < r) : 2*(x+y) < 66/100 := by
  by_contra! ge
  have cmp : (1-x-y)^2 ≤ (67/100 : ℝ)^2 := by apply sq_le_sq' <;> linarith
  linarith [mul_nonneg hx hy]

/-- The cost on the right is affine in r² with a fixed tangent x. -/
theorem profile {x v : ℝ} (r : ℝ) (hx : 0 < x) (hx' : x ≤ 3/4) (hv : 1 ≤ v^2) :
    r*v ≤ (r^2+x^2)/(2*x)+3*(v^2-1)/8 := by
  have h := mul_nonneg hx.le (mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hv))
  field_simp
  linarith only [sq_nonneg (r-x*v), h]

theorem depth {F f p u : ℝ}
    (h : ∀ b : ℝ, 0 ≤ b → f-3*(p+b)^2/8+b*u ≤ F) :
    f-3*p^2/8+2*max 0 (u-3*p/4)^2/3 ≤ F := by
  rcases le_total 0 (u-3*p/4) with e|e
  · rw [max_eq_right e]
    linarith only [h (4*(u-3*p/4)/3) (by linarith)]
  · rw [max_eq_left e]
    linarith only [h 0 le_rfl]

/-- Up to the common denominator this is the sum of the two tail
bounds as long as the offset does not exceed the half width. -/
def sides (x s : ℝ) := (max 0 (x+s))^2+(max 0 (x-s))^2

theorem sides_mono {x s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : sides x s ≤ sides x t := by
  unfold sides
  by_cases pos : x-s ≤ 0
  · rw [max_eq_left pos,max_eq_left (show x-t ≤ 0 by linarith)]
    gcongr
  have hp : 0 ≤ x+s := by linarith
  rw [max_eq_right hp,max_eq_right (le_of_not_ge pos),max_eq_right (show 0 ≤ x+t by linarith)]
  rcases le_total 0 (x-t) with ge|ge
  · rw [max_eq_right ge]
    nlinarith
  · rw [max_eq_left ge]
    nlinarith [mul_nonneg (show 0 ≤ t-x by linarith) (show 0 ≤ 3*x+t by linarith)]

theorem square_mid (x y : ℝ) :
    2*(max 0 ((x+y)/2))^2 ≤ (max 0 x)^2+(max 0 y)^2 := by
  have h : max 0 ((x+y)/2) ≤ (max 0 x+max 0 y)/2 := by
    refine max_le (by positivity) ?_
    linarith [le_max_right 0 x,le_max_right 0 y]
  nlinarith [sq_nonneg (max 0 x-max 0 y),le_max_left 0 ((x+y)/2)]

theorem sides_pair (x : ℝ) {a b s : ℝ} (hs : 0 ≤ s) (h : 2*s ≤ a+b) :
    2*sides x s ≤ sides x a + sides x b := by
  have step := sides_mono (x:=x) hs (show s ≤ (a+b)/2 by linarith)
  have l := square_mid (x+a) (x+b)
  have r := square_mid (x-a) (x-b)
  rw [show (x+a+(x+b))/2 = x+(a+b)/2 by ring] at l
  rw [show (x-a+(x-b))/2 = x-(a+b)/2 by ring] at r
  unfold sides at *
  linarith

/-- A linear gain on the triangle x + y ≤ 1 suffices. -/
theorem corner_gain {a b c d g x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (triangle : x+y ≤ 1) (side : a+g ≤ b) (opp : 3*a+4*g ≤ 2*b+c)
    (area : (1-y)*((1-x)*a+x*b)+y*((1-x)*b+x*c) ≤ d) :
    a+g*(x+y) ≤ d := by
  have cmp : 0 ≤ x+y-4*x*y := by
    linarith only [sq_nonneg (x-y),
      mul_nonneg (add_nonneg hx hy) (sub_nonneg.mpr triangle)]
  linarith only [area,mul_le_mul_of_nonneg_left side cmp,
    mul_le_mul_of_nonneg_left opp (mul_nonneg hx hy)]

/-- Normalize the coefficient vector to unit length. On the triangular
part of a square projection, the tail has area (a+b-2*z)²/(8*a*b). -/
theorem triangle_tail {a b z t : ℝ} (unit : a^2+b^2 = 1) (pos : 0 < a*b)
    (h : (a+b-2*z)^2 ≤ 8*a*b*t) (hz : 2*z ≤ 1) (le : 1 ≤ a+b)
    (hi : a+b ≤ 14143/10000) : (207/250 : ℝ)*(1/2-z) ≤ t := by
  have u : 207/250*(a*b) ≤ a+b-1 := by
    linarith only [unit, mul_nonneg (sub_nonneg.mpr le)
      (show 0 ≤ 2-(207/250)*(a+b+1) by linarith)]
  apply le_of_mul_le_mul_left _ pos
  linarith only [h, sq_nonneg ((a+b-1)-(1-2*z)),
    mul_le_mul_of_nonneg_right u (sub_nonneg.mpr hz)]

theorem negative_threshold {L z : ℝ} (h : 0 < L) (upper : L ≤ 14143/10000)
    (hz : 0 ≤ z) (le : z ≤ L/2) :
    (207/250 : ℝ)*(1/2+z) ≤ 1/2+z/L := by
  field_simp
  rcases le_total 1 (207/250*L) with e|e
  · linarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr e),
      mul_nonneg h.le (show 0 ≤ 2-(207/250)*(L+1) by linarith)]
  · linarith only [mul_nonneg hz (sub_nonneg.mpr e),h]

/-- Two different projections, bounded by a common norm. The displacement
tests use the two different signs of the common offset. -/
theorem tilted_pair {g h G a b x y d u v : ℝ}
    (gp : 0 < g) (hp : 0 < h) (ga : g ≤ G) (ha : h ≤ G)
    (one : min 1 ((207/250)*(g/2-x)/g) ≤ u)
    (two : min 1 ((207/250)*(h/2-y)/h) ≤ v)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (norms : 2*a ≤ g+h) (sum : x+y ≤ 2*b-2*d) :
    min 1 ((207/250)*(a-2*b+2*d)/G) ≤ u+v := by
  by_cases hit : 1 ≤ u+v
  · exact (min_le_left _ _).trans hit
  have l := (div_le_iff₀ gp).mp ((min_le_iff.mp one).resolve_left (by linarith))
  have r := (div_le_iff₀ hp).mp ((min_le_iff.mp two).resolve_left (by linarith))
  refine (min_le_right _ _).trans ((div_le_iff₀ (gp.trans_le ga)).mpr ?_)
  linarith only [l,r,norms,sum,mul_le_mul_of_nonneg_left ga hu,
    mul_le_mul_of_nonneg_left ha hv]

/-- From a full slab at the test point's crossing to the common
reference displacement H = min(1, E + q D₀)². -/
theorem slab_scale {q D D₀ E z : ℝ} (hp : 0 < D₀) (hd : D₀ ≤ D)
    (he : 0 ≤ E) (slab : |z| ≤ 1) (ends : |z| ≤ E+q*D) :
    z^2 * D₀^2 ≤ min 1 (E+q*D₀)^2 * D^2 := by
  have h : |z| * D₀ ≤ min 1 (E+q*D₀)*D := by
    rw [min_mul_of_nonneg _ _ (hp.le.trans hd)]
    exact le_min (by linarith [mul_le_mul_of_nonneg_right slab hp.le])
      (by linarith [mul_nonneg he (sub_nonneg.mpr hd),mul_le_mul_of_nonneg_right ends hp.le])
  simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hp.le) h 2

theorem bin_radius {t₀ t₁ t r₀ r₁ d H r : ℝ}
    (lower : t₀ ≤ t) (upper : t ≤ t₁) (hd : 0 ≤ d) (h₀ : 0 ≤ H) (h₁ : H ≤ 1)
    (mix : r^2 = (1-H)*r₀^2+H*r₁^2)
    (left : r₀^2+d*max ((t₀-weight l k)^2) ((t₁-weight l k)^2) < radiusSq l k d 0)
    (right : r₁^2+d*max ((t₀-weight l k)^2) ((t₁-weight l k)^2) < radiusSq l k d 1) :
    r^2+(t-weight l k)^2*d < radiusSq l k d H := by
  let a := max ((t₀-weight l k)^2) ((t₁-weight l k)^2)
  have h : (t-weight l k)^2 ≤ a := by
    rcases le_total t (weight l k) with e|e
    · exact le_trans (by nlinarith) (le_max_left _ _)
    · exact le_trans (by nlinarith) (le_max_right _ _)
  have cmp : (1-H)*(r₀^2+d*a)+H*(r₁^2+d*a) <
      (1-H)*radiusSq l k d 0+H*radiusSq l k d 1 := by
    rcases eq_or_lt_of_le h₁ with e|e
    · simpa only [e,sub_self,zero_mul,zero_add,one_mul] using
        (show r₁^2+d*a < radiusSq l k d 1 from right)
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left left (sub_pos.mpr e))
        (mul_le_mul_of_nonneg_left right.le h₀)
  have eq : (1-H)*radiusSq l k d 0+H*radiusSq l k d 1 = radiusSq l k d H := by
    unfold radiusSq
    ring
  rw [eq] at cmp
  linarith only [cmp,mix,mul_le_mul_of_nonneg_left h hd]

/-- Truncation of a disk's squared radius along each ray of the square. -/
theorem polar_area {a b z H : ℝ} (h₀ : 0 ≤ H) (h₁ : H ≤ 1) :
    (1-H)*min a z+H*min b z ≤ min ((1-H)*a+H*b) z := by
  exact le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr h₁))
    (mul_le_mul_of_nonneg_left (min_le_left _ _) h₀))
    (by linarith only [mul_le_mul_of_nonneg_left (min_le_right a z) (sub_nonneg.mpr h₁),
      mul_le_mul_of_nonneg_left (min_le_right b z) h₀])

theorem far_station {t₀ t₁ η W E : ℝ} (right : t₁ ≤ 1/2)
    (lo : t₀ ≤ η) (hi : η ≤ 1/2) (he : 0 ≤ E) (bound : 1.06*E ≤ W) :
    W*t₀-0.53*E ≤ W*(1-t₁)-1.06*(1-η)*E := by
  have p : 0 ≤ W := by linarith
  linarith only [mul_nonneg p (show 0 ≤ (1/2-t₁)+(η-t₀) by linarith),
    mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr bound)]

theorem station_error {D K t : ℝ} (h : K ≤ D) (e : D-K ≤ 0.4) :
    D*t-0.34*(D-K) ≤ K*t+0.4*max 0 (t-0.34) := by
  linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (t-0.34)) (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right e (le_max_left 0 (t-0.34))]

theorem volume_cut {v d κ W loss L : ℝ} (hp : 0 < κ) (walls : 2*d ≤ L)
    (mass : (v+W)*κ+loss ≤ 2*d) (test : L-loss < (481/250+W)*κ) :
    v < 481/250 := by
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith

#print axioms slab_scale
#print axioms bin_radius
#print axioms polar_area
#print axioms far_station
#print axioms station_error
#print axioms volume_cut
#print axioms one_axis
#print axioms last_axis
#print axioms weighted_distances
#print axioms ball
#print axioms midpoint
#print axioms longer_chord
#print axioms corner_budget
#print axioms profile
#print axioms depth
#print axioms corner_gain
#print axioms triangle_tail
#print axioms negative_threshold
#print axioms tilted_pair
#print axioms sides_mono
#print axioms square_mid
#print axioms sides_pair

end
end OrourkeSofa.Separation
