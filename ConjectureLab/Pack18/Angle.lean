module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Real-variable checks for closed angle bands used in the packing of 18 unit squares.
These estimates use only the rational half-angle parametrization. They are
independent of the interval traversal, certificate files and code generation.
-/

@[expose] public section
namespace ConjectureLab.Pack18.Angle

noncomputable def C (t : ℝ) : ℝ := (1-t^2)/(1+t^2)
noncomputable def S (t : ℝ) : ℝ := 2*t/(1+t^2)

theorem unit (t : ℝ) : C t ^ 2 + S t ^ 2 = 1 := by
  have ht : 0 < 1+t^2 := by positivity
  unfold C S
  field_simp
  ring

/-- No rationality restriction is imposed on the orientation. -/
theorem chart {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (h : c^2+s^2=1) :
    ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧ C t = c ∧ S t = s := by
  have hp : 0 < 1+c := by linarith
  have bound : s ≤ 1 := by nlinarith only [h, sq_nonneg c, sq_nonneg (s-1)]
  have hq : 0 < 1+(s/(1+c))^2 := by positivity
  refine ⟨s/(1+c), ⟨div_nonneg hs hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩, ?_, ?_⟩
  · rw [C, div_eq_iff hq.ne']
    field_simp
    linear_combination -(1+c)*h
  · rw [S, div_eq_iff hq.ne']
    field_simp
    linear_combination -s*h

/-- Reflection exchanges the two components and reverses the chart. -/
theorem reflection {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t)/(1+t) ∈ Set.Icc (0:ℝ) 1 ∧
    C ((1-t)/(1+t)) = S t ∧ S ((1-t)/(1+t)) = C t := by
  have hp : 0 < 1+t := by linarith [ht.1]
  have hd : 0 < 1+t^2 := by positivity
  have hq : 0 < 1+((1-t)/(1+t))^2 := by positivity
  refine ⟨⟨div_nonneg (sub_nonneg.mpr ht.2) hp.le, (div_le_iff₀ hp).mpr (by linarith [ht.1])⟩,
    ?_, ?_⟩ <;> unfold C S <;> field_simp <;> ring

set_option maxHeartbeats 1000000 in
/-- For an angular band in the half-angle chart, each intermediate unit
    direction is a nonnegative combination of both endpoint directions. -/
theorem interpolation {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (ht : t ∈ Set.Icc a b) :
    ∃ l r : ℝ, 0 ≤ l ∧ 0 ≤ r ∧
      C t = l*C a + r*C b ∧ S t = l*S a + r*S b ∧
      1 ≤ l+r ∧ l+r ≤ 1+(b-a)^2/2 := by
  have ht0 := ha.trans ht.1
  have hb := ha.trans hab.le
  have hba := sub_pos.mpr hab
  have hta := sub_nonneg.mpr ht.1
  have hbt := sub_nonneg.mpr ht.2
  have hab1 : 0 < 1+a*b := by positivity
  have hat : 0 < 1+a^2 := by positivity
  have hbb : 0 < 1+b^2 := by positivity
  have htt : 0 < 1+t^2 := by positivity
  let l := (b-t)*(1+b*t)*(1+a^2) / ((b-a)*(1+a*b)*(1+t^2))
  let r := (t-a)*(1+a*t)*(1+b^2) / ((b-a)*(1+a*b)*(1+t^2))
  have total : l + r = 1 + 2*(b-t)*(t-a)/((1+a*b)*(1+t^2)) := by
    dsimp [l,r]
    field_simp
    ring
  refine ⟨l,r,by dsimp [l]; positivity,by dsimp [r]; positivity,?_,?_,?_,?_⟩
  · dsimp [l,r,C]
    field_simp
    ring
  · dsimp [l,r,S]
    field_simp
    ring
  · rw [total]
    exact le_add_of_nonneg_right (by positivity)
  · rw [total]
    apply add_le_add_right
    have bound : (1:ℝ) ≤ (1+a*b)*(1+t^2) :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (by positivity))
    apply (div_le_iff₀ (mul_pos hab1 htt)).mpr
    calc
      _ ≤ (b-a)^2 / 2 := by nlinarith only [sq_nonneg (b+a-2*t)]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) bound

/-- A common strictly positive endpoint test also holds between endpoints.
    This includes the determinant tests for opposite chord crossings. -/
theorem positive_between {a b t x y z : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (ht : t ∈ Set.Icc a b) (hz : 0 ≤ z)
    (lo : z < x*C a + y*S a) (hi : z < x*C b + y*S b) :
    z < x*C t + y*S t := by
  obtain ⟨l,r,hl,hr,hc,hs,one,_⟩ := interpolation ha hab ht
  have base := le_mul_of_one_le_right hz one
  rw [hc,hs]
  rcases lt_or_eq_of_le hl with h | h
  · linarith only [base, mul_lt_mul_of_pos_left lo h, mul_le_mul_of_nonneg_left hi.le hr]
  · have hr' : 0 < r := by linarith only [one,h]
    linarith only [base, mul_le_mul_of_nonneg_left lo.le hl, mul_lt_mul_of_pos_left hi hr']

/-- If a projection is at least d somewhere in the band, one endpoint
    carries at least the discounted projection used in the integer kernel. -/
theorem endpoint_projection {a b t x y d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (ht : t ∈ Set.Icc a b) (hd : 0 ≤ d)
    (sep : d ≤ x*C t + y*S t) :
    d*(1-(b-a)^2/2) ≤ x*C a + y*S a ∨ d*(1-(b-a)^2/2) ≤ x*C b + y*S b := by
  obtain ⟨l,r,hl,hr,hc,hs,one,cap⟩ := interpolation ha hab ht
  let k := (b-a)^2/2
  have bound : (l+r)*(1-k) ≤ 1 := by
    have h0 : 0 ≤ k := by unfold k; positivity
    change l+r ≤ 1+k at cap
    nlinarith only [cap, mul_le_mul_of_nonneg_right one h0]
  by_contra! H
  rw [hc,hs] at sep
  have cost := mul_le_mul_of_nonneg_left bound hd
  dsimp [k] at cost
  rcases lt_or_eq_of_le hl with h | h
  · linarith only [sep,cost,mul_lt_mul_of_pos_left H.1 h,mul_le_mul_of_nonneg_left H.2.le hr]
  · have hr' : 0 < r := by linarith only [one,h]
    linarith only [sep,cost,mul_le_mul_of_nonneg_left H.1.le hl,mul_lt_mul_of_pos_left H.2 hr']

noncomputable def u (t x y : ℝ) : ℝ := C t*x + S t*y
noncomputable def v (t x y : ℝ) : ℝ := -S t*x + C t*y

theorem rotation_bound {t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) :
    |C t*C m + S t*S m| + |S t*C m - C t*S m| ≤ 1 + 2*|t-m| := by
  have circ : (C t*C m + S t*S m)^2 + (S t*C m - C t*S m)^2 = 1 := by
    linear_combination (C m^2 + S m^2) * unit t + unit m
  have cos : |C t*C m + S t*S m| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    nlinarith only [circ,sq_nonneg (S t*C m - C t*S m)]
  have h1 : 0 < 1+t^2 := by positivity
  have h2 : 0 < 1+m^2 := by positivity
  have e : S t*C m - C t*S m = 2*(t-m)*(1+t*m)/((1+t^2)*(1+m^2)) := by
    unfold C S
    field_simp
    ring
  apply add_le_add cos
  rw [e, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by positivity : 0 < 1+t*m), abs_of_pos (mul_pos h1 h2)]
  apply (div_le_iff₀ (mul_pos h1 h2)).mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [sq_nonneg (t-m), mul_nonneg ht hm, sq_nonneg (t*m)]

/-- Inflation of a closed square under a change of frame. The same theorem
    applies in both directions. For uniform bands the width w is 1/B. -/
theorem frame_change {t m x y h w : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m)
    (close : 2*|t-m| ≤ w) (hx : |u m x y| ≤ h) (hy : |v m x y| ≤ h) :
    |u t x y| ≤ (1+w)*h ∧ |v t x y| ≤ (1+w)*h := by
  let A := C t*C m + S t*S m
  let B := S t*C m - C t*S m
  have rot : |A| + |B| ≤ 1+w := (rotation_bound ht hm).trans (by linarith only [close])
  have h0 := (abs_nonneg _).trans hx
  have first : u t x y = A*u m x y + B*v m x y := by
    dsimp [A,B,u,v]
    linear_combination -(C t*x + S t*y) * unit m
  have second : v t x y = A*v m x y + (-B)*u m x y := by
    dsimp [A,B,u,v]
    linear_combination -(-S t*x + C t*y) * unit m
  constructor
  · rw [first]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right rot h0)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  · rw [second]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_neg]
    apply le_trans _ (mul_le_mul_of_nonneg_right rot h0)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))

/-- From one certified midpoint hit, every true nearest mark lies inside. -/
theorem nearest_strict {t m x y X Y h w : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m)
    (close : 2*|t-m| ≤ w) (hx : |u m x y| ≤ h) (hy : |v m x y| ≤ h)
    (margin : (1+w)*h < 1/2)
    (nearest : max |u t X Y| |v t X Y| ≤ max |u t x y| |v t x y|) :
    |u t X Y| < 1/2 ∧ |v t X Y| < 1/2 := by
  obtain ⟨a,b⟩ := frame_change ht hm close hx hy
  exact max_lt_iff.mp ((nearest.trans (max_le a b)).trans_lt margin)

end ConjectureLab.Pack18.Angle
