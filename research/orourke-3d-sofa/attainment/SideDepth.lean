import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Volume comparisons for a tie near the end of a tube

The geometry and integrations are in SIDE_DEPTH.md. The constants below
are exact rational numbers.
-/

namespace OrourkeSofa.SideDepth

/-- Cost of the corner cap cut at the smallest coefficient. -/
theorem cap (a b c : ℝ) (ha : 1/2 ≤ a) (hb : c ≤ b) (hc : 0 < c) :
    c^3/(6*a*b*c) ≤ c/3 := by
  have ha' : 0 < a := by linarith
  have hb' := hc.trans_le hb
  rw [div_le_iff₀ (by positivity : 0 < 6*a*b*c)]
  have h : c ≤ 2*a*b := by linarith only [hb,mul_le_mul_of_nonneg_right ha hb'.le]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg c)]

/-- Estimate after cutting the cap. -/
theorem nonnegative (a b c : ℝ) (unit : a^2+b^2+c^2 = 1) :
    2/5 + a+b+c/3 < 77/40 := by
  have h : (a+b+c/3)^2 ≤ 19/9 := by
    linarith only [unit,sq_nonneg (a-b),sq_nonneg (a/3-c),sq_nonneg (b/3-c)]
  by_contra! h'
  have p : 61/40 ≤ a+b+c/3 := by linarith
  linarith only [h,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 61/40) p 2]

/-- The transverse length cannot be small if the negative wall has
an outer witness. -/
theorem transverse (a d : ℝ) (ha : a ≤ 1)
    (unit : a^2+d^2 = 1) (test : 1 ≤ (283/200)*d+(2/5)*a) :
    21/50 ≤ d ∧ a ≤ 91/100 := by
  have h : 21/50 ≤ d := by linarith
  refine ⟨h, ?_⟩
  by_contra! h'
  linarith only [unit,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 21/50) h 2,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 91/100) h'.le 2]

/-- Even empty fibers admit the upper bound after clipping the deficit. -/
theorem floor (a d : ℝ) (ha : a ≤ 91/100) (hd : 21/50 ≤ d) :
    7/25 ≤ 7/5*(1-a)+2/5*d := by linarith

/-- The width of the allowed interval in the orthogonal coordinate is at
most twice the deficit level. Here p is the product of the two coefficients. -/
theorem strip (h p eta u : ℝ) (hp : 0 < p)
    (he : 0 ≤ eta) (bound : u*h ≤ 1) (eq : 1-2*p = eta*u) :
    (h-eta)/p ≤ 2*h := by
  rw [div_le_iff₀ hp]
  linarith only [congrArg (fun x : ℝ => x*h) eq, mul_le_mul_of_nonneg_left bound he]

/-- The integrated loss on [0, 7/25] reduces the leading constant to 5/4. -/
theorem loss : (283/200:ℝ) - (7/25 - 283/200*(7/25)^2) ≤ 5/4 := by norm_num

/-- Positivity certificate for the squared comparison in the mixed case. -/
theorem quartic (a : ℝ) (ha : 0 ≤ a) :
    (61/40+a-77/40*a^2)^2 > (1-a^2)*(5/4+71/100*a)^2 := by
  let t := a-13/16
  have h : 0 < (4209725*a^2+(38126425/8)*a+295040975/256)*t^2 +
      1683425/1024*t+237773325/65536 := by
    have h₁ := mul_nonneg (sq_nonneg a) (sq_nonneg t)
    have h₂ := mul_nonneg ha (sq_nonneg t)
    linarith only [h₁,h₂,sq_nonneg (1000*t+1),sq_nonneg t,sq_nonneg (200*t-1)]
  dsimp [t] at h
  linarith only [h]

/-- Fiber integration leads to a strict bound on volume. -/
theorem mixed (a d V : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1)
    (unit : a^2+d^2 = 1)
    (fibers : d^2*V ≤ 5/4*d-a*(1-71/100*d)+2/5) : V < 77/40 := by
  have left : 0 < 61/40+a-77/40*a^2 := by
    linarith only [mul_nonneg ha (sub_nonneg.mpr hu),hu]
  have h := quartic a ha
  have h₁ : 1-a^2 = d^2 := by linarith
  rw [h₁,← mul_pow] at h
  by_contra! bad
  have h₂ : 61/40+a-77/40*a^2 ≤ d*(5/4+71/100*a) := by
    linarith only [fibers,unit,mul_le_mul_of_nonneg_left bad (sq_nonneg d)]
  exact (not_le_of_gt h) (pow_le_pow_left₀ left.le h₂ 2)

#print axioms cap
#print axioms nonnegative
#print axioms transverse
#print axioms floor
#print axioms strip
#print axioms loss
#print axioms quartic
#print axioms mixed

end OrourkeSofa.SideDepth
