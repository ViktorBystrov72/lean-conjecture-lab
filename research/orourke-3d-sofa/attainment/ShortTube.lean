import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A length test for an enclosing unit square tube

Scalar comparisons for SHORT_TUBE.md. The slice geometry, choice of a
diagonal pose and the integrals of the square projection are written proofs.
-/

namespace OrourkeSofa.ShortTube

/-- A trapezoid of area one fifth at the top of a square projection. -/
theorem trapezoid (a b : ℝ) (ha : 0 < a) (hb : a ≤ 1) (unit : a^2 + b^2 = 1) :
    2/5 ≤ 2*a/5 + 5*b^2/(24*a) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < 24*a)]
  linarith only [unit, hb, sq_nonneg (a-1)]

/-- The upper triangle of area one fifth. -/
theorem triangle (h t : ℝ) (hh : 1/2 ≤ h) (unit : 4*h^2 = 1 + 5*t^2) :
    2/5 ≤ h - 2*t/3 := by
  by_contra! bad
  have g := mul_pos (show 0 < 2/5 + 2*t/3 - h by linarith)
    (show 0 < 2/5 + 2*t/3 + h by linarith)
  linarith only [g, unit, sq_nonneg (t-48/145)]

/-- For a slab whose axis coefficient is large, the length lost in
the two tails is too large. The premise uses the centered slab. -/
theorem slab (p l w loss : ℝ) (lo : 1/5 ≤ p) (hi : p ≤ 52/100)
    (nl : 0 ≤ l) (unit : l^2+p^2=1) (threshold : 2*l*w=1-21*p/10)
    (bound : 2*l*(2/5-w)/5 ≤ p*loss) :
    171/1000 < loss := by
  have hl : 85/100 ≤ l := by
    by_contra! bad
    linarith only [unit, mul_pos (sub_pos.mpr bad) (show 0 < 85/100+l by linarith),
      mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 52/100+p by linarith)]
  have small : 1-l ≤ 29*p/100 := by
    have le : p^2 ≤ (52/100)*p := by
      linarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ p by linarith)]
    linarith only [unit, le, lo, sq_nonneg (1-l),
      mul_nonneg (show 0 ≤ 1-l by
        by_contra! h
        linarith only [unit, sq_nonneg p, mul_pos (sub_pos.mpr h)
          (show 0 < l+1 by linarith)]) (sub_nonneg.mpr hl)]
  by_contra! h
  linarith only [bound, threshold, lo, small,
    mul_le_mul_of_nonneg_left h (show 0 ≤ p by linarith)]

/-- The short-tube hypothesis forces very small pitch. -/
theorem pitch (p l a : ℝ) (np : 0 ≤ p) (small : p < 1/5)
    (nl : 0 ≤ l) (unit : l^2+p^2=1) (half : 2*a^2=1) :
    514/1000 < 21*l/40 ∧ a-21*l/40 < 193/1000 ∧ l ≤ 1 := by
  have hl : 9795/10000 < l := by
    by_contra! bad
    linarith only [unit, mul_nonneg (sub_nonneg.mpr bad)
      (show 0 ≤ 9795/10000+l by linarith), mul_pos (sub_pos.mpr small)
      (show 0 < 1/5+p by linarith)]
  have ha : a < 70711/100000 := by
    by_contra! bad
    linarith only [half, mul_nonneg (sub_nonneg.mpr bad)
      (show 0 ≤ a+70711/100000 by linarith)]
  refine ⟨by linarith, by linarith, ?_⟩
  by_contra! h
  linarith only [unit, sq_nonneg p, mul_pos (sub_pos.mpr h) (show 0 < l+1 by linarith)]

/-- Expected excess at 0.193 when the cutoff is on the density plateau. -/
theorem plateau (a : ℝ) (pa : 0 < a) :
    452/10000 < (a/6 + (1/12+(193/1000)^2)/a - 193/1000)/2 := by
  have h : 2*(452/10000) + 193/1000 - a/6 < (1/12+(193/1000)^2)/a := by
    apply (lt_div_iff₀ pa).mpr
    linarith only [sq_nonneg (a-8502/10000)]
  linarith

/-- The other formula at 0.193, with the denominator cleared. -/
theorem slope (h : ℝ) (low : 1/2 ≤ h) :
    452/10000*(12*h^2-3) < (h-193/1000)^3 := by
  have e := mul_nonneg (sq_nonneg (h-694/1000))
    (show 0 ≤ h+2*(694/1000)-3*(193/1000)-12*(452/10000) by linarith)
  linarith only [low,e]

/-- Upper bound for the tail removed by truncating the loss. -/
theorem truncate (h : ℝ) (low : 514/1000 ≤ h) (high : h ≤ 70711/100000) :
    (h-514/1000)^3 < 241/100000*(12*h^2-3) := by
  have e := mul_nonneg (sub_nonneg.mpr high) (sq_nonneg (h-514/1000))
  have f := mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr low)
  linarith only [low, high, e, f]

/-- The forbidden gap when both sides of the diagonal are used, or
the length restriction when at most one side is used. -/
theorem gap (a j d L occupied : ℝ) (length : L ≤ 4*a) (high : a ≤ j)
    (defn : d = a-L/4)
    (cut : occupied ≤ 2*a ∨ occupied ≤ L-2*(j-a)) :
    2 * min (max 0 (|j-L/4|-d)) ((L-2*a)/2) ≤ L-occupied := by
  rw [abs_of_nonneg (by linarith : 0 ≤ j-L/4), max_eq_right (by linarith)]
  rcases cut with one | both
  · linarith only [one, min_le_right (j-L/4-d) ((L-2*a)/2)]
  · linarith [min_le_left (j-L/4-d) ((L-2*a)/2)]

/-- Volume comparison after integrating the clipped loss. -/
theorem volume (l small big V : ℝ) (nl : 0 ≤ l) (unit : l ≤ 1)
    (s : 452/10000 < small) (b : big < 241/100000)
    (bound : 4*(small-big) ≤ l*(21/10-V)) (target : 1929/1000 ≤ V) :
    False := by
  linarith only [s, b, unit, bound, mul_le_mul_of_nonneg_left target nl]

#print axioms trapezoid
#print axioms triangle
#print axioms slab
#print axioms pitch
#print axioms plateau
#print axioms slope
#print axioms truncate
#print axioms gap
#print axioms volume

end OrourkeSofa.ShortTube
