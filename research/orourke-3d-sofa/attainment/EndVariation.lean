import FrameRates
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# End cuts at a switch

The frame derivatives, the loss along each individual line for a family
of simultaneous cuts, and the consequence of an integral comparison.
The connected replacement and the geometric comparison are in END_VARIATION.md.
-/

open MeasureTheory
open OrourkeSofa.FrameRates

namespace OrourkeSofa.EndVariation

/-- First-order height difference, using the actual orthogonality relation. -/
theorem rate (s c a x y z : ℝ) :
    HasDerivAt (fun h : ℝ => height (c*h) (s*h) (a*h) (s*h+(a*h)*(c*h)) x y z)
      (-c*x-a*z) 0 := by
  have lin (d : ℝ) : HasDerivAt (fun h : ℝ => d*h) d 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul d
  have v : HasDerivAt (fun h : ℝ => s*h+(a*h)*(c*h)) s 0 := by
    convert (lin s).add ((lin a).mul (lin c)) using 1
    simp
  simpa [scaledRate, rateNumer, widthSq] using
    normalize x y z (lin c) (lin s) (lin a) v

/-- The first threshold has x = 0. -/
theorem first (s c a x z u : ℝ) :
    HasDerivAt (fun h : ℝ =>
      height (c*h) (s*h) (a*h) (s*h+(a*h)*(c*h)) (0-x) 1 (u-z))
      (c*x-a*(u-z)) 0 := by
  simpa using rate s c a (0-x) 1 (u-z)

/-- At the second threshold z = 1, reverse the sign of the height form. -/
theorem second (s c a x z u : ℝ) :
    HasDerivAt (fun h : ℝ =>
      -height (c*h) (s*h) (a*h) (s*h+(a*h)*(c*h)) (u-x) (-1) (1-z))
      (a*(1-z)+c*(u-x)) 0 := by
  convert (rate s c a (u-x) (-1) (1-z)).neg using 1
  ring

/-- One cut protects a height alternative against every surviving witness. -/
theorem protect (b m l b' m' C v δ θ ε : ℝ) (old : b ≤ l + 1)
    (cut : l+δ*C ≤ m) (cost : v ≤ C) (nc : 0 ≤ C) (nd : 0 ≤ δ)
    (lo : 0 ≤ θ) (hi : θ ≤ 1)
    (rise : b'-m' ≤ b-m + δ*θ*v + ε) : b'-m' ≤ 1+ε := by
  have step : θ*v ≤ C := calc
    _ ≤ θ*C := mul_le_mul_of_nonneg_left cost lo
    _ ≤ C := mul_le_of_le_one_left nc hi
  linarith only [old, cut, rise, mul_le_mul_of_nonneg_left step nd]

/-- Several tilted end cuts on one line cost at most a single depth.
The family can be infinite. The old material need not fill an interval. -/
theorem fiber {ι : Type*} (S : Set ℝ) (a b : ι → ℝ) (h r : ℝ)
    (ph : 0 ≤ h) (pr : 0 < r) (slope : ∀ i, r ≤ a i)
    (old : ∀ y ∈ S, ∀ i, b i ≤ a i*y) :
    volume {y ∈ S | ∃ i, a i*y < b i+h} ≤ ENNReal.ofReal (h/r) := by
  have order (x y : ℝ) (hx : x ∈ S) (hy : ∃ i, a i*y < b i+h) :
      y-x ≤ h/r := by
    rcases hy with ⟨i, hi⟩
    by_cases po : 0 ≤ y-x
    · rw [le_div_iff₀ pr, mul_comm]
      linarith only [mul_le_mul_of_nonneg_right (slope i) po, old x hx i, hi]
    · exact (le_of_not_ge po).trans (div_nonneg ph pr.le)
  apply (Real.volume_le_diam _).trans
  apply Metric.ediam_le_of_forall_dist_le
  rintro x ⟨hx,fx⟩ y ⟨hy,fy⟩
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith only [order x y hx fy], order y x hy fx⟩

/-- A positive patch gain requires an adverse set of positive end area. -/
theorem end_area {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (g : ℝ) (pos : 0 < g)
    (integrable : Integrable (fun m => max 0 (f m)) μ)
    (comparison : g ≤ ∫ m, max 0 (f m) ∂μ) :
    0 < μ {m | 0 < f m} := by
  have eq : Function.support (fun m => max 0 (f m)) = {m | 0 < f m} := by
    ext m
    change max 0 (f m) ≠ 0 ↔ 0 < f m
    exact (ne_iff_lt_or_gt.trans (or_iff_right (not_lt.mpr (le_max_left _ _)))).trans
      (by simp)
  rw [← eq]
  exact (integral_pos_iff_support_of_nonneg (fun _ => le_max_left _ _) integrable).mp
    (pos.trans_le comparison)

/-- If the other coefficient vanishes, a strictly positive tilt is forced. -/
theorem tilt (x k K z : ℝ) (hx : 0 ≤ x) (zero : K = 0)
    (bad : 0 < k*x+K*z) : 0 < k := by
  rw [zero, zero_mul, add_zero] at bad
  exact pos_of_mul_pos_left bad hx

#print axioms rate
#print axioms first
#print axioms second
#print axioms protect
#print axioms fiber
#print axioms end_area
#print axioms tilt

end OrourkeSofa.EndVariation
