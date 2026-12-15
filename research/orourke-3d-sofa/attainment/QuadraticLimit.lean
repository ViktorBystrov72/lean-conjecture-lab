import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A sign test for the two quadratic support limits

The two centered displacements have zero resultant and lie along a
single line. The sign on each half of a material section forces the
dual domain to collapse onto the axis. See QUADRATIC_LIMIT.md.
-/

namespace OrourkeSofa.QuadraticLimit

/-- Below the increasing graph, a sample d with negative second
coordinate is collinear with the mean displacement (a,b).
The other mean's first coordinate c is nonnegative. The same statement
applies above the graph with both displacements negated. -/
theorem sample_sign (X Y x a b c : ℝ)
    (other : 0 ≤ c) (balance : a+c = 0)
    (direction : (X-x)*b = Y*a) (mean : b < 0) (sample : Y < 0) :
    X ≤ x := by
  by_contra! bad
  have h := mul_neg_of_pos_of_neg (sub_pos.mpr bad) mean
  linarith only [h, direction,
    mul_nonneg_of_nonpos_of_nonpos sample.le (show a ≤ 0 by linarith only [other,balance])]

/-- The horizontal subgradient comparison after subtracting the quadratic. -/
theorem tangent (A B X X' x : ℝ)
    (pos : X ≤ x) (ord : X ≤ X') (subgrad : A+x*(X'-X) ≤ B) :
    A-X^2/2 ≤ B-X'^2/2+(X'-X)^2/2 := by
  linarith only [subgrad, mul_nonneg (sub_nonneg.mpr pos) (sub_nonneg.mpr ord)]

/-- An error of order two per step implies monotonicity. The proof
uses repeated bisection, with the number of subintervals unbounded. -/
theorem monotone (A : ℝ → ℝ)
    (step : ∀ x y : ℝ, x ≤ y → A x ≤ A y+(y-x)^2/2) :
    Monotone A := by
  have refine : ∀ (n : ℕ) (x y : ℝ), x ≤ y →
      (n+1:ℝ) * (A x-A y) ≤ (y-x)^2/2 := by
    intro n
    induction n with
    | zero =>
      intro x y h
      push_cast
      linarith only [step x y h]
    | succ n ih =>
      intro x y h
      have a := ih x ((x+y)/2) (by linarith)
      have b := ih ((x+y)/2) y (by linarith)
      push_cast
      rcases le_total (A x) (A y) with l|l
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr l)).trans
          (by positivity)
      linarith only [a,b,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr l)]
  intro x y h
  by_contra! bad
  obtain ⟨n, hn⟩ := exists_nat_gt ((y-x)^2/2/(A x-A y))
  have lt := (div_lt_iff₀ (sub_pos.mpr bad)).mp hn
  linarith only [lt, refine n x y h, bad]

/-- A nondecreasing remainder cannot dominate Y f on the entire
line when Y is negative and f is an increasing bijection. -/
theorem no_strip (A f : ℝ → ℝ) (onto : Function.Surjective f)
    (inc : Monotone f) (Y : ℝ) (neg : Y < 0)
    (lower : ∀ x, Y*f x ≤ A x) (order : Monotone A) : False := by
  obtain ⟨x, hx⟩ := onto ((A 0+1)/Y)
  let z := min x 0
  have l : Y*f x ≤ Y*f z :=
    mul_le_mul_of_nonpos_left (inc (min_le_left x 0)) neg.le
  rw [hx, mul_div_cancel₀ _ neg.ne] at l
  linarith only [l, lower z, order (show z ≤ 0 from min_le_right x 0)]

#print axioms sample_sign
#print axioms tangent
#print axioms monotone
#print axioms no_strip

end OrourkeSofa.QuadraticLimit
