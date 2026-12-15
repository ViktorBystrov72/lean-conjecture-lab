import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Checks for the two-scale inequalities in SLAB_GROWTH.md.
-/

namespace OrourkeSofa.SlabGrowth

theorem offsets {X x E Z : ℝ} (he : 0 < E)
    (middle : x^2/2 - 2*E^2 ≤ Z + x*X)
    (left : Z + (x-E)*X ≤ (x-E)^2/2 + E^2)
    (right : Z + (x+E)*X ≤ (x+E)^2/2 + E^2) :
    |X-x| ≤ 4*E := by
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ he
    nlinarith only [left, middle, sq_nonneg E]
  · apply le_of_mul_le_mul_left _ he
    nlinarith only [right, middle, sq_nonneg E]

theorem exterior {X x T M : ℝ} (hT : 0 < T) (small : 2*|X| ≤ T)
    (big : 2*T ≤ |x|) (gap : 2*M < T^2) :
    X^2/2-X*X+M < x^2/2-x*X-M := by
  have a : 3*T/2 ≤ |x-X| := by
    have b := abs_sub_abs_le_abs_sub x X
    linarith
  have b := mul_self_le_mul_self (show 0 ≤ 3*T/2 by positivity) a
  rw [← sq, ← sq, sq_abs] at b
  nlinarith only [b, gap, sq_pos_of_pos hT]

theorem lossPowers (b t m : ℝ) :
    (1+b)*3/2 - 2 + (1+1+b-t) = (3+5*b)/2 - t ∧
    (1+b)*3/2 - 2 + (1+t*m)/2 = (3*b+t*m)/2 := by
  constructor <;> ring

theorem triangle {l s a b H : ℝ} (hl : 0 ≤ l) (ha : |a| = H)
    (hb : |s*b| ≤ l*H/2) : l*H/2 ≤ |l*a-s*b| := by
  have u := abs_sub_abs_le_abs_sub (l*a) (s*b)
  rw [abs_mul l a, abs_of_nonneg hl, ha] at u
  linarith

theorem projected {l H B I : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (a : l*H/16 ≤ B) (cauchy : B^2 ≤ 2*l*I) : l*H^2 ≤ 512*I := by
  have u := mul_self_le_mul_self (show 0 ≤ l*H/16 by positivity) a
  apply le_of_mul_le_mul_left _ hl
  nlinarith only [u, cauchy]

theorem upperRate {a m : ℝ} (k : 0 < m) (cap : m ≤ (1+5*a)/2)
    (rates : ∀ t : ℝ, 1 < t →
       m ≤ max ((3+5*a)/2-t) ((3*a+t*m)/2)) :
    2*m^2+(1-5*a)*m-6*a ≤ 0 := by
  let t₀ := (3+5*a)/2 - m
  have h : 1 ≤ t₀ := by unfold t₀; linarith
  by_contra! bad
  let e := 2*m^2+(1-5*a)*m-6*a
  have he : 0 < e := bad
  have u : 1 < t₀ + e/(4*m) := by
    have := div_pos he (show 0 < 4*m by positivity)
    linarith
  rcases le_max_iff.mp (rates _ u) with u|u
  · have := div_pos he (show 0 < 4*m by positivity)
    unfold t₀ at u
    linarith
  · have z : e/(4*m)*m = e/4 := by
      linarith only [div_mul_cancel₀ e (show 4*m ≠ 0 by positivity)]
    unfold t₀ at u
    unfold e at z
    nlinarith only [u, bad, z]

theorem cutoff {a m : ℝ}
    (lo : 1+2*a ≤ (2-a)*m)
    (hi : 2*m^2+(1-5*a)*m-6*a ≤ 0) :
    4 ≤ 4*a^2+19*a := by
  by_contra! bad
  have small : a < 1/4 := by nlinarith [sq_nonneg a]
  have aa : 0 < (1-a)*(4-19*a-4*a^2) :=
    mul_pos (by linarith) (by linarith)
  have b : 0 < 2*((2-a)*m+1+2*a)+(1-5*a)*(2-a) := by
    nlinarith [sq_nonneg a]
  have c := mul_nonneg (sub_nonneg.mpr lo) b.le
  have d := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (2-a)) hi
  nlinarith only [aa, c, d]

theorem fifth {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/5) :
    4*a^2+19*a < 4 := by
  nlinarith [mul_self_le_mul_self ha hb]

#print axioms offsets
#print axioms exterior
#print axioms lossPowers
#print axioms triangle
#print axioms projected
#print axioms upperRate
#print axioms cutoff
#print axioms fifth

end OrourkeSofa.SlabGrowth
