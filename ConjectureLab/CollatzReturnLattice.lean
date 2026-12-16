module

public import ConjectureLab.CollatzReturnCost
public import ConjectureLab.LogTwoThreeDigits
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neighbouring rational bounds for a near return

In the basis L, R below, the determinant is a unit. Any positive segment
with sufficiently close endpoints has strictly positive coordinates.
Unlike a continued fraction search, the proof needs just the two vectors.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Real Periods LogTwoThree.Digits

variable {x y t d k H r : ℕ}

private theorem log_window :
    2106776528227830709928956833162496941 * log 2 ≤ 2^120 * log 3 ∧
    2^120 * log 3 ≤ 2106776528227830709928956833162496943 * log 2 := by
  have h := enclosure 120
  rw [show binary 120 = 2106776528227830709928956833162496941 by decide +kernel] at h
  norm_num at h ⊢
  exact h

private theorem log_precision : 0.693147180559 < log 2 ∧ log 2 < 0.693147180561 := by
  have z := abs_log_sub_add_sum_range_le (x := 1 / 2) (by norm_num) 44
  rw [show 1 - (1:ℝ) / 2 = 2⁻¹ by norm_num,log_inv] at z
  norm_num [Finset.sum_range_succ] at z
  constructor <;> linarith only [(abs_le.mp z).1,(abs_le.mp z).2]

/-- Enclosures include the cost of the omitted tail in the logarithms. -/
theorem basis_cost :
    (-10890332519:ℝ) < 2^71 * gap 103768467013 65470613321 ∧
    2^71 * gap 103768467013 65470613321 < -10890332518 ∧
    23902553858 < 2^71 * gap 10439860591 6586818670 ∧
    2^71 * gap 10439860591 6586818670 < 23902553859 := by
  unfold gap
  push_cast
  obtain ⟨a,b⟩ := log_window
  obtain ⟨l,u⟩ := log_precision
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,l,u]

/-- Two positive coordinates are forced by the signs of the two forms.
The error allowance is asymmetric because only odd operations have a
positive additive correction. -/
theorem cone (a : -(r:ℝ) ≤ H*gap t d) (b : H*gap t d ≤ r+(d:ℝ)/3)
    (pos : 0 < t+d)
    (L : H*gap 103768467013 65470613321 < -(r:ℝ))
    (R : (r:ℝ) + 6586818670/3 < H*gap 10439860591 6586818670) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
      t = 103768467013*i + 10439860591*j ∧ d = 65470613321*i + 6586818670*j := by
  let u : ℤ := 10439860591*(d:ℤ) - 6586818670*t
  let v : ℤ := 65470613321*(t:ℤ) - 103768467013*d
  have et : (t:ℤ) = 103768467013*u + 10439860591*v := by unfold u v; ring
  have ed : (d:ℤ) = 65470613321*u + 6586818670*v := by unfold u v; ring
  have g : (H:ℝ)*gap t d = u*(H*gap 103768467013 65470613321) +
      v*(H*gap 10439860591 6586818670) := by
    unfold gap u v
    push_cast
    ring
  have f : (d:ℝ) = 65470613321*u + 6586818670*v := by exact_mod_cast ed
  have pr : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have hu : 0 < u := by
    by_contra! h
    have e : (u:ℝ) ≤ 0 := by exact_mod_cast h
    have w : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
    have n := mul_nonneg_of_nonpos_of_nonpos e
      (show (H:ℝ)*gap 103768467013 65470613321 - 65470613321/3 ≤ 0 by linarith only [L,pr])
    have m := mul_le_mul_of_nonneg_right w
      (show 0 ≤ (H:ℝ)*gap 10439860591 6586818670 - 6586818670/3 by linarith only [R,pr])
    linarith only [f,g,n,m,R,b]
  have hv : 0 < v := by
    by_contra! h
    have e : (v:ℝ) ≤ 0 := by exact_mod_cast h
    have w : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
    have n := mul_nonpos_of_nonpos_of_nonneg e
      (show 0 ≤ (H:ℝ)*gap 10439860591 6586818670 by linarith only [R,pr])
    have m := mul_le_mul_of_nonpos_right w
      (show (H:ℝ)*gap 103768467013 65470613321 ≤ 0 by linarith only [L,pr])
    linarith only [g,n,m,L,a]
  exact ⟨u.toNat,v.toNat,by omega,by omega,by omega,by omega⟩

theorem High.coordinates (h : High (2^71) x k) (n : 0 < k) (c : counts k x = (t,d))
    (l : orbit step k x ≤ x+10890332518) (b : x ≤ orbit step k x+10890332518) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
      t = 103768467013*i + 10439860591*j ∧ d = 65470613321*i + 6586818670*j := by
  have s := h.strip (by decide) c l b
  refine cone s.1 s.2 (by rwa [← duration c]) ?_ ?_
  · push_cast
    linarith only [basis_cost.2.1]
  push_cast
  linarith only [basis_cost.2.2.1]

theorem High.separation (h : High (2^71) x k) (n : 0 < k) (a : k < 186265759595) :
    x+10890332518 < orbit step k x ∨ orbit step k x+10890332518 < x := by
  by_contra! e
  obtain ⟨t,d,c⟩ : ∃ t d, counts k x = (t,d) := ⟨_,_,rfl⟩
  obtain ⟨i,j,pi,pj,s,u⟩ := h.coordinates n c e.1 e.2
  have := duration c
  omega

end ConjectureLab.Collatz.Returns
