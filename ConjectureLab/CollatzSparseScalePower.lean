module

public import ConjectureLab.CollatzSparseScaleChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The ninth-power bounds in both directions

The inverse form has a logarithmic loss measured at the observed
quantity U. It has no logarithm of the unknown number of pairs.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

open Finset HeightIncrements

noncomputable section

variable {k x n t p r d u y : ℕ} {U : ℝ}

theorem Allowance.inverse_ninth (f : Allowance polynomialScales k U) (one : 1 ≤ U) :
    max (U-17) 0 ^ 9 ≤ 2^107 * (1+2*bits U) * (k:ℝ)^8 := by
  have non := bits_nonneg one
  have pos := zero_lt_one.trans_le one
  rcases le_or_gt (k:ℝ) (U^2) with low|high
  · have l : (Nat.log 2 k:ℝ) ≤ 2*bits U := by
      rcases Nat.eq_zero_or_pos k with rfl|pk
      · simp only [Nat.log_zero_right,Nat.cast_zero]
        positivity
      have a : (2:ℝ)^Nat.log 2 k ≤ k := by exact_mod_cast Nat.pow_log_le_self 2 pk.ne'
      have h := bits_mono (by positivity) (a.trans low)
      rw [bits_two,bits_pow,Nat.cast_ofNat] at h
      exact h
    exact f.ninth.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right l _) (by positivity)) (by positivity))
  calc
    _ ≤ U^9 := pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only) pos.le) _
    _ ≤ U^(2*8) := pow_le_pow_right₀ one (by decide)
    _ ≤ (k:ℝ)^8 := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) high.le _
    _ ≤ _ := le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith only [non]))

theorem Allowance.complexity (f : Allowance polynomialScales k U) (le : 34 ≤ U) :
    U^9 ≤ 2^118 * bits U * (k:ℝ)^8 := by
  have one : 1 ≤ U := by linarith only [le]
  have l := bits_mono (by positivity : (0:ℝ) < 2^1)
    (show (2:ℝ)^1 ≤ U by linarith only [le])
  rw [bits_two,Nat.cast_one] at l
  have c : (1+2*bits U) ≤ 4*bits U := by linarith only [l]
  have a : U ≤ 2 * max (U-17) 0 := by linarith only [le,le_max_left (U-17) (0:ℝ)]
  have b := f.inverse_ninth one
  calc
    _ ≤ (2 * max (U-17) 0)^9 := pow_le_pow_left₀ (zero_le_one.trans one) a _
    _ = 2^9 * max (U-17) 0 ^ 9 := by rw [mul_pow]
    _ ≤ 2^9 * (2^107 * (4*bits U) * (k:ℝ)^8) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact b.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left c (by positivity)) (by positivity))
    _ = _ := by ring

theorem Allowance.transfer (f : Allowance polynomialScales k U) {v : ℝ}
    (lo : 68 ≤ v) (le : v ≤ 2*U) :
    v^9 ≤ 2^127 * bits v * (k:ℝ)^8 := by
  have g : Allowance polynomialScales k (v/2) := fun m pm =>
    le_trans (by linarith only [le]) (f m pm)
  have b := g.complexity (by linarith only [lo])
  have u := bits_mono (show 0 < v/2 by linarith only [lo])
    (show v/2 ≤ v by linarith only [lo])
  calc
    _ = 2^9 * (v/2)^9 := by ring
    _ ≤ 2^9 * (2^118 * bits v * (k:ℝ)^8) :=
      mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left u (by positivity)) (by positivity))) (by positivity)
    _ = _ := by ring

theorem prefix_large (px : 0 < x) (pt : 0 < t)
    (large : 2*bits (h x) ≤ bits t) : bits t ≤ 2*forward x t := by
  have den := zero_lt_one.trans_le (one_le_h px)
  have a : (t:ℝ) ≤ (1+(t:ℝ)/h x)*h x := by
    rw [add_mul,div_mul_cancel₀ _ den.ne']
    linarith only [den]
  have b := bits_mono (by positivity) a
  rw [bits_product (by positivity) den] at b
  unfold forward
  linarith only [b,large]

theorem return_large (pp : 0 < p) (large : 2*bits (5+16*bits p) ≤ bits p) :
    bits p ≤ 2*returning p := by
  have nn := bits_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pp)
  have den : 0 < 5+16*bits p := by positivity
  have a : (p:ℝ) ≤ (1+(p:ℝ)/(5+16*bits p))*(5+16*bits p) := by
    rw [add_mul,div_mul_cancel₀ _ den.ne']
    linarith only [den]
  have b := bits_mono (by positivity) a
  rw [bits_product (by positivity) den] at b
  unfold returning
  linarith only [b,large]

theorem return_large_of_bits (pp : 0 < p) (large : 68 ≤ bits p) :
    bits p ≤ 2*returning p := by
  apply return_large pp
  have near : (2:ℝ)^6 ≤ bits p := by linarith only [large]
  obtain ⟨j,jl,low,hi⟩ := dyadic_index near
  have cap : 5+16*bits p ≤ 2^(j+6) := by
    rw [pow_succ] at hi
    rw [pow_add]
    linarith only [hi,large]
  have idx : 2*(j+6) ≤ 2^j := by
    clear cap low hi
    induction j, jl using Nat.le_induction with
    | base => norm_num
    | succ j jl ih =>
      rw [pow_succ]
      omega
  have lo := bits_mono (show 0 < 5+16*bits p by linarith only [large]) cap
  rw [bits_two,Nat.cast_add,Nat.cast_ofNat] at lo
  have n : 2*((j:ℝ)+6) ≤ 2^j := by exact_mod_cast idx
  linarith only [lo,n,low]

theorem exponent_ninth (k : ℕ) :
    (exponent k - 17)^9 ≤ 2^107 * (1+Nat.log 2 k) * k^8 := by
  have h : exponent k ≤ 17 + charge k := min_le_right _ _
  exact (Nat.pow_le_pow_left (by omega : exponent k - 17 ≤ charge k) 9).trans (charge_ninth k)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale
