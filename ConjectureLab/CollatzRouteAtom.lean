module

public import ConjectureLab.CollatzRouteBinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anti-concentration at the scale of the readout
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

theorem readout_upper (H : ℕ) : 2^readout H ≤ 16*(H+1) := by
  by_cases z : H = 0
  · subst H; decide
  rw [readout,pow_add]
  have := Nat.log2_self_le z
  omega

theorem atom_scale (l : h < 164*(n+1)) (k : ℕ) :
    (n.choose k:ℝ) / 2^n ≤ 256*(3/4:ℝ)^readout h := by
  have r : ((4/3:ℝ)^readout h)^2 ≤ 16*164*(n+1:ℝ) := by
    rw [← pow_mul,mul_comm,pow_mul]
    apply (pow_le_pow_left₀ (by norm_num) (by norm_num : (4/3:ℝ)^2 ≤ 2) _).trans
    exact_mod_cast (readout_upper h).trans (by omega : 16*(h+1) ≤ 16*164*(n+1))
  have s : ((n:ℝ)+1)*(n.choose k:ℝ)^2 ≤ 8*((2:ℝ)^n)^2 := by exact_mod_cast atom n k
  rw [show (3/4:ℝ) = (4/3)⁻¹ by norm_num,inv_pow,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have a := mul_le_mul_of_nonneg_left r (sq_nonneg (n.choose k:ℝ))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  linarith only [a,s,sq_nonneg ((2:ℝ)^n)]

theorem width_atom (n h i : ℕ) (q : i < 164) :
    (𝔼 w ∈ flips n, if width w + i = h then (1:ℝ) else 0) ≤ 256*(3/4:ℝ)^readout h := by
  by_cases l : h < 164*(n+1)
  · let k := (h-i-162*n)/2
    apply le_trans _ (atom_scale l k)
    rw [expect_eq_sum_div_card,card_flips,Nat.cast_pow,Nat.cast_ofNat,← count_heads]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro w hw
    rw [width_eq,mem_flips.mp hw]
    split
    · rw [show heads w = k by unfold k; omega,ite_eq_left_iff.mpr (by simp)]
    split <;> norm_num
  rw [expect_eq_zero]
  · positivity
  intro w hw
  have := (width_bounds w).2
  rw [mem_flips.mp hw] at this
  simp only [show width w + i ≠ h by omega,↓reduceIte]

end
end ConjectureLab.Collatz.Route
