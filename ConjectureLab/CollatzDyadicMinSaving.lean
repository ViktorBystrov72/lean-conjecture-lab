module

public import ConjectureLab.CollatzDyadicMinPrices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A power saving in every translated binary interval
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

theorem ternary_term (p : 0 < j) :
    ((units (20*j)).card : ℝ) ≤ 3/5 * 2^(32*j) := by
  have e : (3:ℝ) * (units (20*j)).card = 2*3^(20*j) := by
    obtain ⟨l,h⟩ := Nat.exists_eq_succ_of_ne_zero (show 20*j ≠ 0 by omega)
    rw [h,Census.unit_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,pow_succ]
    ring
  have q : (3:ℝ)^(20*j) ≤ 9/10 * 2^(32*j) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [pow_mul,pow_mul,pow_succ' _ i,pow_succ' _ i,← mul_assoc]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) _)
      (by positivity) (by positivity)
  linarith only [e,q]

theorem binary_term (e : k+1 = 33*j) :
    (5/2:ℝ)^k * (2/3)^(20*j) ≤ 2/5 * 2^(32*j) := by
  have h : ((5/2:ℝ)^33 * (2/3)^20)^j ≤ ((2:ℝ)^32)^j :=
    pow_le_pow_left₀ (by positivity) (by norm_num) _
  rw [mul_pow,← pow_mul,← pow_mul,← e,pow_succ] at h
  rw [pow_mul (2:ℝ)]
  linarith only [h]

theorem interval (p : 0 < j) (m : ℕ) :
    (window (20*j) m (2^(33*j))).card ≤ 2^(32*j) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show 33*j ≠ 0 by omega)
  have a := price_window (by omega : 0 < 20*j) m k
  rw [e]
  have b : ((window (20*j) m (2^(k+1))).card : ℝ) ≤ 2^(32*j) := by
    linarith only [a,binary_term e.symm,ternary_term p]
  exact_mod_cast b

/-- The same bound holds for odd inputs with no drop at any depth. -/
theorem permanent (p : 0 < j) (m : ℕ) :
    ((Ico m (m+2^(33*j))).filter fun x => ¬2 ∣ x ∧ Bottom x).card ≤ 2^(32*j) := by
  refine le_trans (card_le_card ?_) (interval p m)
  intro x a
  obtain ⟨b,c,f⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨b,c,bottom_no_drop.mp f _⟩

end
end ConjectureLab.Collatz.DyadicMin
