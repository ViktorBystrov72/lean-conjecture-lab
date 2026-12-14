module

public import ConjectureLab.CollatzRoundShadow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Telescoping the offset itself on a short terminal segment
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

variable {x t : ℕ}

def relative (t x : ℕ) := 16384 * offset t x / x

theorem relative_nonneg (t x : ℕ) : 0 ≤ relative t x :=
  div_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num : (0:ℝ) ≤ 2)
    (offset_floor _ _))) (by positivity)

theorem scaled_debit (t : ℕ) (p : 16384 ≤ x) :
    16382 * debit t x ≤ 16384 * fee t x / x := by
  have z : (16384:ℝ) ≤ x := by exact_mod_cast p
  have f := fee_nonneg t x
  rw [debit,← mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left z f]

theorem relative_step (t : ℕ) (p : 16384 ≤ x) :
    16382 * debit t x + relative t (shortcut x) ≤ relative (t+1) x + 1/3 := by
  apply (add_le_add_left (scaled_debit t p) _).trans
  have z : (16384:ℝ) ≤ x := by exact_mod_cast p
  have h : (0:ℝ) < x := by linarith only [z]
  rw [relative,relative,offset,fee,pull,lost]
  by_cases e : x%2=0
  · have a : (shortcut x : ℝ) = x/2 := by
      rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
      exact_mod_cast (show shortcut x*2=x by rw [shortcut,ite_eq_left e]; omega)
    rw [ite_eq_left e,ite_eq_left e]
    generalize offset t (shortcut x) = r
    rw [a]
    field_simp
    linarith
  have a : (shortcut x : ℝ) = (3*x+1)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast (show shortcut x*2=3*x+1 by rw [shortcut,ite_eq_right e]; omega)
  rw [ite_eq_right e,ite_eq_right e]
  have f := offset_floor t (shortcut x)
  generalize offset t (shortcut x) = r at *
  have b : 16384*r/(shortcut x) ≤ 16384*r/(3*x/2) := by
    rw [a]
    apply div_le_div_of_nonneg_left (by linarith only [f]) (by positivity)
    linarith
  apply (add_le_add_right b _).trans
  have w := balance r
  rw [show back r=(2*r-1)/3+charge r by linarith only [w]]
  field_simp
  linarith only [z]

theorem bill_cap (h : ∀ i < t, 16384 ≤ orbit shortcut i x) :
    16382 * bill t x ≤ min (relative t x) 2 + t/3 := by
  induction t generalizing x with
  | zero =>
    simp only [bill,range_zero,sum_empty,mul_zero,Nat.cast_zero,zero_div,add_zero]
    exact le_min (relative_nonneg _ _) (by norm_num)
  | succ t ih =>
    have p : 16384 ≤ x := h 0 (by omega)
    have u := ih (x:=shortcut x) (fun i l => h (i+1) (by omega))
    have a := relative_step t p
    have b := min_le_left (relative t (shortcut x)) 2
    have c := min_le_right (relative t (shortcut x)) 2
    rw [bill_step,Nat.cast_succ,← min_add_add_right]
    apply le_min (by linarith only [a,b,u])
    rcases (fee_nonneg t x).eq_or_lt with f|f
    · rw [debit,← f,zero_div,add_zero]
      linarith only [u,c]
    have e : relative (t+1) x ≤ 2 := by
      have z : (16384:ℝ) ≤ x := by exact_mod_cast p
      rw [relative,positive_charge f,div_le_iff₀ (by linarith)]
      linarith
    linarith only [u,a,b,e]

end
end ConjectureLab.Collatz.Rounding
