module

public import ConjectureLab.CollatzPalindromeSignature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crossing the ternary place boundary on an extended orbit
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

variable {a b A : ℕ} {δ : ℝ}

/-- The terminal phase is small on a long leading 100...0. -/
theorem low_phase (p : 0 < x) (h : x / 3^b = 3^a) :
    phaseOf x ≤ 1/(3:ℝ)^a := by
  have l := (Nat.le_div_iff_mul_le (by positivity : 0 < 3^b)).mp h.ge
  rw [← pow_add] at l
  have u := Nat.lt_div_mul_add (a:=x) (by positivity : 0 < 3^b)
  rw [h,← pow_add] at u
  have v : (x:ℝ) < 3^(a+b)+3^b := by exact_mod_cast u
  have c : (3:ℝ)^(a+b) ≤ 3^Nat.log 3 x := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 3)
      ((Nat.le_log_iff_pow_le (by decide) p.ne').mpr l))
  have d := log_le_log (by positivity) c
  rw [log_pow (n:=Nat.log 3 x)] at d
  have e := log_le_sub_one_of_pos (by positivity : (0:ℝ) < x/3^(a+b))
  rw [log_div (by positivity) (by positivity)] at e
  have r : (x:ℝ)/3^(a+b) < 1+1/(3:ℝ)^a := by
    rw [div_lt_iff₀ (by positivity)]
    convert v using 1
    rw [pow_add]
    field_simp
  unfold phaseOf
  linarith only [d,e,r]

/-- Repeated leading twos put the initial phase near log 3. -/
theorem high_phase (p : 0 < x) (l : 0 < A) (g : A+1 = 3^a) (h : x / 3^b = A) :
    log 3 - phaseOf x ≤ 1/(A:ℝ) := by
  have v := (Nat.le_div_iff_mul_le (by positivity : 0 < 3^b)).mp h.ge
  have u := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^b)).mp (Nat.lt_succ_of_le h.le)
  rw [Nat.succ_eq_add_one,g,← pow_add] at u
  have c : (3:ℝ)^(Nat.log 3 x+1) ≤ 3^(a+b) := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 3)
      (Nat.log_lt_of_lt_pow p.ne' u))
  have d := log_le_log (by positivity) c
  rw [log_pow (n:=Nat.log 3 x+1),Nat.cast_add,Nat.cast_one] at d
  have e := log_le_sub_one_of_pos (by positivity : (0:ℝ) < 3^(a+b)/x)
  rw [log_div (by positivity) (by positivity)] at e
  have w : (A:ℝ)+1 = 3^a := by exact_mod_cast g
  have r : (3:ℝ)^(a+b)/x ≤ 1+1/(A:ℝ) := by
    rw [div_le_iff₀ (by positivity),pow_add,← w]
    calc
      _ = (1+1/(A:ℝ))*(A*3^b) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast v) (by positivity)
  unfold phaseOf
  linarith only [d,e,r]

theorem power_gap (p : 0 < δ) :
    ∃ a A : ℕ, 0 < A ∧ A+1 = 3^a ∧ 1/(A:ℝ)+1/(3:ℝ)^a < δ := by
  obtain ⟨a,h⟩ := pow_unbounded_of_one_lt (2/δ+1) (by norm_num : (1:ℝ)<3)
  have l : 1 < (3:ℕ)^a := by
    exact_mod_cast (show (1:ℝ) < 3^a by linarith only [h,show 0 < 2/δ by positivity])
  let A := 3^a-1
  have q : 0 < A := by unfold A; omega
  have r : A+1 = 3^a := by unfold A; omega
  have s : (A:ℝ)+1 = 3^a := by exact_mod_cast r
  refine ⟨a,A,q,r,?_⟩
  have u : 2/(A:ℝ) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ p).mp (show 2/δ < A by linarith only [s,h])]
  apply lt_of_le_of_lt _ u
  rw [show (2:ℝ) = 1+1 by norm_num,add_div]
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
    (show (A:ℝ) ≤ 3^a by linarith only [s]))

end
end ConjectureLab.Collatz.Palindrome
