module

public import ConjectureLab.CollatzTritCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact integer interval for any prescribed leading-digit word
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

variable {b : ℕ}

/-- With leading ternary position b, the i-th binary truncation imposes
the half-open interval [weight, 3*weight) on the original start. -/
def weight (b x i : ℕ) := 3^(b-i+count i x)*2^i

theorem weight_zero (b x : ℕ) : weight b x 0 = 3^b := by simp [weight,count]

theorem weight_step (l : i < b) (x : ℕ) :
    3*weight b x (i+1) = 2*weight b x i * 3^bit (orbit shortcut i x) := by
  have e : count (i+1) x = count i x + bit (orbit shortcut i x) := by
    rw [count,sum_range_succ,count]
  rw [weight,e,weight,show b-i+count i x = b-(i+1)+count i x+1 by omega,
    ← Nat.add_assoc (b-(i+1)),pow_add _ _ (bit _),pow_succ,pow_succ]
  ring

theorem digit_cut (h : weight b x i ≤ y) (u : y < 3*weight b x i) :
    bit (orbit shortcut i y) = 1 ↔ 2*weight b x i ≤ y := by
  have r : 2^i ≤ y := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^(b-i+count i x))).trans h
  have e : place (y/2^i) = 3^(b-i+count i x) := by
    unfold place
    apply congrArg (fun a : ℕ => 3^a)
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact (Nat.le_div_iff_mul_le (by positivity)).mpr h
    rw [Nat.div_lt_iff_lt_mul (by positivity),pow_succ',mul_assoc]
    exact u
  rw [horizontal r,two_iff,e,Nat.le_div_iff_mul_le (by positivity),mul_assoc,weight]

theorem interval_word (l : n+1 ≤ b) (h : ∀ i ≤ n+1, weight b x i ≤ y ∧ y < 3*weight b x i) :
    Same n x y := by
  intro i hi
  obtain ⟨a,u⟩ := h i (by omega)
  obtain ⟨c,d⟩ := h (i+1) (by omega)
  have e := weight_step (by omega : i < b) x
  have f := digit_cut a u
  rcases bit_cases (orbit shortcut i x) with w|w
  · rw [w,pow_zero,mul_one] at e
    have v := bit_cases (orbit shortcut i y)
    omega
  rw [w,pow_one] at e
  exact w.trans (f.mpr (by omega)).symm

theorem word_interval (l : n+1 ≤ b) (a : 3^b ≤ y) (u : y < 3*3^b)
    (h : Same n x y) (i : ℕ) (hi : i ≤ n+1) :
    weight b x i ≤ y ∧ y < 3*weight b x i := by
  induction i with
  | zero => rw [weight_zero]; exact ⟨a,u⟩
  | succ i ih =>
    obtain ⟨v,w⟩ := ih (by omega)
    have f := digit_cut v w
    have e := weight_step (by omega : i < b) x
    rw [h i (by omega)] at e
    rcases bit_cases (orbit shortcut i y) with c|c
    · rw [c,pow_zero,mul_one] at e
      omega
    rw [c,pow_one] at e
    omega

theorem exact_interval (l : n+1 ≤ b) :
    (Same n x y ∧ 3^b ≤ y ∧ y < 3*3^b) ↔
      ∀ i ≤ n+1, weight b x i ≤ y ∧ y < 3*weight b x i := by
  refine ⟨fun ⟨h,a,u⟩ => word_interval l a u h,fun h => ⟨interval_word l h,?_⟩⟩
  simpa only [weight_zero] using h 0 (by omega)

end
end ConjectureLab.Collatz.LeadTrit
