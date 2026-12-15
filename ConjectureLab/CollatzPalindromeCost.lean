module

public import ConjectureLab.CollatzPalindromeReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact arithmetic bounds on the least input of a minimal word
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

open ResidueBounds

theorem linear_log {A B : ℕ} (a : 0 < A) (b : 0 < B)
    (e : (3:ℝ)*m*(log A-log B) < t) :
    3*m*A < 3*m*B+t*A := by
  have h := one_sub_inv_le_log_of_pos (by positivity : (0:ℝ) < A/B)
  rw [inv_div,log_div (by positivity) (by positivity)] at h
  have u := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 3*m)) e
  have v := mul_lt_mul_of_pos_right u (by positivity : (0:ℝ) < A)
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ (by positivity)] at v
  exact_mod_cast (show (3:ℝ)*m*A < 3*m*B+t*A by linarith only [v])

theorem Minimal.cost (h : Minimal q x) (p : 0 < x) (b : Bottom q x i m) :
    (3:ℝ)*m*residue q < q := by
  have a := b.pos p
  have l : residue q < errorTerm q x := by
    linarith only [h.drift,(drift_bounds p q).2]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left l (by positivity)) (price a b.least)

/-- This integer bound is sharper than the uniform power bound at short lengths. -/
theorem Minimal.cap (h : Minimal q x) (p : 0 < x) (b : Bottom q x i m) :
    3*m*2^q < 3*m*3^rank q+q*2^q := by
  apply linear_log (by positivity) (by positivity)
  push_cast
  rw [log_pow,log_pow]
  exact h.cost p b

theorem Minimal.polynomial (h : Minimal q x) (p : 0 < x) (b : Bottom q x i m) :
    3*m < 16*q^16 ∧ (q < 2^2049 → (3*m)^2 < 256*q^5) := by
  have a : q-1+1 = q := by have := h.long; omega
  have v : ∀ j ≤ q-1, m ≤ orbit shortcut j x := fun j l => b.least j (by omega)
  exact ⟨a ▸ uniform_floor (b.pos p) v (h.narrow p),fun l =>
    a ▸ finite_floor (b.pos p) v (h.narrow p) (a ▸ l)⟩

end
end ConjectureLab.Collatz.Palindrome
