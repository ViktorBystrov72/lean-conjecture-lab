module

public import ConjectureLab.CollatzSpectrumNewton
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit differences of the full-stride increment
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open Census

/-- Repeated forward differences for the nonnegative Newton expansion. -/
def diff (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, k => f k
  | i+1, k => diff f i (k+1) - diff f i k

def basis (b i k : ℕ) := if i ≤ b then k.choose (b-i) else 0

theorem basis_step (b i k : ℕ) :
    basis b i (k+1) = basis b i k + basis b (i+1) k := by
  rcases lt_trichotomy b i with a|rfl|a
  · simp [basis,show ¬i ≤ b by omega,show ¬i+1 ≤ b by omega]
  · simp [basis]
  rw [basis,basis,basis,ite_eq_left a.le,ite_eq_left a.le,ite_eq_left (show i+1 ≤ b from a),
    show b-i=b-(i+1)+1 by omega,Nat.choose_succ_succ,add_comm]

def term (h j w i k : ℕ) :=
  ∑ b ∈ range j, size h (j-b) w / 3^b * basis b i k

theorem term_step (h j w i k : ℕ) :
    term h j w i (k+1) = term h j w i k + term h j w (i+1) k := by
  simp only [term,basis_step,mul_add,sum_add_distrib]

theorem differences (n B D i k : ℕ) :
    diff (increment n B D) i k =
      ∑ j ∈ range (D+1), ∑ w ∈ row n B j, term (period (D-1)) j w i k := by
  induction i generalizing k with
  | zero => simp [diff,increment,change,term,basis]
  | succ i ih =>
    rw [diff,ih,ih]
    simp only [term_step,sum_add_distrib,Nat.add_sub_cancel_left]

theorem smaller (l : j ≤ i) (h w k : ℕ) : term h j w i k = 0 := by
  apply sum_eq_zero
  intro b v
  have := mem_range.mp v
  simp only [basis,ite_eq_right (show ¬i ≤ b by omega),mul_zero]

theorem last (u : ¬3 ∣ w) (i k : ℕ) :
    term (period i) (i+1) w i k = 1 := by
  rw [term,sum_range_succ]
  have e : (∑ b ∈ range i, size (period i) (i+1-b) w / 3^b * basis b i k) = 0 := by
    apply sum_eq_zero
    intro b v
    simp only [basis,ite_eq_right (not_le.mpr (mem_range.mp v)),mul_zero]
  rw [e,zero_add,show i+1-i=1 by omega,period,one_even u,Nat.div_self (by positivity)]
  simp [basis]

end
end ConjectureLab.Collatz.Spectrum
