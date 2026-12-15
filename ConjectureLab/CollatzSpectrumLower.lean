module

public import ConjectureLab.CollatzSpectrumUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Each occupied row forces its own power of the binary depth
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


def cost (j : ℕ) := 2^j*j.factorial*(2*3^(j-1))

theorem fibre_lower (a : w ∈ row n B j) (l : 8*j ≤ k) :
    (k+1)^j ≤ cost j*Census.size k j w := by
  rcases Nat.eq_zero_or_pos j with rfl|p
  · rw [Census.zero_odd,cost]
    simp
  let b := k-(3*j-2)
  have h : k+1 ≤ 2*(b+1-j) := by unfold b; omega
  have v := (Census.binomial p ((mem_row.mp a).2.2 p) k).1
  have q := Nat.pow_sub_le_descFactorial b j
  rw [Nat.descFactorial_eq_factorial_mul_choose] at q
  rw [cost,mul_assoc _ (2*3^(j-1)),mul_assoc]
  exact (Nat.pow_le_pow_left h j).trans (by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (q.trans (Nat.mul_le_mul_left _ v)))

theorem row_lower (a : w ∈ row n B j) :
    ∀ᶠ k in atTop, (k+1)^j ≤ cost j*count n B k := by
  filter_upwards [row_fibre a,eventually_ge_atTop (8*j)] with k v l
  exact (fibre_lower a l).trans (Nat.mul_le_mul_left _ (card_le_card (v k)))

theorem dominates (a : w ∈ row n B j) (e : D < j) (C : ℕ) :
    ∀ᶠ k in atTop, C*(k+1)^D < count n B k := by
  filter_upwards [row_lower a,eventually_ge_atTop (cost j*C)] with k h l
  apply Nat.lt_of_mul_lt_mul_left (a := cost j)
  rw [← mul_assoc]
  calc
    _ < (k+1)*(k+1)^D := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (k+1)^(D+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) e
    _ ≤ _ := h

theorem order_iff : OrderAtMost (count n B) D ↔ Bound n B D := by
  refine ⟨?_,Bound.order⟩
  rintro ⟨C,f⟩ j w a
  by_contra! e
  obtain ⟨k,h⟩ := (dominates a e C).exists
  exact h.not_ge (f k)

theorem polynomial_iff (pn : 0 < n) :
    (∃ D, OrderAtMost (count n B) D) ↔ Below n B := by
  simp only [order_iff,below_iff pn]

end
end ConjectureLab.Collatz.Spectrum
