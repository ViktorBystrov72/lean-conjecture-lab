module

public import ConjectureLab.CollatzMixedGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A period error for arbitrary intervals

The sum of a nonnegative periodic function on an interval differs
from the expected value by at most one full period of mass. The
normalization here includes the zeros at multiples of three.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

variable {f g : ℕ → ℝ}

def onUnits (f : ℕ → ℝ) (y : ℕ) := if 3 ∣ y then 0 else f y

def window (b m : ℕ) (f : ℕ → ℝ) : ℝ := ∑ j ∈ range m, onUnits f (b+j)

theorem window_sub (b m : ℕ) (f g : ℕ → ℝ) :
    window b m (fun y => f y - g y) = window b m f - window b m g := by
  rw [window,window,window,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold onUnits
  split <;> simp

theorem window_mono (b m : ℕ) (h : ∀ y, ¬3 ∣ y → f y ≤ g y) :
    window b m f ≤ window b m g := by
  refine sum_le_sum fun j _ => ?_
  unfold onUnits
  split
  · exact le_rfl
  · exact h _ (by assumption)

theorem Reads.periodic (pi : 0 < i) (h : Reads i f) (y : ℕ) :
    onUnits f (y+3^i) = onUnits f y := by
  have v := dvd_pow_self 3 pi.ne'
  by_cases u : 3 ∣ y
  · simp only [onUnits,ite_eq_left u,ite_eq_left (dvd_add u v)]
  have r : ¬3 ∣ y+3^i := by omega
  rw [onUnits,onUnits,ite_eq_right r,ite_eq_right u]
  exact h _ _ r u (Nat.add_mod_right _ _)

theorem Reads.full (pi : 0 < i) (h : Reads i f) (b : ℕ) :
    window b (3^i) f = 3^i * expect i f := by
  have u : (∑ x ∈ range (3^i), onUnits f x) = ∑ y ∈ units i, f y := by
    simp only [units,sum_filter,ite_not,onUnits]
  have a := sum_range_add (onUnits f) b (3^i)
  have c := sum_range_add (onUnits f) (3^i) b
  simp_rw [Nat.add_comm (3^i),h.periodic pi] at c
  rw [window,expect,mul_div_cancel₀ _ (by positivity),← u]
  linarith only [a,c]

theorem Reads.discrepancy (pi : 0 < i) (h : Reads i f) (hf : ∀ y, 0 ≤ f y) (b m : ℕ) :
    |window b m f - m*expect i f| ≤ 3^i * expect i f := by
  have hp (y) : 0 ≤ onUnits f y := by unfold onUnits; split; exact le_rfl; exact hf y
  have p := expect_nonneg i hf
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m (3^i) with l|l
    · have z : 0 ≤ window b m f := sum_nonneg fun _ _ => hp _
      have upper : window b m f ≤ window b (3^i) f :=
        sum_le_sum_of_subset_of_nonneg (range_mono l.le) (fun _ _ _ => hp _)
      rw [h.full pi] at upper
      have le : (m:ℝ) ≤ 3^i := by exact_mod_cast l.le
      rw [abs_le]
      constructor <;> linarith only [z,upper,mul_le_mul_of_nonneg_right le p,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) m) p]
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le l
    have sub := ih r (by have : 0 < 3^i := Nat.pow_pos (by decide); omega)
    have a : window b m f = window b (3^i) f + window b r f := by
      rw [e,window,window,window,sum_range_add]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [show b+(3^i+j) = b+j+3^i by omega,h.periodic pi]
    rw [a,h.full pi,e,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,
      show 3^i*expect i f + window b r f - ((3:ℝ)^i+r)*expect i f =
        window b r f - r*expect i f by ring]
    exact sub

end
end MixedSlopes
end ConjectureLab.Collatz
