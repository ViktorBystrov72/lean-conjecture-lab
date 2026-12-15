module

public import ConjectureLab.CollatzSpectrumAbundance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial upper bounds from a cutoff on the occupied rows
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


def OrderAtMost (f : ℕ → ℕ) (D : ℕ) : Prop :=
  ∃ C : ℕ, ∀ k, f k ≤ C*(k+1)^D

theorem fibre_upper (a : w ∈ row n B j) (l : j ≤ D) (k : ℕ) :
    Census.size k j w ≤ (3*D+1)^D*(k+1)^D := by
  rw [← mul_pow]
  have g : 0 < (3*D+1)*(k+1) := by positivity
  rcases Nat.eq_zero_or_pos j with rfl|p
  · rw [Census.zero_odd]
    exact Nat.pow_pos g
  have v := (Census.binomial p ((mem_row.mp a).2.2 p) k).2
  calc
    _ ≤ _ := Nat.le_mul_of_pos_left _ (show 0 < 2*3^(j-1) by positivity)
    _ ≤ _ := v
    _ ≤ _ := Nat.choose_le_pow _ _
    _ ≤ ((3*D+1)*(k+1))^j := Nat.pow_le_pow_left (by
      have : k+3*j ≤ (3*D+1)*(k+1) := by nlinarith
      omega) _
    _ ≤ _ := Nat.pow_le_pow_right g l

theorem Bound.upper (h : Bound n B D) (k : ℕ) :
    (pool n B k).card ≤ (targets n B D).card*(3*D+1)^D*(k+1)^D := by
  let f := fun a : Σ _ : ℕ, ℕ => Census.size k a.1 a.2
  have v := sum_le_card_nsmul (targets n B D) f ((3*D+1)^D*(k+1)^D) (by
    rintro ⟨j,w⟩ a
    obtain ⟨l,r⟩ := mem_targets.mp a
    exact fibre_upper r l _)
  rw [h.census,mul_assoc]
  rw [targets,sum_sigma,smul_eq_mul] at v
  exact v

theorem Bound.order (h : Bound n B D) : OrderAtMost (count n B) D :=
  ⟨_,fun k => (card_le_card (checked_sub n B k k)).trans (h.upper k)⟩

end
end ConjectureLab.Collatz.Spectrum
