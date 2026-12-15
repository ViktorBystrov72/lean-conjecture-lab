module

public import ConjectureLab.CollatzSpectrumThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many simultaneous partners at and above the height threshold
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


/-- The target contributes at least d extra halvings. They reduce
the budget of six binary steps per branching to five. -/
theorem abundant (pn : 0 < n) (h : ¬ Below n B) (l : 5*d ≤ k) :
    2^d ≤ count n B k := by
  rcases Nat.eq_zero_or_pos d with rfl|p
  · have a := mem_pool.mp (no_cutoff pn h k _ (Same.refl _))
    rw [count,pow_zero]
    exact card_pos.mpr ⟨_,mem_checked.mpr ⟨a.1,rfl⟩⟩
  obtain ⟨t,rfl⟩ := odd_clock pn d
  have b := oddSteps_le t n
  obtain ⟨S,e,f⟩ := inverse_tree (unit_target p) (le_refl (oddSteps t n)) (k := k+t) (by omega)
  rw [← e,count]
  refine card_le_card fun y a => ?_
  have q := (f y a).2
  have g : orbit grow (oddSteps t n) (2^k*n) = orbit grow (oddSteps t n) y := by
    rw [grow_scale,restore,image_of_path q,pow_add,mul_assoc]
  have lo := mem_pool.mp (no_cutoff pn h k y ⟨_,g⟩)
  refine mem_checked.mpr ⟨lo.1,?_⟩
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show oddSteps t n ≤ k by omega)
  calc
    _ = orbit grow i (orbit grow (oddSteps t n) (2^k*n)) := by
      rw [← grow_add,← hi]
    _ = _ := by rw [g,← grow_add,← hi]

theorem exponential (pn : 0 < n) (h : ¬ Below n B) (k : ℕ) :
    2^(k/5) ≤ count n B k ∧ count n B k ≤ (pool n B k).card :=
  ⟨abundant pn h (by omega),card_le_card (checked_sub _ _ _ _)⟩

end
end ConjectureLab.Collatz.Spectrum
