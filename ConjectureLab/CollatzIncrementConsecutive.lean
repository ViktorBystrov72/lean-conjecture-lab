module

public import ConjectureLab.CollatzIncrementZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sharp bound for equalities and a periodic family attaining it
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem from_check (o : ¬2 ∣ x) (b : ¬2 ∣ z)
    (p : Path t d x z) (c : retains d x = true) : Optimal d t x z :=
  (optimal_iff o ⟨image_of_path p,b⟩).mpr ((retains_iff o).mp c)

theorem double_at_211 : diff 10 211 = 0 ∧ diff 11 211 = 0 := by
  have a : Optimal 12 22 1657 211 := by
    apply from_check (by decide) (by decide)
    · unfold Partners.Path; decide +kernel
    decide +kernel
  have b : Optimal 11 22 4971 211 := by
    apply from_check (by decide) (by decide)
    · unfold Partners.Path; decide +kernel
    decide +kernel
  have c : Optimal 10 22 14913 211 := by
    apply from_check (by decide) (by decide)
    · unfold Partners.Path; decide +kernel
    decide +kernel
  exact ⟨(equal_sources b c).mpr ⟨rfl,rfl⟩,(equal_sources a b).mpr ⟨rfl,rfl⟩⟩

theorem double_family (i : ℕ) :
    diff 10 (3^12*i+211) = 0 ∧ diff 11 (3^12*i+211) = 0 := by
  induction i with
  | zero => simpa using double_at_211
  | succ i ih =>
    rw [Nat.mul_succ,add_comm _ (3^12),add_assoc,diff_shift (by decide : 10 < 12),
      diff_shift (by decide : 11 < 12)]
    exact ih

theorem double_residue (o : ¬2 ∣ z) (p : Optimal (d+2) t x z)
    (e : diff d z = 0) (f : diff (d+1) z = 0) :
    3 ≤ d ∧ x%16 = 9 := by
  have u : ¬3 ∣ z := by
    rw [← p.path.1]; exact unit_target (by rw [p.path.2]; omega)
  have l : 3 ≤ d := by
    by_contra h
    rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl
    · exact (first_change u).ne' e
    · exact second_change u e
    exact third_change u e
  have b := extend_equal p (by omega) f
  have c := extend_equal b (by omega) e
  rw [← mul_assoc] at c
  exact ⟨l,triple_residue (min_retain p o) (min_retain b o) (min_retain c o) (by omega)⟩

end
end ConjectureLab.Collatz.Increments
