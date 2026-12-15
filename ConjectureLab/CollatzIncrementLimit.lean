module

public import ConjectureLab.CollatzIncrementRise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The stabilized minimum respects synchronization and doubling
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


/-- The global minimum over depths and binary exponents. -/
def least (n : ℕ) : ℝ := ⨅ d, value d n

theorem least_le (pn : 0 < n) (d : ℕ) : least n ≤ value d n :=
  ciInf_le ⟨0,by rintro _ ⟨i,rfl⟩; exact (value_pos pn i).le⟩ d

theorem least_self (pn : 0 < n) : least n ≤ n :=
  (least_le pn 0).trans (value_upper _ _)

theorem settled (pn : 0 < n) : ∀ᶠ d in atTop, value d n = least n := by
  obtain ⟨D,h⟩ := value_stable pn
  filter_upwards [eventually_ge_atTop D] with d l
  refine le_antisymm (le_ciInf fun i => ?_) (least_le pn d)
  rw [h d l]
  rcases le_total i D with a|a
  · exact value_steps pn a
  exact (h i a).ge

theorem least_scale (pn : 0 < n) (k : ℕ) : least (2^k*n) = 2^k*least n := by
  obtain ⟨d,f,g⟩ := ((settled pn).and
    (settled (show 0 < 2^k*n by positivity))).exists
  rw [← g,value_scale pn,f]

theorem least_same (pn : 0 < n) (a : Same n m) : least n = least m := by
  have pm := a.pos pn
  obtain ⟨i,e⟩ := a
  obtain ⟨d,h,g,l⟩ := ((settled pn).and ((settled pm).and (eventually_ge_atTop i))).exists
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have eq : orbit grow (i+j) n = orbit grow (i+j) m := by rw [grow_add,e,← grow_add]
  rw [← h,← g,value,value]
  congr 2
  refine le_antisymm (left_le ?_) (left_le ?_)
  · rw [low_image,grow_scale,eq]
  rw [low_image,grow_scale,eq]

theorem least_bottom (pn : 0 < n) (b : Bottom n) : least n = n := by
  obtain ⟨d,h⟩ := (settled pn).exists
  exact h.symm.trans (unchanged.mpr (bottom_no_drop.mp b d))

end
end ConjectureLab.Collatz.Increments
