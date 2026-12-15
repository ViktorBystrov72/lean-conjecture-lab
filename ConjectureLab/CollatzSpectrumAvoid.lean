module

public import ConjectureLab.CollatzSpectrumStable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Late restored rows avoid any finite set for their entire future
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem balanced (pn : 0 < n) (h : Same (orbit grow j n) (2^k*z)) :
    survival z = (2:ℝ)^k/3^j * survival n := by
  rw [← iter_weight pn j,h.weight (positive pn j),← scale_weight k z]
  field_simp

/-- A fixed z occurs at a unique pair of binary and ternary exponents
even when the witness of synchronization varies. -/
theorem unique_scale (pn : 0 < n) (inj : InjectiveOrbit n)
    (a : Same (orbit grow j n) (2^k*z)) (b : Same (orbit grow i n) (2^l*z)) :
    k = l ∧ j = i :=
  Midpoints.direct_eq (mul_right_cancel₀ ((survival_positive_iff pn).mpr inj).ne'
    ((balanced pn a).symm.trans (balanced pn b)))

theorem avoid (pn : 0 < n) (inj : InjectiveOrbit n) (B : ℕ) :
    ∀ᶠ j in atTop, ∀ w, Same (orbit grow j n) w → ∀ t, B ≤ orbit shortcut t w := by
  have f : ∀ᶠ j in atTop, ∀ z ∈ range B, ∀ i ≥ j, ∀ k,
      ¬ Same (orbit grow i n) (2^k*z) := by
    apply (eventually_all_finset _).mpr
    intro z _
    by_cases a : ∃ i k, Same (orbit grow i n) (2^k*z)
    · obtain ⟨i,k,h⟩ := a
      filter_upwards [eventually_ge_atTop (i+1)] with j hj l hl t c
      have := (unique_scale pn inj h c).2
      omega
    exact Eventually.of_forall fun _ i _ k h => a ⟨i,k,h⟩
  filter_upwards [f] with j h w c t
  by_contra! lt
  apply h _ (mem_range.mpr lt) (j+oddSteps t w) (Nat.le_add_right _ _) t
  rw [grow_add,← restore t w]
  exact c.iterate _

theorem nonrepeating (pn : 0 < n) (inj : InjectiveOrbit n)
    (h : Same (orbit grow j n) w) : InjectiveOrbit w := by
  apply (survival_positive_iff (h.pos (positive pn j))).mp
  have p := (survival_positive_iff pn).mpr inj
  rw [← iter_weight pn j,h.weight (positive pn j)] at p
  exact pos_of_mul_pos_right p (by positivity)

end
end ConjectureLab.Collatz.Spectrum
