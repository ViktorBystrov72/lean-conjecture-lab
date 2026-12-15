module

public import ConjectureLab.CollatzIncrementValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bounds for all synchronized partners after a late cut
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


/-- Remove the unit restriction in the spectrum cutoff. -/
theorem late_integer (pn : 0 < n) (h : Below n B) :
    ∀ᶠ j in atTop, ∀ w, Same (orbit grow j n) w → B*3^j ≤ w := by
  by_cases inj : InjectiveOrbit n
  · obtain ⟨m,c⟩ := h
    let L := B*3^m+1
    have e : (L+1)*(B*3^m) < L*orbit grow m n := by
      calc
        _ < L*L := by unfold L; nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ c
    obtain ⟨Z,g⟩ := uniform_growth L
    filter_upwards [avoid pn inj Z,eventually_ge_atTop m] with j f l w a
    have u := g w (nonrepeating pn inj a) (f w a)
    obtain ⟨i,s⟩ := a
    have gt := propagate (j := j+i) e (by omega)
    rw [grow_add,s,pow_add] at gt
    by_contra! lo
    exact (not_lt_of_ge ((Nat.mul_le_mul_left (L+1)
      (Nat.mul_le_mul_left (3^i) lo.le)).trans_eq
        (show (L+1)*(3^i*(B*3^j)) = (L+1)*(B*(3^j*3^i)) by ring))) (gt.trans_le (u i))
  obtain ⟨d,c⟩ := cycle_entry pn inj
  obtain ⟨m,a⟩ := crosses pn inj (2*B)
  rw [mul_assoc] at a
  filter_upwards [eventually_ge_atTop d,eventually_ge_atTop m] with j l r w s
  obtain ⟨k,v,p,b,e⟩ := c.later l
  have g := propagate (b := 1) (by simpa only [one_mul] using a) r
  rw [one_mul,e] at g
  rw [e] at s
  have := ratio_lt p b s
  omega

/-- Cut after exactly the extra binary exponent. The number of odd
steps taken in that cut only increases the depth of the new comparison. -/
theorem late_scaled (pn : 0 < n) (h : Below n B) :
    ∀ᶠ j in atTop, ∀ k w, Same (2^k*orbit grow j n) w → 2^k*(B*3^j) ≤ w := by
  obtain ⟨D,g⟩ := eventually_atTop.mp (late_integer pn h)
  filter_upwards [eventually_ge_atTop D] with j l k w a
  have b : Same (orbit grow (j+oddSteps k w) n) (orbit shortcut k w) := by
    apply (same_scale k _ _).mp
    rw [grow_add,← restore,← grow_scale]
    exact a.iterate _
  have u := g _ (by omega) _ b
  rw [pow_add,← mul_assoc,← Nat.le_div_iff_mul_le (by positivity),
    ← (shortcut_digit_split k w).2.2,Nat.le_div_iff_mul_le (by positivity),mul_comm] at u
  exact u

end
end ConjectureLab.Collatz.Increments
