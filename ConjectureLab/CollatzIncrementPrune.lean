module

public import ConjectureLab.CollatzIncrementCriterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding all earlier inputs at an inverse cut
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

/-- Every path of at most k shortcuts to z with d odd inputs
has normalized source at least a/b. -/
def Lower (k d z a b : ℕ) : Prop :=
  ∀ ⦃t x⦄, t ≤ k → Path t d x z → 2^t*a ≤ b*x

/-- The largest possible intercept with d odd steps is (3/2)^d - 1.
The integer comparison below cuts the entire inverse subtree. -/
def skip (d z a b : ℕ) : Bool :=
  decide (3^d * (2^d*a+b) ≤ b*2^d*(z+1))

theorem skip_lower (h : skip d z a b = true) (k : ℕ) :
    Lower k d z a b := by
  have f := of_decide_eq_true h
  intro t x _ p
  have c := shortcut_even_envelope t x
  rw [p.1,p.2] at c
  have l : d ≤ t := p.2.symm.trans_le (oddSteps_le t x)
  have e : 2^d * 2^(t-d) = (2:ℕ)^t := by rw [← pow_add,Nat.add_sub_of_le l]
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 3^d*2^d by positivity)
  linarith only [Nat.mul_le_mul_left (2^t) f, Nat.mul_le_mul_left (b*2^d) c,
    congrArg (fun i => 3^d * b * i) e]

theorem lower_succ :
    Lower (k+1) (d+1) z a b ↔
      Lower k (d+1) (2*z) (2*a) b ∧
      (z%3 = 2 → Lower k d (Census.parent z) (2*a) b) := by
  constructor
  · intro h
    constructor
    · intro t x l p
      rw [← mul_assoc,← pow_succ]
      exact h (Nat.succ_le_succ l) (Census.mem.mp (Census.last_step.mpr (.inl (Census.mem.mpr p))))
    intro r t x l p
    rw [← mul_assoc,← pow_succ]
    exact h (Nat.succ_le_succ l) (Census.mem.mp (Census.last_step.mpr (.inr ⟨r,Census.mem.mpr p⟩)))
  rintro ⟨e,o⟩ (_|t) x l p
  · have := p.2
    simp [oddSteps] at this
  rw [pow_succ,mul_assoc]
  rcases Census.last_step.mp (Census.mem.mpr p) with h|⟨r,h⟩
  · exact e (by omega) (Census.mem.mp h)
  exact o r (by omega) (Census.mem.mp h)

end
end ConjectureLab.Collatz.Increments
