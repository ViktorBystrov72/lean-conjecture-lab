module

public import ConjectureLab.CollatzSparseMachines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Limits on all bounded-state predictors

For any fixed bound on the state count and any fixed A, every
predictor makes more than A times the base-two logarithm of the
length in mistakes, eventually. The same holds for changes at
every fixed positive lag.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}
variable {K W g i j : ℕ}

def ManyErrors (l A p x t : ℕ) : Prop :=
  ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ l → ∀ (P : Predictor Q) (b : Q),
    p^A < 2^(P.errors b x t).card

theorem cost_lower (pp : 2 ≤ p) (b : p^(4*d+3) < 2^k) (c : k ≤ 4*n+3) :
    p^d < 2^n := by
  by_contra! bad
  apply b.not_ge
  calc
    _ ≤ 2^(4*n+3) := Nat.pow_le_pow_right (by decide) c
    _ = (2^n)^4 * 2^3 := by rw [pow_add,mul_comm 4,pow_mul]
    _ ≤ (p^d)^4 * p^3 := Nat.mul_le_mul (Nat.pow_le_pow_left bad _) (Nat.pow_le_pow_left pp _)
    _ = _ := by rw [pow_add,mul_comm 4,pow_mul]

theorem many_errors (pp : 2 ≤ p) (f : ∀ k, Blocks l k x t → p^(4*d+3) < 2^k) :
    ManyErrors l d p x t := by
  intro Q _ hi P b
  obtain ⟨k,c,e⟩ := P.cover b hi x t
  exact cost_lower pp (f k e) c

theorem many_breaks (pp : 2 ≤ p) (pl : 0 < l)
    (f : ∀ k, Blocks l k x t → p^(4*d+3) < 2^k) :
    p^d < 2^(breaks l x t).card := by
  obtain ⟨k,c,e⟩ := breaks_cover l x t pl
  have a := c.trans (Nat.mul_le_mul_right _ (min_le_left 2 l))
  exact cost_lower pp (f k e) (by omega)

theorem RationalCase.escape_errors (S : RationalCase) (l A : ℕ) (pl : 0 < l)
    (px : 0 < x) (inj : InjectiveOrbit x) :
    ∀ᶠ t : ℕ in atTop, ManyErrors l A t x t ∧ t^A < 2^(breaks l x t).card := by
  filter_upwards [eventually_ge_atTop 2,S.escape_growth l (4*A+3) px inj] with t pt f
  exact ⟨many_errors pt f,many_breaks pt pl f⟩

theorem RationalCase.cycle_errors (S : RationalCase) (l A : ℕ) (pl : 0 < l) :
    ∀ᶠ p : ℕ in atTop, ∀ x, Periods.Lap x p →
      ManyErrors l A p x p ∧ p^A < 2^(breaks l x p).card := by
  filter_upwards [eventually_ge_atTop 2,S.cycle_growth l (4*A+3)] with p pp f
  intro x a
  have h := fun k e => f x k a e
  exact ⟨many_errors pp h,many_breaks pp pl h⟩

theorem RationalCase.return_errors (S : RationalCase) (l A : ℕ) (pl : 0 < l) :
    ∀ᶠ p : ℕ in atTop, ∀ x t u r y, Markers.Return p u x t r y → Markers.Record p u →
      ManyErrors l A p x t ∧ p^A < 2^(breaks l x t).card := by
  filter_upwards [eventually_ge_atTop 2,S.return_growth l (4*A+3)] with p pp f
  intro x t u r y a b
  have h := fun k e => f x k t u r y a b e
  exact ⟨many_errors pp h,many_breaks pp pl h⟩

end
end Sparse
end ConjectureLab.Collatz
