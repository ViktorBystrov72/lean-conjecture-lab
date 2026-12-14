module

public import ConjectureLab.CollatzSparseReturns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform lower bounds on the number of short pattern powers

For each prescribed exponent A, the power of two indexed by the
number of blocks eventually exceeds length^A. No rate for the
threshold is asserted. The cycle and record thresholds are uniform
in the starting point.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}
variable {K W g i j : ℕ}

theorem remove_constant (b : p^(d+1) ≤ N*2^k) (h : N < p) : p^d < 2^k := by
  rw [pow_succ,mul_comm] at b
  exact Nat.lt_of_mul_lt_mul_left (b.trans_lt (Nat.mul_lt_mul_of_pos_right h
    (Nat.two_pow_pos _)))

theorem RationalCase.escape_growth (S : RationalCase) (l A : ℕ)
    (px : 0 < x) (inj : InjectiveOrbit x) :
    ∀ᶠ t : ℕ in atTop, ∀ k, Blocks l k x t → t^A < 2^k := by
  obtain ⟨C,f⟩ := S.escape l (A+1) (Nat.succ_pos _) px inj
  filter_upwards [eventually_gt_atTop C] with t h
  exact fun k e => remove_constant (f k t e) h

theorem RationalCase.cycle_growth (S : RationalCase) (l A : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ x k, Periods.Lap x p → Blocks l k x p → p^A < 2^k := by
  obtain ⟨C,f⟩ := S.cycles l (A+1) (Nat.succ_pos _)
  filter_upwards [eventually_gt_atTop C] with p h
  exact fun x k a e => remove_constant (f x p k a e) h

theorem RationalCase.return_growth (S : RationalCase) (l A : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ x k t u r y, Markers.Return p u x t r y → Markers.Record p u →
      Blocks l k x t → p^A < 2^k := by
  obtain ⟨C,f⟩ := S.returns l (A+1) (Nat.succ_pos _)
  filter_upwards [eventually_gt_atTop C] with p h
  exact fun x k t u r y a b e => remove_constant (f x p k t u r y a b e) h

end
end Sparse
end ConjectureLab.Collatz
