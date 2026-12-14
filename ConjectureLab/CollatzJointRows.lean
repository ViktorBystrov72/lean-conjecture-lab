module

public import ConjectureLab.CollatzJointTriples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds for sums over several triples
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Partners Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def row (q p a : ℕ) := ∑ j ∈ range q, triple (3*(q+j)) p a

def lower (q : ℕ) := ∑ j ∈ range q,
  (1/((↑(3*(q+j) : ℕ):ℝ)+2) + 1/((↑(3*(q+j) : ℕ):ℝ)+3))

def upperRow (q : ℕ) := ∑ j ∈ range q,
  (10001/10000/(↑(3*(q+j) : ℕ):ℝ) + 10001/10000/((↑(3*(q+j) : ℕ):ℝ)+1))

theorem row_floor (l : 0 < q) (b : 32768 ≤ 2^k) (h : a < 2^k) :
    lower q ≤ row q (2^k) a :=
  sum_le_sum fun _ _ => triple_lower (prime_period k) b (by omega) h

theorem row_roof (l : 0 < q) (b : 32768 ≤ 2^k) (a : ℕ) :
    row q (2^k) a ≤ upperRow q :=
  sum_le_sum fun _ _ => triple_upper (prime_period k) b (by omega) a

set_option maxHeartbeats 1000000 in
theorem row_constants :
    3666/10000 ≤ lower 1 ∧ 4103/10000 ≤ lower 2 ∧
    4352/10000 ≤ lower 4 ∧ 4484/10000 ≤ lower 8 ∧ upperRow 16 ≤ 4692/10000 := by
  norm_num [lower,upperRow,sum_range_succ]

end
end Joint
end ConjectureLab.Collatz
