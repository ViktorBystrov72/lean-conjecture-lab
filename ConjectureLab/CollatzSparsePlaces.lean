module

public import ConjectureLab.CollatzSparseDescent
public import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two finite places and an upper triangular change of forms

At the prime 2 replace the first coordinate by a rational linear
form whose leading coefficient is one. The other finite place is 3.
Both use the norms on algebraic closures of the local fields.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}

def two : Nat.Primes := ⟨2,Nat.prime_two⟩
def three : Nat.Primes := ⟨3,Nat.prime_three⟩
def places : Finset Nat.Primes := {two,three}

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

theorem prod_places (f : Nat.Primes → ℝ) :
    (∏ p : places, f p.val) = f two * f three := by
  rw [← Finset.prod_subtype places (fun _ => Iff.rfl) f]
  simp [places,show two ≠ three by decide]

def changeRow (K : Type) [Field K] [CharZero K] (c : Fin k → ℚ) :
    Matrix (Fin (k+1)) (Fin (k+1)) K :=
  Matrix.of fun i j => if i = 0 then (Fin.cons (α:=fun _ => K) 1 (fun m => (c m : K)) j : K)
    else if i = j then 1 else 0

theorem independent {K : Type} [Field K] [CharZero K] (c : Fin k → ℚ) :
    LinearIndependent K (changeRow K c).row := by
  have tr : (changeRow K c).IsUpperTriangular := by
    intro i j lt
    change j < i at lt
    have nz : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le j) lt).ne'
    simp only [changeRow,Matrix.of_apply,ite_eq_right nz,ite_eq_right lt.ne']
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  rw [Matrix.det_of_isUpperTriangular tr]
  have e : ∀ i : Fin (k+1), changeRow K c i i = 1 := by
    intro i
    by_cases z : i = 0 <;> simp [changeRow,z]
  simp [e]

theorem algebraic {K : Type} [Field K] [CharZero K] (c : Fin k → ℚ) (i j : Fin (k+1)) :
    IsAlgebraic ℚ (changeRow K c i j) := by
  have f (x : ℚ) : IsAlgebraic ℚ (x:K) := by
    rw [← eq_ratCast (algebraMap ℚ K) x]
    exact isAlgebraic_algebraMap x
  rw [changeRow,Matrix.of_apply]
  split
  · cases j using Fin.cases with
    | zero => simpa using f 1
    | succ j => simpa using f (c j)
  · split
    · simpa using f 1
    · simpa using f 0

theorem on_tail {K : Type} [Field K] [CharZero K] (c : Fin k → ℚ)
    (v : Fin (k+1) → K) (i : Fin k) :
    (changeRow K c).mulVec v i.succ = v i.succ := by
  simp [changeRow,Matrix.mulVec,dotProduct,ite_mul]

theorem on_head {K : Type} [Field K] [CharZero K] (c : Fin k → ℚ)
    (X : ℕ) (v : Fin k → ℕ) :
    (changeRow K c).mulVec (fun j => (point X v j : K)) 0 = X + (form c v : K) := by
  simp only [changeRow,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_true]
  rw [Fin.sum_univ_succ]
  simp [form]

end
end Sparse
end ConjectureLab.Collatz
