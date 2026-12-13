module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One large coordinate and finitely many powers of two and three

Use rational linear forms throughout. The subspace input asks for
a finite union of proper hyperplanes. It is a specialization of the
integer subspace theorem with identity matrices at infinity and 3.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}

/-- A positive integer supported on the two primes. -/
def Smooth (v : ℕ) : Prop := ∃ a b : ℕ, v = 2^a * 3^b

theorem Smooth.scale {v : ℕ} (e : Smooth v) (a b : ℕ) :
    Smooth (v * 2^a * 3^b) := by
  obtain ⟨i,j,rfl⟩ := e
  exact ⟨i+a,j+b,by rw [pow_add,pow_add]; ring⟩

def form (c : Fin k → ℚ) (v : Fin k → ℕ) : ℚ :=
  ∑ i, c i * (v i : ℚ)

def point (X : ℕ) (v : Fin k → ℕ) : Fin (k+1) → ℕ :=
  Fin.cons X v

@[simp] theorem point_zero (X : ℕ) (v : Fin k → ℕ) : point X v 0 = X := by
  simp [point]

@[simp] theorem point_succ (X : ℕ) (v : Fin k → ℕ) (i : Fin k) :
    point X v i.succ = v i := by simp [point]

theorem form_point (a : Fin (k+1) → ℚ) (X : ℕ) (v : Fin k → ℕ) :
    form a (point X v) = a 0 * X + form (fun i => a i.succ) v := by
  rw [form,Fin.sum_univ_succ]
  simp only [point_zero,point_succ,form]

/-- A large factor of two in the form with first coefficient one. -/
def Divides (c : Fin k → ℚ) (X t : ℕ) (v : Fin k → ℕ) : Prop :=
  ∃ z : ℤ, (X:ℚ) + form c v = 2^t * z

/-- The small-product inequality after raising it to a positive integer power. -/
structure Saving (h x u t : ℕ) : Prop where
  pos : 0 < x
  large : 1 < 3^u*x
  bound : x^h * (3^u*x) ≤ (2^t)^h

def Input : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (c : Fin k → ℚ) (h : ℕ), 0 < h →
    ∃ L : Finset (Fin (k+1) → ℚ), (∀ a ∈ L, a ≠ 0) ∧
      ∀ x u t, Saving h x u t → ∀ v : Fin k → ℕ, (∀ i, Smooth (v i) ∧ v i ≤ 3^u*x) →
        Divides c (3^u*x) t v → ∃ a ∈ L, form a (point (3^u*x) v) = 0

theorem Saving.short (e : Saving h x u t) : x < 2^t := by
  by_contra! bad
  have a := Nat.pow_le_pow_left bad h
  have b := Nat.mul_lt_mul_of_pos_left e.large (Nat.pow_pos (n:=h) e.pos)
  rw [mul_one] at b
  exact b.not_ge (e.bound.trans a)

theorem Saving.nonempty (e : Saving h x u t) (c : Fin 0 → ℚ) (v : Fin 0 → ℕ) :
    ¬Divides c (3^u*x) t v := by
  rintro ⟨z,hz⟩
  simp [form] at hz
  have a : (2:ℤ)^t ∣ (↑(3^u*x:ℕ) : ℤ) := ⟨z,by exact_mod_cast hz⟩
  have b : 2^t ∣ 3^u*x := by exact_mod_cast a
  have cp : Nat.Coprime (2^t) (3^u) := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  exact e.short.not_ge (Nat.le_of_dvd e.pos (cp.dvd_of_dvd_mul_left b))

end
end Sparse
end ConjectureLab.Collatz
