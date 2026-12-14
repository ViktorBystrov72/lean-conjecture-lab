module

public import ConjectureLab.CollatzSparsePlaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cancellation at 2, 3 and infinity

Each smaller coordinate contributes a factor of exactly one to
the full product. For the large coordinate the powers in the input
and the divisibility of the linear combination both give savings.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}

attribute [local instance] primeFact

def localNorm (p : Nat.Primes) (x : ℕ) := ‖(x : PadicAlgCl p.val)‖

theorem local_nonneg (p : Nat.Primes) (x : ℕ) : 0 ≤ localNorm p x := norm_nonneg _

theorem local_mul (p : Nat.Primes) (x y : ℕ) :
    localNorm p (x*y) = localNorm p x * localNorm p y := by
  simp only [localNorm,Nat.cast_mul,norm_mul]

theorem local_pow (p : Nat.Primes) (x y : ℕ) :
    localNorm p (x^y) = localNorm p x ^ y := by
  simp only [localNorm,Nat.cast_pow,norm_pow]

theorem local_self (p : Nat.Primes) : localNorm p p.val = (p.val:ℝ)⁻¹ := by
  rw [localNorm,← map_natCast (algebraMap ℚ_[p.val] (PadicAlgCl p.val))]
  rw [PadicAlgCl.norm_extends,Padic.norm_p]

theorem local_unit (p : Nat.Primes) (a : p.val.Coprime x) : localNorm p x = 1 := by
  rw [localNorm,← map_natCast (algebraMap ℚ_[p.val] (PadicAlgCl p.val))]
  rw [PadicAlgCl.norm_extends,Padic.norm_natCast_eq_one_iff]
  exact a

theorem local_int (p : Nat.Primes) (z : ℤ) : ‖(z:PadicAlgCl p.val)‖ ≤ 1 := by
  rw [← map_intCast (algebraMap ℚ_[p.val] (PadicAlgCl p.val)),PadicAlgCl.norm_extends]
  exact Padic.norm_int_le_one z

theorem Smooth.product (a : Smooth x) :
    (x:ℝ) * localNorm two x * localNorm three x = 1 := by
  obtain ⟨b,c,rfl⟩ := a
  have e : localNorm two 2 = (2:ℝ)⁻¹ := by simpa [two] using local_self two
  have f : localNorm three 3 = (3:ℝ)⁻¹ := by simpa [three] using local_self three
  simp only [local_mul,local_pow,local_unit two (show Nat.Coprime 2 3 by decide),
    local_unit three (show Nat.Coprime 3 2 by decide),e,f,one_pow,mul_one,one_mul,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,inv_pow]
  field_simp

theorem initial (x u : ℕ) :
    ((3^u*x:ℕ):ℝ) * localNorm three (3^u*x) ≤ x := by
  have f : localNorm three 3 = (3:ℝ)⁻¹ := by simpa [three] using local_self three
  have g : localNorm three x ≤ 1 := by
    simpa only [localNorm,Int.cast_natCast] using local_int three (x:ℤ)
  rw [local_mul,local_pow,f,inv_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ = x * localNorm three x := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) g

theorem Divides.local_bound {c : Fin k → ℚ} {X : ℕ} {v : Fin k → ℕ}
    (a : Divides c X t v) :
    ‖(X:PadicAlgCl two.val) + (form c v : PadicAlgCl two.val)‖ ≤ ((2:ℝ)^t)⁻¹ := by
  obtain ⟨z,e⟩ := a
  have f := congrArg (Rat.castHom (PadicAlgCl two.val)) e
  simp only [map_add,map_natCast,map_mul,map_pow,map_ofNat,map_intCast,eq_ratCast] at f
  have g : ‖(2:PadicAlgCl two.val)‖ = (2:ℝ)⁻¹ := by
    have j : localNorm two 2 = (2:ℝ)⁻¹ := by simpa [two] using local_self two
    rw [localNorm,Nat.cast_ofNat] at j
    exact j
  rw [f,norm_mul,norm_pow,g,inv_pow]
  exact mul_le_of_le_one_right (by positivity) (local_int two z)

end
end Sparse
end ConjectureLab.Collatz
