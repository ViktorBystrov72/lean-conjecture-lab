module

public import ConjectureLab.CollatzSparseLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniformity without a floor on intermediate values

For a fixed bound on the number of shifts the additive constant
in the time estimate is uniform over every choice of the lengths,
rise counts, translations and positive integer states.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}

theorem Input.fixed (S : Input) (B k m : ℕ) :
    ∃ W : ℕ, ∀ x y t u a, Chain 0 B k x y t u a →
      (2^t)^m ≤ (2^W)^m*x^(m+1) := by
  obtain ⟨H,high⟩ := S.high B k m
  obtain ⟨W,cut⟩ := trim H B k
  refine ⟨W,?_⟩
  intro x y t u a c
  rcases cut x y t u a c with ok|⟨_,i,le,z,s,w,b,g,lt⟩
  · exact (high k le_rfl x y t u a ok).trans (Nat.le_mul_of_pos_left _ (by positivity))
  · have r := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) lt) m
    rw [pow_add,mul_pow,mul_comm ((2^s)^m)] at r
    exact r.trans (Nat.mul_le_mul_left _ (high i le x z s w b g))

theorem Input.length (S : Input) (B k m : ℕ) :
    ∃ W : ℕ, ∀ i ≤ k, ∀ x y t u a, Chain 0 B i x y t u a →
      (2^t)^m ≤ (2^W)^m*x^(m+1) := by
  choose f hf using fun i => S.fixed B i m
  refine ⟨(range (k+1)).sup f,?_⟩
  intro i le x y t u a c
  have hi : f i ≤ (range (k+1)).sup f := le_sup (f:=f) (mem_range.mpr (Nat.lt_succ_of_le le))
  exact (hf i x y t u a c).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hi) m))

theorem Input.eventual (S : Input) (B k m : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ i ≤ k, ∀ y t u a, Chain 0 B i x y t u a → (2^t)^m ≤ x^(m+1) := by
  obtain ⟨W,f⟩ := S.length B k (2*m)
  filter_upwards [eventually_ge_atTop ((2^W)^(2*m))] with x hi
  intro i le y t u a c
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,mul_comm m 2]
  exact (f i le x y t u a c).trans
    ((Nat.mul_le_mul_right _ hi).trans_eq (by ring))

end
end Sparse
end ConjectureLab.Collatz
