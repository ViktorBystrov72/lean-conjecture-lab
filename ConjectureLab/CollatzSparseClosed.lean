module

public import ConjectureLab.CollatzSparseJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Absorb the polynomial bound for a small vertex

Apply the group inequality with twice the desired exponent.
One factor of the total length absorbs the square of the initial
bit length, including the constant from the group bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}
variable {K W g i j : ℕ}

theorem small_bits (p : ℕ) :
    16*p^16 ≤ 2^(4+16*(Nat.log 2 p+1)) := by
  rw [pow_add,mul_comm 16 (Nat.log 2 p+1),pow_mul]
  exact Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _)

theorem square_bits (pp : 0 < p) (W : ℕ) :
    (18*(4+16*(Nat.log 2 p+1)+W))^2 ≤ (18*(20+W))^2*4*p := by
  let b := Nat.log 2 p+1
  have h : 4+16*b+W ≤ (20+W)*b := by
    nlinarith only [Nat.le_mul_of_pos_right W (by omega : 0 < b),show 1 ≤ b by omega]
  calc
    _ ≤ (18*((20+W)*b))^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _
    _ = (18*(20+W))^2*b^2 := by rw [← mul_assoc,mul_pow]
    _ ≤ _ := by rw [mul_assoc _ 4]; exact Nat.mul_le_mul_left _ (square_log _ pp)

theorem GroupBound.polynomial (f : GroupBound l (2*(2*d)) W) (pd : 0 < d)
    (px : 0 < x) (pp : 0 < p) (length : t+r = p) (le : s ≤ t)
    (low : orbit shortcut s x ≤ 16*p^16) (close : 2^r*x ≤ orbit shortcut t x)
    (e : Blocks l k x t) (av : ¬Short l x t) :
    p^d ≤ (8*((18*(20+W))^2*4)^d)*2^k := by
  have h := f.closed (by positivity) px le (low.trans (small_bits p)) close e av
  rw [length,show 2*d=d+d by omega,pow_add,← two_mul d] at h
  have a := Nat.pow_le_pow_left (square_bits pp W) d
  rw [← pow_mul,mul_pow _ p] at a
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n:=d) pp)
  exact (h.trans (Nat.mul_le_mul_left _ a)).trans_eq (by rw [pow_add]; ring)

theorem RationalCase.closed (S : RationalCase) (l d : ℕ) (pd : 0 < d) :
    ∃ C : ℕ, ∀ x p k t r s, 0 < x → 0 < p → t+r = p → s ≤ t →
      orbit shortcut s x ≤ 16*p^16 → 2^r*x ≤ orbit shortcut t x →
      Blocks l k x t → ¬Short l x t → p^d ≤ C*2^k := by
  obtain ⟨W,f⟩ := S.groups l (2*(2*d))
  exact ⟨_,fun _ _ _ _ _ _ px pp len le low close e av =>
    f.polynomial pd px pp len le low close e av⟩

end
end Sparse
end ConjectureLab.Collatz
