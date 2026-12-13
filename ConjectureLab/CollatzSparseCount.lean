module

public import ConjectureLab.CollatzSparseGroups
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Faster than logarithmic growth in the number of blocks

Each prescribed power of the length is controlled by two to the
number of blocks times a power of the input bit length. For a fixed
escaping orbit the latter factor is absorbed by a constant.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}
variable {K W g i j : ℕ}

theorem GroupBound.power_plus (f : GroupBound l (2*d) W) (pd : 0 < d)
    (px : 0 < x) (hi : x ≤ 2^m) (e : Blocks l k x t) (av : ¬Short l x t) :
    (t+(m+W))^d ≤ 2^k * (3*(m+W))^d := by
  let g := k/(2*d)
  have count : k ≤ (2*d)*(g+1) := (Nat.lt_mul_div_succ _ (by positivity : 0 < 2*d)).le
  have step := f.estimate (g+1) count px hi e av
  have a : (3^g)^d ≤ 2^k := by
    rw [← pow_mul]
    have b := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (g*d)
    rw [← pow_mul,show 2*(g*d) = (2*d)*g by ring] at b
    exact b.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _))
  rw [pow_succ,mul_assoc] at step
  have c := Nat.pow_le_pow_left step d
  rw [mul_pow] at c
  exact c.trans (Nat.mul_le_mul_right _ a)

theorem GroupBound.power (f : GroupBound l (2*d) W) (pd : 0 < d)
    (px : 0 < x) (hi : x ≤ 2^m) (e : Blocks l k x t) (av : ¬Short l x t) :
    t^d ≤ 2^k * (3*(m+W))^d :=
  (Nat.pow_le_pow_left (Nat.le_add_right _ _) d).trans (f.power_plus pd px hi e av)

theorem RationalCase.escape (S : RationalCase) (l d : ℕ) (pd : 0 < d)
    (px : 0 < x) (inj : InjectiveOrbit x) :
    ∃ C : ℕ, ∀ k t, Blocks l k x t → t^d ≤ C*2^k := by
  obtain ⟨W,f⟩ := S.groups l (2*d)
  let m := Nat.log 2 x + 1
  have hi : x ≤ 2^m := (Nat.lt_pow_succ_log_self (by decide) _).le
  exact ⟨(3*(m+W))^d,fun k t e =>
    (f.power pd px hi e (injective_no_short inj _ _)).trans_eq (mul_comm _ _)⟩

theorem square_log (n : ℕ) (pn : 0 < n) : (Nat.log 2 n + 1)^2 ≤ 4*n := by
  have b (r : ℕ) : (r+1)^2 ≤ 4*2^r := by
    induction r with
    | zero => decide
    | succ r ih =>
      rcases lt_or_ge r 2 with small|large
      · rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> decide
      rw [pow_succ 2]
      nlinarith only [ih,Nat.mul_le_mul large large,large]
  exact (b _).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ pn.ne'))

end
end Sparse
end ConjectureLab.Collatz
