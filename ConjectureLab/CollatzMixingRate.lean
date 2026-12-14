module

public import ConjectureLab.CollatzMixingCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An arbitrarily small exponent with fixed odd depth

For k ≥ 1, take D(k) = k(2^(k+1) - 2). At any depth d ≥ D(k),
the time to prescribe a ternary residue of precision a exceeds
the unrestricted worst time by at most K(k) 3^⌊a/k⌋. Neither
the depth threshold nor the constant depends on the precision.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {k d a N : ℕ}

def loss (k : ℕ) := 2^(k+1)-2
def depth (k : ℕ) := k*loss k
def cost (k : ℕ) := 2*(k+1)*3^(2^(k+2)+1)*depth k

theorem loss_eq (k : ℕ) : loss k+2=2^(k+1) := by
  have p := Nat.two_pow_pos k
  unfold loss
  rw [pow_succ]
  omega

theorem loss_large (p : 0 < k) : 2^k ≤ loss k := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) p
  have q := loss_eq k
  rw [pow_succ] at q
  omega

theorem depth_pos (p : 0 < k) : 0 < depth k :=
  Nat.mul_pos p ((Nat.two_pow_pos k).trans_le (loss_large p))

theorem parameters (p : 0 < k) (u : a ≤ k*N) :
    ∃ m, 2^k*m ≤ N+2^(k+2) ∧
      a+depth k+2^(k+1)*m ≤ (k+1)*(N+2^(k+2))+k+2*m+1 ∧
      a+depth k+depth k ≤ m*depth k+1 := by
  let R := loss k
  have h : 2^k ≤ R := loss_large p
  have hp := (Nat.two_pow_pos k).trans_le h
  let m := N/R+3
  have hi : R*m ≤ N+3*R := by
    unfold m
    rw [mul_add,mul_comm R 3]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have lo : N+2*R ≤ R*m := by
    have b := Nat.mod_lt N hp
    have e := Nat.mod_add_div N R
    unfold m
    rw [mul_add]
    omega
  have q : 2^(k+1)=R+2 := (loss_eq k).symm
  have g : 2^(k+2)=2*(R+2) := by rw [pow_succ' 2 (k+1),q]
  refine ⟨m,?_,?_,?_⟩
  · have w := (Nat.mul_le_mul_right (N/R) h).trans (Nat.mul_div_le N R)
    unfold m
    rw [mul_add,pow_succ 2 (k+1),pow_succ 2 k]
    omega
  · change a+k*R+2^(k+1)*m ≤ _
    rw [q,g]
    have l := Nat.le_mul_of_pos_left R p
    linarith only [l,hi,u,Nat.zero_le k]
  · change a+k*R+k*R ≤ m*(k*R)+1
    linarith only [Nat.mul_le_mul_left k lo,u]

theorem arbitrary_rate (p : 0 < k) (l : depth k ≤ d) (a : ℕ) :
    Positions.clock a d+depth k ≤ worst d+cost k*3^(a/k)+1 := by
  have h : a ≤ k*(a/k+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_lt a p
    have := Nat.mod_add_div a k
    omega
  obtain ⟨m,b,e,v⟩ := parameters p h
  have q := clock_bound (by positivity) (depth_pos p) b e v l
  rw [show a/k+1+2^(k+2)=(2^(k+2)+1)+a/k by omega,pow_add] at q
  unfold cost
  convert q using 1
  ring

/-- In particular the depth can be held fixed throughout. -/
theorem fixed_depth (p : 0 < k) (a : ℕ) :
    Positions.clock a (depth k) ≤ worst (depth k)+cost k*3^(a/k) := by
  have := arbitrary_rate p le_rfl a
  have := depth_pos p
  omega

end
end Mixing
end ConjectureLab.Collatz
