module

public import ConjectureLab.CollatzStripBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One record supplies a finite list of displacements

Choose a record close enough to allow all multiples through a
prescribed positive length. Each displacement has its own final
block. The proof uses integer bounds on the relative power error.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

variable {m n d L : ℕ}

theorem power_error (lo : b ≤ a) (hi : m*a ≤ (m+1)*b) (d : ℕ) :
    m*a^d ≤ m*b^d+d*a^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      _ = m*a*a^d := by rw [pow_succ',mul_assoc]
      _ ≤ (m+1)*b*a^d := Nat.mul_le_mul_right _ hi
      _ = (m*a^d)*b + b*a^d := by ring
      _ ≤ (m*b^d+d*a^d)*b + b*a^d := Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = m*b^(d+1)+(d+1)*a^d*b := by ring
      _ ≤ m*b^(d+1)+(d+1)*a^d*a := Nat.add_le_add_left (Nat.mul_le_mul_left _ lo) _
      _ = _ := by rw [pow_succ a,mul_assoc]

theorem dilate (near : Near m p u) (budget : d*(3*n+1) ≤ 3*m) (pd : 0<d) :
    Near n (p*d) (u*d) := by
  have e : d*(3*n+1)*2^p ≤ (d*(3*n+1)+1)*3^u := by
    have g := Nat.mul_le_mul_right (2^p-3^u) budget
    rw [Nat.mul_sub,Nat.mul_sub] at g
    have l := Nat.mul_le_mul_left (d*(3*n+1)) near.1.le
    have m' := Nat.mul_le_mul_left (3*m) near.1.le
    have r := near.2
    have pos : 0 < 3^u := by positivity
    rw [add_mul,one_mul] at r ⊢
    omega
  have f := power_error near.1.le e d
  unfold Near
  rw [pow_mul,pow_mul]
  refine ⟨Nat.pow_lt_pow_left near.1 pd.ne',Nat.le_of_mul_le_mul_left ?_ pd⟩
  nlinarith only [f]

theorem near_grid (n L M : ℕ) :
    ∃ p u, M < p ∧ Record p u ∧ ∀ d, 0<d → d ≤ L → Near n (p*d) (u*d) := by
  obtain ⟨p,u,r,g⟩ := record_near (L*(3*n+1)+3^M)
  have depth := g.deep (Nat.le_add_left _ _)
  refine ⟨p,u,depth.trans (binary_longer r.gap),r,fun d pd le => dilate g ?_ pd⟩
  have := Nat.mul_le_mul_right (3*n+1) le
  have pos : 0 < 3^M := by positivity
  omega

theorem block_grid (pn : 0<n) (inj : InjectiveOrbit n) (L M : ℕ) :
    ∃ p u, M < p ∧ Record p u ∧ ∀ d, 0<d → d ≤ L →
      ∃ j t, Block n (p*d) (u*d) j t := by
  obtain ⟨p,u,hi,r,h⟩ := near_grid (2*(n+1)^2) L M
  exact ⟨p,u,hi,r,fun d pd le => block_forced pn inj (h d pd le)⟩

end
end PrefixForest
end ConjectureLab.Collatz
