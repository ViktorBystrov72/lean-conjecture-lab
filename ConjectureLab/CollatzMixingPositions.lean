module

public import ConjectureLab.CollatzMixingSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Independent exponent blocks give ordered odd positions

Block j uses positions 2(tj+i) with 0 ≤ i < t. Even positions
give the residue 1 modulo three. A common shift by one later
provides the second unit residue. The Fourier coefficients
multiply even though the weights carry successive powers of three.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {b a t d m u : ℕ} {z : ℂ} {S : Sample}

def transform (S : Sample) (z : ℂ) := 𝔼 i ∈ S.points, z^(S.value i)

def packet (S : Sample) (t : ℕ) : ℕ → Sample
  | 0 => ⟨ℕ,{0},singleton_nonempty _,fun _ => 0⟩
  | d+1 =>
    let U := packet S t d
    ⟨U.Index × S.Index, U.points ×ˢ S.points, U.has.product S.has,
      fun x => 3*U.value x.1 + 4^(t*d+S.value x.2)⟩

theorem legal (p : Bound S t b a m) (d : ℕ) :
    ∀ i ∈ (packet S t d).points, Pattern (2*(t*d)) d ((packet S t d).value i) ∧
      (0 < d → (packet S t d).value i ≡ 1 [MOD 3]) := by
  induction d with
  | zero => exact fun _ _ => ⟨.nil _,by omega⟩
  | succ d ih =>
    simp only [packet]
    intro i hi
    have h := mem_product.mp hi
    have q := (ih _ h.1).1
    have j := p.length _ h.2
    constructor
    · rw [show (4:ℕ)=2^2 by decide,← pow_mul]
      apply (q.later (show 2*(t*d) ≤ 2*(t*d+S.value i.2) by omega)).snoc
      rw [mul_add t d,mul_one]
      omega
    intro _
    exact (show 3*(packet S t d).value i.1+4^(t*d+S.value i.2) ≡ 4^(t*d+S.value i.2) [MOD 3]
      from Nat.mul_add_mod _ _ _).trans (four_eq_one _)

theorem factor (S : Sample) (t d : ℕ) (z : ℂ) :
    transform (packet S t (d+1)) z =
      transform (packet S t d) (z^3) * wave S (z^(4^(t*d))) := by
  simp only [transform,packet,wave,expect_product,expect_mul_expect]
  apply expect_congr rfl
  intro i _
  apply expect_congr rfl
  intro j _
  simp only [pow_add z,pow_mul z,pow_add 4]

theorem decay (p : Bound S t b a m) (hb : 0 < b) (d : ℕ)
    (e : z^(3^(a+1))=1) (v : z^3 ≠ 1) :
    ‖transform (packet S t d) z‖ ≤ (2/3^m)^d := by
  induction d generalizing z with
  | zero => simp [transform,packet]
  | succ d ih =>
    rw [factor,norm_mul,pow_succ]
    obtain ⟨h,g⟩ := rotate e v (t*d)
    by_cases u : (z^3)^3 = 1
    · have j : z^(3^(1+1))=1 := by rw [pow_succ,pow_one,pow_mul]; exact u
      have l := lower_order j (by omega : 1+1 ≤ b+1)
      rw [p.zero (rotate l v _).1 g,norm_zero,mul_zero]
      positivity
    have w : (z^3)^(3^(a+1))=1 := by rw [pow_right_comm,e,one_pow]
    exact mul_le_mul (ih w u) (p.small h g) (norm_nonneg _) ((norm_nonneg _).trans (ih w u))

theorem translate (f : Pattern t d u) : Pattern (t+1) d (2*u) := by
  induction f with
  | nil => rw [mul_zero]; exact .nil _
  | @snoc k t d w _ l ih =>
    convert ih.snoc (Nat.succ_lt_succ l) using 1
    rw [pow_succ]
    ring

end
end Mixing
end ConjectureLab.Collatz
