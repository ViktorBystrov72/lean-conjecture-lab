module

public import ConjectureLab.CollatzProgressionStride
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Lifting ternary digits along a return

A shift by p preserves the value modulo M. Three possible shifts
suffice to prescribe the next ternary digit. Iterate with p, 3p,
9p and so on to prescribe any finite extension of the residue.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {x y c M p k d i b : ℕ}

theorem linear (q : 3 ∣ M) (c i : ℕ) :
    (1+M*c)^i ≡ 1+M*(c*i) [MOD M*3] := by
  induction i with
  | zero => simp; exact Nat.ModEq.refl _
  | succ i ih =>
    obtain ⟨z,rfl⟩ := q
    rw [pow_succ]
    apply (ih.mul_right (1+3*z*c)).trans
    have g : 3*z*3 ∣ (3*z)^2*(c^2*i) := ⟨z*(c^2*i),by ring⟩
    rw [show (1+3*z*(c*i))*(1+3*z*c)=
      1+3*z*(c*(i+1))+(3*z)^2*(c^2*i) by ring]
    exact Nat.add_modEq_left_iff.mpr g

theorem Turn.digit (h : Turn M p) (u : ¬3 ∣ x) (e : b+x ≡ y [MOD M]) :
    ∃ i < 3, b+2^(p*i)*x ≡ y [MOD M*3] := by
  obtain ⟨c,v,f⟩ := h.next
  have w : ¬3 ∣ c*x := mt Nat.prime_three.dvd_mul.mp (not_or.mpr ⟨v,u⟩)
  obtain ⟨i,l,r⟩ := extend e w 1
  rw [pow_one] at l r
  refine ⟨i,l,?_⟩
  rw [pow_mul,f]
  apply (((linear h.base c i).mul_right x).add_left b).trans
  convert r using 1
  ring

theorem Turn.walk (h : Turn M p) (u : ¬3 ∣ x) (e : x ≡ y [MOD M]) (d : ℕ) :
    ∃ i < 3^d, 2^(p*i)*x ≡ y [MOD M*3^d] := by
  induction d with
  | zero =>
    refine ⟨0,by decide,?_⟩
    simpa using e
  | succ d ih =>
    obtain ⟨i,l,r⟩ := ih
    obtain ⟨j,q,f⟩ := (h.lift d).digit (b := 0) (scale_unit u (p*i)) (by simpa using r)
    rw [zero_add] at f
    refine ⟨3^d*j+i,?_,?_⟩
    · have g := Nat.mul_le_mul_left (3^d) (show j+1 ≤ 3 from q)
      rw [mul_add,mul_one] at g
      rw [pow_succ]
      omega
    · rw [pow_succ,← mul_assoc,mul_add,← mul_assoc p,pow_add,mul_assoc (2^_)]
      exact f

/-- The i-th four-slot group has width 4p. The digit r is
chosen before ordering, then shifted by 0, p or 2p. -/
theorem Turn.place (h : Turn M p) (q : 2 ≤ p) (r : ℕ) (l : r < 4)
    (e : b+2^r ≡ y [MOD M]) (d : ℕ) :
    ∃ k, 4*p*d ≤ k ∧ k < 4*p*(d+1) ∧ b+2^k ≡ y [MOD M*3] := by
  let a := 4*p*d+r
  have g : 2^a ≡ 2^r [MOD M] := by
    unfold a
    rw [pow_add,show 4*p*d=p*(4*d) by ring]
    simpa only [one_mul] using (h.repeats (4*d)).mul_right (2^r)
  have unit : ¬3 ∣ 2^a := by simpa using scale_unit (by decide : ¬3 ∣ 1) a
  obtain ⟨i,z,f⟩ := h.digit unit
    ((g.add_left b).trans e)
  refine ⟨p*i+a,by unfold a; omega,?_,by rw [pow_add]; exact f⟩
  have u := Nat.mul_le_mul_left p (show i ≤ 2 by omega)
  unfold a
  rw [mul_add,mul_one]
  omega

end
end Progressions
end ConjectureLab.Collatz
