module

public import ConjectureLab.CollatzSavingProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Elementary lifting modulo three consecutive blocks of digits

Use the exact order of two, a quadratic permutation and the
binomial expansion up to second order. All moduli and coefficients
in these identities are natural numbers.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

variable {M h c a b : ℕ}

/-- The first new ternary digit of a return is nonzero. -/
theorem unit_return (h : ℕ) :
    ∃ c, ¬3 ∣ c ∧ 2^period h = 1+3^(h+1)*c := by
  have p := power_returns h
  obtain ⟨c,e⟩ := (Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mp p.symm
  have eq : 2^period h = 1+3^(h+1)*c := by have := Nat.two_pow_pos (period h); omega
  refine ⟨c,fun dv => ?_,eq⟩
  have q : 2^period h ≡ 1 [MOD 3^(h+1+1)] := by
    obtain ⟨x,rfl⟩ := dv
    rw [eq,← mul_assoc,← pow_succ]
    exact Nat.add_mul_mod_self_left _ _ _
  have l := period_min (period_pos h) q
  unfold period at l
  rw [pow_succ] at l
  have : 0 < (3:ℕ)^h := by positivity
  omega

/-- A polynomial with unit linear coefficient and nonlinear term
divisible by three takes every residue modulo any power of three. -/
theorem quadratic (h : ℕ) (u : ¬3 ∣ a) (v : 3 ∣ b) (y : ℕ) :
    ∃ i < 3^h, a*i + b*i^2 ≡ y [MOD 3^h] := by
  let f (i : ℕ) := (a*i+b*i^2)%3^h
  have p : 0 < (3:ℕ)^h := by positivity
  have bij : (range (3^h)).image f = range (3^h) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ p)
    apply le_of_eq
    symm
    apply card_image_iff.mpr
    intro i hi j hj e
    have q : a*i+b*i^2 ≡ a*j+b*j^2 [MOD 3^h] := e
    let w := a+b*(i+j)
    have g : ¬3 ∣ w := by
      have := dvd_mul_of_dvd_left v (i+j)
      unfold w
      omega
    have r : w*i ≡ w*j [MOD 3^h] := by
      rw [show w*i=a*i+b*i^2+b*i*j by unfold w; ring,
        show w*j=a*j+b*j^2+b*i*j by unfold w; ring]
      exact q.add_right _
    exact (Nat.ModEq.cancel_left_of_coprime
      ((Nat.prime_three.coprime_iff_not_dvd.mpr g).pow_left h) r).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have t : y%3^h ∈ range (3^h) := mem_range.mpr (Nat.mod_lt _ p)
  rw [← bij] at t
  obtain ⟨i,l,e⟩ := mem_image.mp t
  exact ⟨_,mem_range.mp l,e⟩

/-- Twice the binomial expansion. Moving a term to the left keeps
the statement in natural numbers without subtraction or division. -/
theorem second_order (M c n : ℕ) :
    2*(1+M*c)^n+(M*c)^2*n ≡
      2+2*(M*c)*n+(M*c)^2*n^2 [MOD M^3] := by
  induction n with
  | zero => simp; exact Nat.ModEq.refl _
  | succ n ih =>
    let u := M*c
    have f := (ih.mul_right (1+u)).add_right (u^2)
    have g : M^3*(c^3*n^2) ≡ M^3*(c^3*n) [MOD M^3] :=
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
    have k := f.add g
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (M^3*(c^3*n)+M^3*(c^3*n^2)))
    rw [pow_succ (1+M*c)]
    convert k using 1 <;> unfold u <;> ring


/-- Fill a block of new digits with an arbitrary unit multiplier. -/
theorem extend (e : a ≡ b [MOD M]) (u : ¬3 ∣ c) (l : ℕ) :
    ∃ t < 3^l, a+M*(c*t) ≡ b [MOD M*3^l] := by
  obtain ⟨t,p,f⟩ := Routing.mod_solve l c (a/M)
    ((Nat.prime_three.coprime_iff_not_dvd.mpr u).pow_left l) (b/M)
  have h := (f.mul_left' M).add_right (a%M)
  rw [mul_add,add_right_comm, Nat.div_add_mod,show a%M=b%M from e,Nat.div_add_mod] at h
  exact ⟨t,p,h⟩

theorem shift (e : a ≡ b [MOD M]) (l : ℕ) :
    ∃ t < 3^l, a+M*t ≡ b [MOD M*3^l] := by
  simpa only [one_mul] using extend e (show ¬3 ∣ 1 by decide) l

end
end Positions
end ConjectureLab.Collatz
