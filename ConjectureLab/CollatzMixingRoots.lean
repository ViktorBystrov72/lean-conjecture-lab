module

public import ConjectureLab.CollatzPositionExample
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The powers of four as a complete ternary block

Each even position contributes a power of four. These powers
run through a complete residue class modulo three, at any
prescribed ternary precision. A nonconstant character on that
class therefore has mean zero.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {r i j m n : ℕ} {z : ℂ}

theorem four_eq_one (i : ℕ) : 4^i ≡ 1 [MOD 3] := by
  simpa only [one_pow] using (show 4 ≡ 1 [MOD 3] from rfl).pow i

theorem four_return (r : ℕ) : 4^(3^r) ≡ 1 [MOD 3^(r+1)] := by
  simpa only [period,pow_mul,show (2:ℕ)^2=4 by decide] using power_returns r

theorem four_inj (h : 4^i ≡ 4^j [MOD 3^(r+1)]) : i ≡ j [MOD 3^r] := by
  wlog l : i ≤ j generalizing i j
  · exact (this h.symm (by omega)).symm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add 4] at h
  have a : 4^i*4^d ≡ 4^i*1 [MOD 3^(r+1)] := by simpa using h.symm
  have b := Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 4 by decide).pow_left (r+1)).pow_right i) a
  have p : 2^(2*d) ≡ 1 [MOD 3^(r+1)] := by rw [pow_mul]; exact b
  have dv := period_dvd p
  unfold period at dv
  have t := Nat.dvd_of_mul_dvd_mul_left (show 0 < (2:ℕ) by decide) dv
  simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr t).symm.add_left i

def slot (r i : ℕ) := (4^i/3)%3^r

theorem slot_value (r i : ℕ) : 4^i ≡ 1+3*slot r i [MOD 3^(r+1)] := by
  have a : 4^i%3=1 := four_eq_one i
  have b : 4^i/3 ≡ slot r i [MOD 3^r] := (Nat.mod_mod _ _).symm
  have e := (b.mul_left' 3).add_left 1
  rw [← pow_succ',show 1+3*(4^i/3)=4^i by omega] at e
  exact e

theorem slots (r : ℕ) : (range (3^r)).image (slot r) = range (3^r) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  apply le_of_eq
  symm
  apply card_image_iff.mpr
  intro i hi j hj e
  have a := slot_value r i
  rw [e] at a
  exact (four_inj (a.trans (slot_value r j).symm)).eq_of_lt_of_lt
    (mem_range.mp hi) (mem_range.mp hj)

theorem cancel_sum (u : z^m=1) (v : z ≠ 1) : ∑ i ∈ range m, z^i = 0 := by
  have a := geom_sum_mul z m
  rw [u,sub_self] at a
  exact (mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr v)

theorem complete (e : z^(3^(r+1))=1) (v : z^3 ≠ 1) :
    (𝔼 i ∈ range (3^r), z^(4^i)) = 0 := by
  have u : (z^3)^(3^r)=1 := by rw [← pow_mul,← pow_succ',e]
  have g := cancel_sum u v
  have inj : Set.InjOn (slot r) ↑(range (3^r)) :=
    card_image_iff.mp (by rw [slots])
  have w : ∑ i ∈ range (3^r), z^(4^i) = z * ∑ j ∈ range (3^r), (z^3)^j := by
    conv_rhs => rw [← slots r, sum_image inj, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_eq_pow_of_modEq (slot_value r i) e,pow_add,pow_one,pow_mul]
  rw [expect_eq_sum_div_card,w,g,mul_zero,zero_div]

end
end Mixing
end ConjectureLab.Collatz
