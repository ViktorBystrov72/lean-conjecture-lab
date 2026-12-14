module

public import ConjectureLab.CollatzMixingRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Ternary orders of quotients of shifted phases

For i and j distinct below 3^s, the integer
4^(3^r i) - 4^(3^r j) is divisible by 3^(r+1) but not
by 3^(r+s+1). This gives both sides of the order calculation
needed to iterate finite differencing.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {r s a b i j u v : ℕ} {z x y : ℂ}

theorem lower_order (e : z^(3^a) = 1) (l : a ≤ b) : z^(3^b) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_iff_pow_eq_one.mpr e).trans (pow_dvd_pow 3 l))

theorem detect (e : z^(3^a)=1) (high : z^(3^b) ≠ 1) (eq : z^u=z^v) :
    u ≡ v [MOD 3^(b+1)] := by
  have fin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,by positivity,e⟩
  obtain ⟨m,_,h⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    (orderOf_dvd_iff_pow_eq_one.mpr e)
  have l : b < m := by
    by_contra! q
    exact high (orderOf_dvd_iff_pow_eq_one.mp (by rw [h]; exact pow_dvd_pow 3 q))
  exact Nat.ModEq.of_dvd (by rw [h]; exact pow_dvd_pow 3 l) (fin.pow_eq_pow_iff_modEq.mp eq)

theorem rotate (e : z^(3^a)=1) (v : z^3 ≠ 1) (i : ℕ) :
    (z^(4^i))^(3^a)=1 ∧ (z^(4^i))^3 ≠ 1 := by
  refine ⟨by rw [pow_right_comm,e,one_pow],fun h => ?_⟩
  have g := detect (b := 1) e (by simpa only [pow_one] using v)
    (show z^(4^i*3)=z^0 by rw [pow_mul,h,pow_zero])
  have t : 4^i*3 ≡ 0*3 [MOD 3^1*3] := by simpa only [zero_mul, pow_succ 3 1] using g
  have f : 4^i ≡ 0 [MOD 3] := Nat.ModEq.mul_right_cancel' (by decide : 3 ≠ 0) t
  have bad : 1 ≡ 0 [MOD 3] := (four_eq_one i).symm.trans f
  exact (by decide : ¬1 ≡ 0 [MOD 3]) bad

theorem conjugate_test (p : ‖y‖=1) : x * conj y = 1 ↔ x=y := by
  have g : y * conj y = 1 := by rw [Complex.mul_conj',p]; simp
  have n : conj y ≠ 0 := right_ne_zero_of_mul_eq_one g
  exact ⟨fun h => mul_right_cancel₀ n (h.trans g.symm),fun h => by rw [h,g]⟩

def scale (r i : ℕ) := 4^(3^r*i)

theorem scale_return (r i : ℕ) : scale r i ≡ 1 [MOD 3^(r+1)] := by
  rw [scale,pow_mul]
  simpa only [one_pow] using (four_return r).pow i

theorem scale_injection (pi : i < 3^s) (pj : j < 3^s)
    (h : scale r i ≡ scale r j [MOD 3^(r+s+1)]) : i=j := by
  have g := four_inj h
  rw [pow_add] at g
  exact (Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^r ≠ 0) g).eq_of_lt_of_lt pi pj

def delta (z : ℂ) (r i j : ℕ) := z^(scale r i) * conj (z^(scale r j))

theorem drop (e : z^(3^(a+r+1+1))=1) (r₀ : z^(3^(r+s+1)) ≠ 1)
    (pi : i < 3^s) (pj : j < 3^s) (ne : i ≠ j) :
    (delta z r i j)^(3^(a+1))=1 ∧ (delta z r i j)^3 ≠ 1 := by
  have p := Complex.norm_eq_one_of_pow_eq_one e (by positivity)
  have q (n : ℕ) :
      (delta z r i j)^n=1 ↔ z^(scale r i*n)=z^(scale r j*n) := by
    rw [delta,mul_pow,← map_pow,conjugate_test (by rw [norm_pow,norm_pow,p,one_pow,one_pow]),
      ← pow_mul,← pow_mul]
  constructor
  · apply (q _).mpr
    have m := ((scale_return r i).trans (scale_return r j).symm).mul_right' (3^(a+1))
    rw [← pow_add,show r+1+(a+1)=a+r+1+1 by omega] at m
    exact pow_eq_pow_of_modEq m e
  intro h
  have f := detect e r₀ ((q _).mp h)
  rw [pow_succ 3 (r+s+1)] at f
  exact ne (scale_injection pi pj (Nat.ModEq.mul_right_cancel' (by decide : 3 ≠ 0) f))

end
end Mixing
end ConjectureLab.Collatz
