module

public import ConjectureLab.CollatzRouteGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The carry vanishes exactly at a divisible numerator
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

def alphabet : Finset ℤ := Icc (-(2:ℤ)^164) (2^164)

theorem alphabet_size : #alphabet ≤ 2^166 := by
  rw [alphabet,Int.card_Icc]
  decide

theorem zero_letter : (0:ℤ) ∈ alphabet := mem_Icc.mpr (by norm_num)

theorem carry_small (q : 0 < n) (x : ℕ) (a : Bool) :
    |carry n x a| < 2^span a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
  have h := carry_eq (k+1) x a
  obtain ⟨l,u⟩ := rep_bounds (k+1) x
  obtain ⟨s,t⟩ := rep_bounds k (parent (k+1) x a)
  rw [pow_succ] at l u
  rw [Nat.succ_sub_one] at h
  have p : 0 < (27:ℤ)^k := by positivity
  rw [abs_lt]
  cases a <;> norm_num [span] at h ⊢ <;> constructor <;>
    apply (mul_lt_mul_iff_right₀ p).mp <;> linarith only [p,h,s,t,l,u]

theorem carry_mem (q : 0 < n) (x : ℕ) (a : Bool) : carry n x a ∈ alphabet := by
  have e := (abs_lt.mp (carry_small q x a))
  have g : (2:ℤ)^span a ≤ 2^164 := pow_le_pow_right₀ (by decide) (span_hi _)
  exact mem_Icc.mpr (by omega)

theorem cancel_odd {z : ℤ} (h : (2:ℤ)^p ∣ 27^n * z) : (2:ℤ)^p ∣ z := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow] at h
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  exact (cop n p).symm.dvd_of_dvd_mul_left h

theorem zero_iff (q : 0 < n) : carry n x a = 0 ↔ (2:ℤ)^span a ∣ rep n x := by
  have e := carry_eq n x a
  constructor
  · intro g
    rw [g,mul_zero,add_zero] at e
    exact ⟨_,e.symm⟩
  intro h
  have b := dvd_sub (dvd_mul_right ((2:ℤ)^span a) (rep (n-1) (parent n x a))) h
  rw [e,add_sub_cancel_left] at b
  exact Int.eq_zero_of_abs_lt_dvd (cancel_odd b) (carry_small q x a)

theorem zero_step (q : 0 < n) (d : (2:ℤ)^span a ∣ rep n x) :
    2^span a * rep (n-1) (parent n x a) = rep n x := by
  simpa only [(zero_iff q).mpr d,mul_zero,add_zero] using carry_eq n x a

def height (n x : ℕ) := (rep n x).natAbs.factorization 2

theorem height_dvd (n x : ℕ) : (2:ℤ)^height n x ∣ rep n x := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  exact Nat.ordProj_dvd _ _

theorem height_max (g : x ∈ active b n) (p : ℕ) (e : (2:ℤ)^p ∣ rep n x) :
    p ≤ height n x := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow] at e
  have u : (2:ℕ)^p ∣ (rep n x).natAbs := e
  have h := (Nat.factorization_le_iff_dvd (by positivity : (2:ℕ)^p ≠ 0)
    (Int.natAbs_ne_zero.mpr (rep_ne g))).mpr u 2
  rw [Nat.factorization_pow_self Nat.prime_two] at h
  exact h

theorem height_le (n x : ℕ) : height n x ≤ 5*n := by
  apply Nat.factorization_le_of_le_pow
  rw [pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left (by decide : (27:ℕ) ≤ 2^5) n)
  have a := rep_bounds n x
  have e : ((27^n:ℕ):ℤ) = (27:ℤ)^n := by push_cast; rfl
  omega

end
end ConjectureLab.Collatz.Route
