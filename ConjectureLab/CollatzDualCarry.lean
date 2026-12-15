module

public import ConjectureLab.CollatzDualNeighbors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The low bit and the exact remainder throughout the shared prefix
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

theorem valuation (p : 0 < y) (e : 3^d*y = 2^t*3^j+r) (a : 0 < r)
    (l : r < 2^t) : y.factorization 2 = r.factorization 2 := by
  have h : 2^y.factorization 2 < 2^t := (low e a l).trans_lt l
  have v : 2^r.factorization 2 < 2^t := (Nat.le_of_dvd a (Nat.ordProj_dvd r 2)).trans_lt l
  have u (b : ℕ) (g : 2^b < 2^t) : 2^b ∣ 3^d*y ↔ 2^b ∣ r := by
    have c := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp g
    rw [e,← Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 c.le) _)]
  apply le_antisymm
  · exact (Nat.prime_two.pow_dvd_iff_le_factorization a.ne').mp
      ((u _ h).mp (dvd_mul_of_dvd_right (Nat.ordProj_dvd _ _) _))
  exact (Nat.prime_two.pow_dvd_iff_le_factorization p.ne').mp
    (((show Nat.Coprime 2 3 by decide).pow_left _ |>.pow_right _).dvd_of_dvd_mul_left
      ((u _ v).mpr (Nat.ordProj_dvd _ _)))

def carry (d i : ℕ) : ℕ → ℕ
  | 0 => 2^d+3^d*(i-1)
  | j+1 => 3*carry d i j+3^d*2^(carry d i j).factorization 2

theorem Seed.carried (f : Seed x t d) (a : 0 < i) (b : i ≤ m)
    (g : budget d n m < 2^t) (h : j ≤ d+n) :
    3^d*orbit grow j (x+i) = 2^t*3^j+carry d i j := by
  induction j with
  | zero =>
    rw [orbit,carry,pow_zero,mul_one,show x+i=x+1+(i-1) by omega,
      mul_add (3^d) (x+1),f.eq,add_assoc]
  | succ j ih =>
    have l := smaller_budget g
    obtain ⟨u,v⟩ := f.right a b l (show j ≤ d+n by omega)
    have e := ih (by omega)
    have y := grows (by omega : 0 < x+i) j
    have c := valuation y e (by omega) (by omega)
    rw [grow_add,show orbit grow 1 (orbit grow j (x+i))=grow (orbit grow j (x+i)) by rfl,
      grow,ite_eq_right y.ne',c,carry,pow_succ 3 j]
    linarith only [e]

def offset (d i : ℕ) := carry d i d / 3^d

theorem Seed.offset_eq (f : Seed x t d) (a : 0 < i) (b : i ≤ m)
    (g : budget d n m < 2^t) :
    orbit grow d (x+i) = 2^t + offset d i ∧
      0 < offset d i ∧ offset d i ≤ radius d n m ∧ offset d i < 2^t := by
  have e := f.carried a b g (Nat.le_add_right d n)
  have l := smaller_budget g
  obtain ⟨u,v⟩ := f.right a b l (Nat.le_add_right d n)
  have p : 0 < 3^d := by positivity
  have c : orbit grow d (x+i) = 2^t + offset d i := by
    rw [offset,← Nat.mul_div_cancel_left (orbit grow d (x+i)) p,e,mul_comm (2^t),
      Nat.mul_add_div p]
  obtain ⟨w,_⟩ := f.late a b g (Nat.zero_le n)
  rw [pow_zero,mul_one,add_zero] at w
  have z := (Nat.div_le_self (carry d i d) (3^d)).trans (by
    omega : carry d i d ≤ radius d n m)
  change offset d i ≤ _ at z
  exact ⟨c,by omega,z,z.trans_lt l⟩

end
end ConjectureLab.Collatz.BinaryReadings
