module

public import ConjectureLab.CollatzDualClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bound the low bit by a positive error above a dyadic threshold
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

theorem low (e : 3^d*y = 2^t*3^j+r) (p : 0 < r) (l : r < 2^t) :
    2^y.factorization 2 ≤ r := by
  let b := min (y.factorization 2) t
  have h : 2^b ∣ y := (Nat.pow_dvd_pow 2 (min_le_left _ _)).trans (Nat.ordProj_dvd _ _)
  have u : 2^b ∣ 2^t := Nat.pow_dvd_pow _ (min_le_right _ _)
  have a : 2^b ≤ r := Nat.le_of_dvd p ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left u
    (3^j))).mpr (e ▸ dvd_mul_of_dvd_right h (3^d)))
  have c := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (a.trans_lt l)
  rwa [show y.factorization 2 = b by unfold b at *; omega]

theorem tail (e : 3^d*y = 2^t+r) (p : 0 < r)
    (l : (3+3^d)^j*r < 2^t) :
    ∃ s, 0 < s ∧ s ≤ (3+3^d)^j*r ∧ 3^d*orbit grow j y = 2^t*3^j+s := by
  have a : 0 < y := Nat.pos_of_ne_zero fun z => by rw [z,mul_zero] at e; omega
  induction j with
  | zero => exact ⟨r,p,by simp,by simpa [orbit]⟩
  | succ j ih =>
    have c : (3+3^d)^j*r ≤ (3+3^d)^(j+1)*r :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (by omega))
    obtain ⟨s,b,w,g⟩ := ih (c.trans_lt l)
    let v := orbit grow j y
    have q : 2^v.factorization 2 ≤ s := low g b (w.trans_lt (c.trans_lt l))
    refine ⟨3*s+3^d*2^v.factorization 2,by positivity,?_,?_⟩
    · rw [pow_succ',mul_assoc,add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ w) (Nat.mul_le_mul_left _ (q.trans w))
    rw [grow_add]
    change 3^d*grow v = _
    rw [grow,ite_eq_right (grows a j).ne',pow_succ 3 j]
    change 3^d*v=2^t*3^j+s at g
    linarith only [g]

end
end ConjectureLab.Collatz.BinaryReadings
