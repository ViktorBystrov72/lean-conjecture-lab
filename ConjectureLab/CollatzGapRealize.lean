module

public import ConjectureLab.CollatzGapCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every positive distance occurs from neighbours with equal odd counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

variable {j m k : ℕ}

theorem reduce_power (p : 0 < m) (c : 19^j*m ≤ 20^j) :
    ∃ t a, a ≤ 9*j ∧ Pair t a 0 m := by
  induction j generalizing m with
  | zero =>
    simp only [pow_zero,one_mul] at c
    obtain rfl : m=1 := by omega
    exact ⟨0,0,le_rfl,start⟩
  | succ j ih =>
    by_cases w : m=1
    · exact ⟨0,0,Nat.zero_le _,w.symm ▸ start⟩
    obtain ⟨s,b,n,e,r,u,h⟩ := reduces (by omega : 2 ≤ m)
    have l : 19^j*n ≤ 20^j := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 20)
      calc
        _ = 19^j*(20*n) := by ring
        _ ≤ 19^j*(19*m) := Nat.mul_le_mul_left _ u
        _ = 19^(j+1)*m := by ring
        _ ≤ 20^(j+1) := c
        _ = _ := pow_succ' _ _
    obtain ⟨t,a,v,f⟩ := ih r l
    exact ⟨t+s,a+b,by omega,h.apply f⟩

/-- Achieve distance m at the same shortcut time with at most
126 k odd inputs each if m has size at most 2^k. -/
theorem realize (p : 0 < m) (b : m ≤ 2^k) :
    ∃ t a, a ≤ 126*k ∧ Pair t a 0 m := by
  have c : 19^(14*k)*m ≤ 20^(14*k) := by
    rw [pow_mul,pow_mul]
    refine (Nat.mul_le_mul_left _ b).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) k
  simpa only [← mul_assoc,show (9:ℕ)*14=126 by rfl] using reduce_power p c

theorem every_distance (p : 0 < m) :
    ∃ t a x z, 0 < x ∧ Path t a x z ∧ Path t a (x+1) (z+m) := by
  obtain ⟨t,a,_,x,z,w,l,f,q,e⟩ := realize p (Nat.lt_two_pow_self (n:=m)).le
  simp only [pow_zero,one_mul] at e
  exact ⟨t,a,x,z,l,f,e.symm ▸ q⟩

end
end ConjectureLab.Collatz.LongGap
