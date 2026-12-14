module

public import ConjectureLab.CollatzGapTransitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Building a prescribed difference and odd-count imbalance from neighbours
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

variable {t a h g k b : ℕ}

theorem predecessor (p : 0 < g) (u : ¬3 ∣ g) :
    ∃ r b : ℕ, r ≤ 3 ∧ 0 < b ∧ ¬3 ∣ b ∧ 3*b = 2^(r+1)*g+1 := by
  have f : ∃ r b : ℕ, r ≤ 1 ∧ 3*b = 2^(r+1)*g+1 := by
    by_cases l : g%3=1
    · exact ⟨0,(2*g+1)/3,by decide,by rw [pow_one]; omega⟩
    exact ⟨1,(4*g+1)/3,le_rfl,by rw [show (2:ℕ)^(1+1)=4 by rfl]; omega⟩
  obtain ⟨r,b,l,e⟩ := f
  have q := Nat.mul_pos (Nat.two_pow_pos (r+1)) p
  by_cases z : 3 ∣ b
  · refine ⟨r+2,4*b-1,by omega,by omega,by omega,?_⟩
    rw [show r+2+1=2+(r+1) by omega,pow_add,show (2:ℕ)^2=4 by rfl,mul_assoc]
    omega
  exact ⟨r,b,by omega,by omega,z,e⟩

theorem Pair.raise (p : Pair t a h b) {r : ℕ} (e : 3*b=2^(r+1)*g+1) :
    Pair (t+1+r) a (h+1) g := by
  rw [pow_succ',mul_assoc] at e
  exact Pair.halves r (p.lead e)

theorem imbalance (p : 0 < g) (u : ¬3 ∣ g) (l : 2^(4*h)*(g+1) ≤ 3^h*2^k) :
    ∃ t a, a ≤ 126*k ∧ Pair t a h g := by
  induction h generalizing g with
  | zero =>
    simp at l
    exact realize p (by omega)
  | succ h ih =>
    obtain ⟨r,b,v,q,w,e⟩ := predecessor p u
    have y := Nat.mul_le_mul_right g (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : r+1 ≤ 4))
    have f : 3*(b+1) ≤ 2^4*(g+1) := by
      rw [show (2:ℕ)^4=16 by rfl] at y ⊢
      omega
    have a : 2^(4*h)*(b+1) ≤ 3^h*2^k := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
      calc
        _ = 2^(4*h)*(3*(b+1)) := by ring
        _ ≤ 2^(4*h)*(2^4*(g+1)) := Nat.mul_le_mul_left _ f
        _ = 2^(4*(h+1))*(g+1) := by rw [Nat.mul_succ 4 h,pow_add,mul_assoc]
        _ ≤ _ := l
        _ = _ := by rw [pow_succ',mul_assoc]
    obtain ⟨t,a,c,j⟩ := ih q w a
    exact ⟨_,a,c,j.raise e⟩

end
end ConjectureLab.Collatz.LongGap
