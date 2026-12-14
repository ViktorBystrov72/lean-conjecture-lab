module

public import ConjectureLab.CollatzQueryWeighted
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Three turns of the lower doubling cycle

A turn fixes the low digits but changes the next one. Its first
three powers therefore realize exactly the three lifts.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Frontier

variable {r n d y : ℕ}

theorem triple_period (r : ℕ) : period (r+1) = period r * 3 := by
  rw [period,period,pow_succ,mul_assoc]

theorem turn_quotient (r : ℕ) : ∃ q, ¬3 ∣ q ∧ 2^period r = 3^(r+1)*q + 1 := by
  let q := 2^period r / 3^(r+1)
  have e : 2^period r = 3^(r+1)*q + 1 := by
    have h := Nat.div_add_mod (2^period r) (3^(r+1))
    have t : 2^period r % 3^(r+1) = 1%3^(r+1) := power_returns r
    have l : 1 < 3^(r+1) := Nat.one_lt_pow (Nat.succ_ne_zero r) (by decide)
    rw [t,Nat.mod_eq_of_lt l] at h
    exact h.symm
  refine ⟨q,?_,e⟩
  rintro ⟨c,w⟩
  have h : 2^period r ≡ 1 [MOD 3^(r+2)] := by
    rw [e,w,← mul_assoc,← pow_succ]
    exact Nat.mul_add_mod _ _ _
  have l := period_min (period_pos r) h
  rw [triple_period] at l
  have := period_pos r
  omega

theorem three_turns (n a k d y : ℕ) :
    tally (wave n a) k (d+1) y +
    tally (wave n a) k (d+1) (2^period (n+d)*y) +
    tally (wave n a) k (d+1) (2^(period (n+d)+period (n+d))*y) = 0 := by
  by_cases u : 3 ∣ y
  · rw [tally_empty _ (multiple u _ _),
      tally_empty _ (multiple (dvd_mul_of_dvd_right u _) _ _),
      tally_empty _ (multiple (dvd_mul_of_dvd_right u _) _ _),add_zero,add_zero]
  obtain ⟨q,t,e⟩ := turn_quotient (n+d)
  let P := 2^period (n+d)
  have z : ¬3 ∣ q*y := fun h => (Nat.prime_three.dvd_mul.mp h).elim t u
  have r : P ≡ 1 [MOD 3] := (power_returns (n+d)).of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero _))
  have a₁ : P*y = 3^(n+(d+1))*(q*y)+y := by
    unfold P
    rw [← Nat.add_assoc,e]
    ring
  have a₂ : P*P*y = 3^(n+(d+1))*((P+1)*(q*y))+y := by
    unfold P
    rw [← Nat.add_assoc,e]
    ring
  have g : ((P+1)*(q*y))%3 = (2*(q*y))%3 :=
    (r.add (Nat.ModEq.refl 1)).mul_right _
  rw [pow_add,a₁,a₂]
  exact tally_three z g _ _ _ _ _

end ConjectureLab.Collatz.Census
