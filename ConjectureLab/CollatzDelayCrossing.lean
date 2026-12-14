module

public import ConjectureLab.CollatzDelayBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Every successful trajectory crosses near its first visit
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem Clock.laps (c : Clock x t d) (j : ℕ) :
    oddSteps (t+2*j) x = d+j ∧ orbit shortcut (t+2*j) x = 1 := by
  rw [oddSteps_add,shortcut_orbit_add,c.path.1,c.path.2,(one_laps j).1,(one_laps j).2]
  exact ⟨rfl,rfl⟩

theorem Clock.skew_late (c : Clock x t d) (l : t ≤ s) :
    observed s x = skew t d ∨ observed s x = skew t d + 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨j,e⟩ : ∃ j, i=2*j ∨ i=2*j+1 := ⟨i/2,by omega⟩
  unfold observed skew
  rcases e with rfl|rfl
  · left
    rw [(c.laps j).1]
    push_cast
    ring
  right
  rw [← add_assoc,oddSteps_add,(c.laps j).1,(c.laps j).2,
    show oddSteps 1 1=1 by rfl]
  push_cast
  ring

theorem Clock.binary (c : Clock x t d) :
    2^(84*d)*x^53 ≤ 2^(53*t) := by
  have u := grow_lower x d
  rw [c.hit] at u
  have a := Nat.pow_le_pow_left u 53
  rw [mul_pow,← pow_mul,mul_comm d 53,pow_mul,← pow_mul 2 t,mul_comm t 53] at a
  rw [pow_mul]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2^84 ≤ 3^53) d)).trans a

/-- The 53rd power clears the near equality 233·53 = 84·147 + 1. -/
theorem Clock.cross (c : Clock x t d) (l : d < 3233*j+101283) : Cross (t+2*j) x := by
  unfold Cross
  rw [(c.laps j).1]
  have z := Nat.pow_le_pow_left c.binary 147
  rw [mul_pow,← pow_mul,← pow_mul (2:ℕ) _ 147] at z
  by_contra! b
  have a := Nat.pow_le_pow_left b 53
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm 147 53,pow_mul x] at a
  have v := Nat.mul_le_mul_left (2^(84*d*147)) a
  rw [← pow_add,mul_left_comm] at v
  have q := v.trans (Nat.mul_le_mul_left _ z)
  rw [← pow_add] at q
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp q
  omega

theorem Clock.necessary (c : Clock x t d) : Cross (t+2*(d/3233)) x :=
  c.cross (by omega)

end
end Delays
end ConjectureLab.Collatz
