module

public import ConjectureLab.CollatzDelayClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact changes of first-hit times under inverse operations

An odd predecessor with a gap of g adds g shortcuts and one odd
input. Replacing an odd number above one by four times that number
plus one adds two shortcuts and preserves the odd count.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem cancel_power (h : 2^g * x = 2^t) : ∃ i, x = 2^i := by
  have v : 2^g ∣ 2^t := ⟨x,h.symm⟩
  have a := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp v
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [pow_add] at h
  exact ⟨i,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h⟩

theorem bare (o : x%2 = 1) (p : 1 < x) (t : ℕ) : x ≠ 2^t := by
  cases t with
  | zero => simp; omega
  | succ t => rw [pow_succ']; omega

theorem Clock.prepend (h : Clock y t d) (p : 1 < x)
    (o : x%2 = 1) (e : 3*x+1 = 2^g*y) : Clock x (g+t) (d+1) := by
  refine ⟨by omega,?_,?_⟩
  · rw [orbit,grow_odd o,e,grow_scale,h.hit,pow_add]
  intro j l s b
  cases j with
  | zero => exact bare o p s b
  | succ j =>
    rw [orbit,grow_odd o,e,grow_scale] at b
    obtain ⟨i,v⟩ := cancel_power b
    exact h.earlier j (by omega) i v

theorem Clock.raise (h : Clock y t d) (p : 1 < y) (o : y%2 = 1) :
    Clock (4*y+1) (t+2) d := by
  have e (j : ℕ) : orbit grow (j+1) (4*y+1) = 2^2 * orbit grow (j+1) y := by
    rw [orbit,orbit,grow_odd o,grow_odd (by omega),
      show 3*(4*y+1)+1=2^2*(3*y+1) by ring,grow_scale]
  refine ⟨by omega,?_,?_⟩
  · cases d with
    | zero => exact (bare o p _ h.hit).elim
    | succ d => rw [e,h.hit,pow_add,mul_comm]
  intro j l s b
  cases j with
  | zero => exact bare (by omega : (4*y+1)%2=1) (by omega) s b
  | succ j =>
    rw [e] at b
    obtain ⟨i,v⟩ := cancel_power b
    exact h.earlier _ l i v

theorem five : Clock 5 4 1 := by
  have z : Clock 1 0 0 := ⟨by decide,rfl,by simp⟩
  exact z.prepend (g := 4) (by decide) (by decide) (by decide)

end
end Delays
end ConjectureLab.Collatz
