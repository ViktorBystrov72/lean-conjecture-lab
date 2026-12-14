module

public import ConjectureLab.CollatzStripAdjacent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Local bounds independent of the displacement

The initial run of odd inputs consumes trailing ones of the initial
state. This bounds the height at the other end, and the length of the
whole block, solely in terms of the initial state.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

variable {c : Code}

theorem Code.At.initial (h : c.At z x) : 2^c.b ∣ x+1 := by
  apply (((show Nat.Coprime 2 3 by decide).pow_left c.b).pow_right c.count).dvd_of_dvd_mul_left
  rw [show 3^c.count*(x+1)=_ from h]
  exact dvd_mul_right _ _

theorem Code.At.initial_le (h : c.At z x) : 2^c.b ≤ x+1 :=
  Nat.le_of_dvd (Nat.succ_pos _) h.initial

theorem Code.At.crest (h : c.At z x) (g : c.Valid p u z) (large : 3 ≤ z) :
    2^c.b * (z+1) ≤ 3^c.b * (x+1) := by
  have le : 3^c.e * (z+1) ≤ 2^c.a*z+1 := by
    have d := g.1
    rcases (show c.e=0 ∨ c.e=1 by omega) with e|e
    · rw [e,pow_zero,one_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) _
    · have a := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2)
        (show 2 ≤ c.a by have := g.2.1; omega))
      rw [e,pow_one]
      omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<3^c.e by positivity)
  rw [← mul_assoc (3^c.e) (3^c.b),← pow_add,add_comm c.e,
    show 3^(c.b+c.e)*(x+1)=_ from h,mul_left_comm]
  exact Nat.mul_le_mul_left _ le

theorem Trail.crest (h : Trail p u x t z) : z+1 ≤ (x+1)^2 := by
  obtain ⟨c,g,f,_⟩ := h.encode
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos c.b)
  calc
    _ ≤ 3^c.b * (x+1) := f.crest g h.last.large
    _ ≤ (2*2)^c.b * (x+1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2^c.b * (2^c.b * (x+1)) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul_right _ f.initial_le)

theorem Trail.duration (h : Trail p u x t z) : 2^t < (x+1)^3 := by
  obtain ⟨c,g,f,rfl⟩ := h.encode
  have m : 3^c.b ≤ (x+1)^2 := by
    calc
      _ ≤ (2*2)^c.b := Nat.pow_le_pow_left (by decide) _
      _ = (2^c.b)^2 := by rw [mul_pow,sq]
      _ ≤ _ := Nat.pow_le_pow_left f.initial_le _
  have v : 3^c.e ≤ 3 := by simpa using Nat.pow_le_pow_right (by decide : 0<3) g.1
  apply Nat.lt_of_mul_lt_mul_left (a:=3)
  calc
    _ ≤ 2^c.time*z := by rw [mul_comm]; exact Nat.mul_le_mul_left _ h.last.large
    _ < 3^c.count*(x+1) := by rw [f.linear]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
    _ ≤ (x+1)^2*3*(x+1) := by rw [Code.count,pow_add]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul m v)
    _ = _ := by ring

theorem Copies.duration (c : Copies p x t) (px : 0<x) : 2^t < (x+1)^3 := by
  obtain ⟨_,h,_⟩ := (prefix_iff px).mp (c 0 (by omega))
  exact (c.trail h).duration

end
end PrefixForest
end ConjectureLab.Collatz
