module

public import ConjectureLab.CollatzContactDistance
public import ConjectureLab.CollatzDelayDeadline
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The source of a first breach must still be active at the penultimate depth
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Delays

theorem Breach.size (f : Breach (B+64)) (h : Source (B+64) x) :
    64 < x ∧ x < B := by
  have := f.room h
  exact ⟨f.large h,by omega⟩

theorem Breach.penultimate (f : Breach (B+64)) (h : Source (B+64) x)
    (r : Read (B+63) x t y) :
    B < 3*y+1 := by
  have b := f.past (B+63) (by omega)
  have a := b.trans (add_le_add_left (normalized_le h.pos _) _)
  have u : level (B+63+1) x < (B:ℝ) := by
    have q := f.below
    push_cast at q
    rw [show level (B+63+1) x = normalized (B+64) by rw [level,h.image,normalized]]
    linarith only [q]
  rw [level_step r,factor,mul_add,mul_one,← mul_div_assoc,mul_one] at u
  push_cast at a
  have z : level (B+63) x / (3*(y:ℝ)) < 1 := by linarith only [a,u]
  have p : 0 < y := by have := r.2; omega
  have q := (div_lt_iff₀ (by positivity : (0:ℝ) < 3*y)).mp z
  exact_mod_cast (by linarith only [a,q] : (B:ℝ) < 3*y+1)

theorem Breach.unfinished (f : Breach (B+64)) (h : Source (B+64) x)
    (u : j < B+64) (t : ℕ) : orbit grow j x ≠ 2^t := by
  intro e
  have a : orbit grow (B+63) x=2^(t+2*(B+63-j)) := by
    rw [← grow_powers,← e,← grow_add,Nat.add_sub_of_le (by omega)]
  have v := f.penultimate h
    (show Read (B+63) x (t+2*(B+63-j)) 1 from ⟨by rw [mul_one,a],by decide⟩)
  have := f.size h
  omega

theorem Breach.required (f : Breach (B+64)) (h : Source (B+64) x)
    (c : Clock x t d) : B+64 ≤ d :=
  le_of_not_gt fun l => f.unfinished h l t c.hit

theorem Breach.cutoff (f : Breach (B+64)) (h : Source (B+64) x) : 8192 ≤ x := by
  by_contra! l
  obtain ⟨i,u,g⟩ := low_clock h.pos l
  obtain ⟨t,d,c⟩ := exists_clock h.pos ⟨i,g⟩
  have v : t+d ≤ i := le_of_not_gt (fun a => g.not_gt (c.first.2.2 _ a))
  have z := f.size h
  have w := f.required h c
  have a := grow_lower x d
  rw [c.hit] at a
  have r : d+2 ≤ t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d)
      (by omega : 2^2 ≤ x)).trans a
  omega

end
end Contacts
end ConjectureLab.Collatz
