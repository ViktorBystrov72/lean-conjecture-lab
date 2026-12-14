module

public import ConjectureLab.CollatzItineraryCells
public import ConjectureLab.CollatzTailWidth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Controlling the additive term through a whole string

For a string with n transitions use a margin of 3^(24n) in the
initial integer. Even after 38 steps the loss in pulling back a
margin is bounded by a factor of 2^38, less than 3^24.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

def margin (n : ℕ) := (3:ℚ)^(24*n)

variable {x y a b d t n : ℕ} {e : Entry} {l r : ℚ}

theorem margin_large (n : ℕ) : 1 ≤ margin n := one_le_pow₀ (by decide)

theorem margin_step (t : ℕ) (ht : t ≤ 38) (n : ℕ) :
    (2:ℚ)^t*margin n ≤ margin (n+1) := by
  have k : (2:ℚ)^t ≤ 3^24 :=
    (pow_le_pow_right₀ (by decide : (1:ℚ) ≤ 2) ht).trans (by decide +kernel)
  rw [margin,margin,mul_add,mul_one,add_comm,pow_add]
  exact mul_le_mul_of_nonneg_right k (by positivity)

theorem affine_margin (x t n : ℕ) (ht : t ≤ 38) :
    (2:ℚ)^t*((path x t:ℚ)+margin n) ≤ 3^oddSteps t x*((x:ℚ)+margin (n+1)) := by
  let d := oddSteps t x
  have base : (2:ℚ)^t*((path x t:ℚ)+1) ≤ 3^d*((x:ℚ)+2^t) := by
    have z := (shortcut_even_envelope t x).trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le t d)) x))
    exact_mod_cast z
  have lo := sub_nonneg.mpr (margin_large n)
  have m : (2:ℚ)^t*(margin n-1) ≤ 3^d*(2^t*(margin n-1)) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by decide))
  change _ ≤ 3^d*_
  linarith only [base,m,mul_le_mul_of_nonneg_left (margin_step t ht n)
    (by positivity : 0 ≤ (3:ℚ)^d)]

theorem scaled (e : Entry) (tie : d+a=b+e.2.2.2) (q : ℚ) :
    (3:ℚ)^d*(3^a*(q/scale e)) = 2^e.2.2.1*(3^b*q) := by
  rw [← mul_assoc,← pow_add,tie,pow_add,scale,div_div_eq_mul_div]
  field_simp

theorem transport (m : e ∈ entries) (tie : oddSteps e.2.2.1 x+a=b+e.2.2.2) (n : ℕ) :
    (∀ q : ℚ, 3^a*(q/scale e) ≤ x → 3^b*q ≤ path x e.2.2.1) ∧
    (∀ q : ℚ, (x:ℚ)+margin (n+1) ≤ 3^a*(q/scale e) →
      (path x e.2.2.1:ℚ)+margin n ≤ 3^b*q) := by
  constructor
  · intro q le
    have h := mul_le_mul_of_nonneg_left le
      (by positivity : (0:ℚ) ≤ 3^oddSteps e.2.2.1 x)
    rw [scaled e tie] at h
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℚ)^e.2.2.1)
    exact h.trans (by exact_mod_cast (shortcut_envelope e.2.2.1 x).1)
  · intro q le
    have h := mul_le_mul_of_nonneg_left le
      (by positivity : (0:ℚ) ≤ 3^oddSteps e.2.2.1 x)
    rw [scaled e tie] at h
    exact le_of_mul_le_mul_left ((affine_margin x _ n (exponents _ m).2.1).trans h)
      (by positivity)

theorem transport_back (m : e ∈ entries) (tie : oddSteps e.2.2.1 x+a=b+e.2.2.2)
    (lo : 3^b*l < (path x e.2.2.1:ℚ)+margin n) (hi : (path x e.2.2.1:ℚ) < 3^b*r) :
    3^a*(l/scale e) < (x:ℚ)+margin (n+1) ∧ (x:ℚ) < 3^a*(r/scale e) := by
  obtain ⟨p,q⟩ := transport m tie n
  exact ⟨lt_of_not_ge (fun h => lo.not_ge (q _ h)),lt_of_not_ge (fun h => hi.not_ge (p _ h))⟩


end
end Itinerary
end ConjectureLab.Collatz
