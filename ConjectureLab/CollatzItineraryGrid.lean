module

public import ConjectureLab.CollatzItineraryExchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Ternary endpoints and their inverse images

Taking an inverse branch appends at most 24 ternary places. A
positive small integer cannot be such an inverse image, since its
numerator would have to be divisible by a large power of two.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

def Grid (a : ℕ) (x : ℚ) := ∃ n : ℕ, (3:ℚ)^a*x = n

variable {x y : ℚ} {a b n : ℕ} {e : Entry}

theorem small_words : ∀ c ∈ words, 0 < c ∧ c+1 < 2^20 := by decide +kernel

theorem exponents : ∀ e ∈ entries, 20 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 38 ∧ e.2.2.2 ≤ 24 := by
  decide +kernel

theorem grid_nat (a n : ℕ) : Grid a n :=
  ⟨3^a*n,by push_cast; rfl⟩

theorem Grid.extend (u : Grid a x) (l : a ≤ b) : Grid b x := by
  obtain ⟨n,q⟩ := u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨3^k*n,?_⟩
  rw [add_comm,pow_add,mul_assoc,q]
  push_cast
  rfl

theorem Grid.pull (u : Grid a x) (e : Entry) : Grid (a+e.2.2.2) (x/scale e) := by
  obtain ⟨n,q⟩ := u
  refine ⟨2^e.2.2.1*n,?_⟩
  push_cast
  rw [scale,pow_add,← q,div_div_eq_mul_div]
  field_simp

theorem Grid.gap (u : Grid a x) (v : Grid a y) (h : x < y) :
    (3:ℚ)^a*x+1 ≤ (3:ℚ)^a*y := by
  obtain ⟨m,q⟩ := u
  obtain ⟨n,r⟩ := v
  have lt := mul_lt_mul_of_pos_left h (by positivity : 0 < (3:ℚ)^a)
  rw [q,r] at lt ⊢
  have l : m < n := by exact_mod_cast lt
  exact_mod_cast l

theorem Grid.avoids (u : Grid a x) (m : e ∈ entries) (p : 0 < n) (lt : n < 2^20) :
    x/scale e ≠ (n : ℚ) := by
  intro eq
  obtain ⟨k,q⟩ := u
  have f : 3^(a+e.2.2.2)*n = 2^e.2.2.1*k := by
    have r : (3:ℚ)^(a+e.2.2.2)*n = 2^e.2.2.1*k := by
      rw [← eq,scale,pow_add,← q,div_div_eq_mul_div]
      field_simp
    exact_mod_cast r
  have cop : Nat.Coprime (2^e.2.2.1) (3^(a+e.2.2.2)) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have d : 2^e.2.2.1 ∣ n := cop.dvd_of_dvd_mul_left (by rw [f]; exact dvd_mul_right _ _)
  exact (lt.not_ge ((Nat.pow_le_pow_right (by decide) (exponents _ m).1).trans
    (Nat.le_of_dvd p d)))


end
end Itinerary
end ConjectureLab.Collatz
