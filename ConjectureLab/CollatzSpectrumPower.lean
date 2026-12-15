module

public import ConjectureLab.CollatzSpectrumLeading
public import ConjectureLab.CollatzMinimumHeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp lower endpoints in the component of one
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem power_min (s : Same (2^i) w) : 2^i ≤ w := by
  have p := s.pos (Nat.two_pow_pos i)
  obtain ⟨d,e⟩ := s
  have b := Minima.four_bound p d
  rw [← e,grow_powers,pow_add,pow_mul,show (2:ℕ)^2=4 by rfl,mul_comm] at b
  exact Nat.le_of_mul_le_mul_left b (by positivity)

theorem power_at (e : orbit grow a n = 2^s) (j : ℕ) :
    orbit grow a (orbit grow j n) = 2^(s+2*j) := by
  rw [← grow_add,add_comm,grow_add,e,grow_powers]

theorem power_floor (pn : 0 < n) (e : orbit grow a n = 2^s)
    (f : Same (orbit grow j n) w) : 2^(s+2*j) ≤ 4^a*w := by
  have g := f.iterate a
  rw [power_at e] at g
  exact (power_min g).trans (Minima.four_bound (f.pos (positive pn _)) a)

theorem power_witness (e : orbit grow a n = 2^s) (l : 2*a ≤ s+2*j) :
    Same (orbit grow j n) (2^(s+2*j-2*a)) := by
  exact ⟨a,by rw [power_at e,grow_powers,Nat.sub_add_cancel l]⟩

theorem power_row (e : orbit grow a n = 2^s) (l : 2*a ≤ s+2*j)
    (h : 2^(s+2*j) < 4^a*(B*3^j)) : 2^(s+2*j-2*a) ∈ row n B j := by
  refine mem_row.mpr ⟨?_,power_witness e l,fun _ d => ?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := 4^a)
    rw [show (4:ℕ) = 2^2 by rfl,← pow_mul,← pow_add,Nat.add_sub_of_le l,pow_mul]
    exact h
  have := Nat.prime_three.dvd_of_dvd_pow d
  omega

end
end ConjectureLab.Collatz.Spectrum
