module

public import ConjectureLab.CollatzUnitPeriods
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The least period of the error under repeated doubling

At any positive odd count d, the errors modulo 3^d already distinguish
all positions within one period. Beyond an explicit threshold the
errors themselves repeat and different starts give cyclic shifts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {h n m b k p : ℕ}

private theorem big (n : ℕ) (l : onset (h+1) ≤ k) :
    2^onset (h+1) ∣ orbit grow (h+1) (2^k*n) := by
  rw [grow_scale]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ l) _

theorem same_phase (n : ℕ) (pos : 0 < n) (l : onset (h+1) ≤ k)
    (j : onset (h+1) ≤ b) :
    defect (h+1) (2^k*n) = defect (h+1) (2^b*n) ↔ 2^k ≡ 2^b [MOD 3^(h+1)] := by
  rw [stable_iff (Nat.mul_pos (Nat.two_pow_pos _) pos) (Nat.mul_pos (Nat.two_pow_pos _) pos)
    (big n l) (big n j),grow_scale,grow_scale]
  have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr (unit_image pos h)).pow_left (h+1)
  exact ⟨Nat.ModEq.cancel_right_of_coprime cop,fun a => a.mul_right _⟩

/-- Equal errors imply a multiple of the period even before the
explicit threshold for periodicity. -/
theorem gap_multiple (pos : 0 < n)
    (eq : defect (h+1) (2^(k+p)*n) = defect (h+1) (2^k*n)) :
    period h ∣ p := by
  have a := mod_defect (h+1) (2^(k+p)*n)
  rw [eq] at a
  have e := a.trans (mod_defect (h+1) (2^k*n)).symm
  rw [grow_scale,grow_scale,pow_add 2] at e
  have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr (unit_image pos h)).pow_left (h+1)
  have f := Nat.ModEq.cancel_right_of_coprime cop e
  apply period_dvd
  exact Nat.ModEq.cancel_left_of_coprime (Routing.pow32 (h+1) k)
    (by rw [Nat.mul_one]; exact f)

/-- A single equality at or beyond the onset detects the full period. -/
theorem gap_iff (pos : 0 < n) (l : onset (h+1) ≤ k) :
    defect (h+1) (2^(k+p)*n) = defect (h+1) (2^k*n) ↔ period h ∣ p := by
  refine ⟨gap_multiple pos,?_⟩
  rintro ⟨j,rfl⟩
  rw [same_phase n pos (by omega) l,pow_add 2,pow_mul 2]
  simpa only [one_pow,mul_one] using ((power_returns h).pow j).mul_left (2^k)

/-- After the same delay, two arbitrary positive starts give identical
sequences up to a cyclic shift of at most period minus one. -/
theorem cyclic_shift (h : ℕ) (pn : 0 < n) (pm : 0 < m) :
    ∃ j < period h, ∀ k ≥ onset (h+1),
      defect (h+1) (2^(k+j)*n) = defect (h+1) (2^k*m) := by
  obtain ⟨j,hj,e⟩ := visit h 0 (unit_image pn h) (unit_image pm h)
  rw [zero_add] at e
  refine ⟨j,hj,fun k hk => ?_⟩
  rw [stable_iff (by positivity) (by positivity)
    (big n (by omega : onset (h+1) ≤ k+j)) (big m hk),
    grow_scale,grow_scale,pow_add 2,mul_assoc]
  exact e.mul_left _

end
end Frontier
end ConjectureLab.Collatz
