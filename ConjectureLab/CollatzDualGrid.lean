module

public import ConjectureLab.CollatzMismatchModular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every restored binary prefix is a ternary prefix at the same cut
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

theorem grows (p : 0 < x) (d : ℕ) : 0 < orbit grow d x :=
  lt_of_lt_of_le (by positivity) (grow_lower x d)

theorem cut (p : 0 < x) (h : a ≤ oddSteps t x) :
    ∃ s ≤ t, oddSteps s x = a := by
  rcases h.eq_or_lt with e|l
  · exact ⟨_,le_rfl,e.symm⟩
  obtain ⟨s,e⟩ := odd_clock p a
  exact ⟨s,le_of_not_gt (fun z => l.not_ge ((oddSteps_mono z.le x).trans_eq e)),e⟩

theorem grid (p : 0 < x) (h : a ≤ oddSteps t x) :
    orbit grow a x / 2^t = orbit shortcut t x / 3^(oddSteps t x-a) := by
  obtain ⟨s,l,e⟩ := cut p h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [← e,restore,pow_add,Nat.mul_div_mul_left _ _ (by positivity),
    shortcut_orbit_add,oddSteps_add,Nat.add_sub_cancel_left]
  exact (shortcut_digit_split r _).2.2

theorem raw (p : 0 < x) (t : ℕ) :
    ones t x + Nat.log 3 (orbit shortcut t x) = Nat.log 3 x + oddSteps t x := by
  have := count_identity p t
  have := ones_sum t x
  omega

theorem smaller (p : 0 < x) (t a : ℕ) :
    orbit grow a x < 2^t ↔ Nat.log 3 x+a < ones t x := by
  have w := raw p t
  rcases le_or_gt a (oddSteps t x) with h|h
  · rw [← Nat.div_eq_zero_iff_lt (by positivity),grid p h,Nat.div_eq_zero_iff_lt
      (by positivity),← Nat.log_lt_iff_lt_pow (by decide) (shortcut_positive p t).ne']
    omega
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [grow_add,restore,grow_scale]
  have g := Nat.le_mul_of_pos_right (2^t) (grows (shortcut_positive p t) b)
  omega

end
end ConjectureLab.Collatz.BinaryReadings
