module

public import ConjectureLab.CollatzSparseUniform
public import ConjectureLab.CollatzBernstein
public import ConjectureLab.CollatzMarkerOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Translate a repeated parity word by its rational fixed point

A single factorial clears every denominator for all words of bounded
length. The translation can have either sign. A zero translated
input is precisely a fixed point of the block map.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}

open Bernstein

def scale (l : ℕ) := Nat.factorial (3^l+2^l)

theorem scale_pos (l : ℕ) : 0 < scale l := Nat.factorial_pos _

def intercept (x p : ℕ) := offset (itinerary x) p

theorem evaluate (x p : ℕ) :
    2^p * orbit shortcut p x = 3^oddSteps p x * x + intercept x p := by
  rw [← num_itinerary,num,ones_itinerary,intercept]

theorem intercept_le (x p : ℕ) : intercept x p ≤ 3^p := by
  have e := (shortcut_envelope p x).2
  rw [mul_add,evaluate] at e
  omega

theorem equal_coefficients (h : ∀ i < p, itinerary x i = itinerary y i) :
    oddSteps p x = oddSteps p y ∧ intercept x p = intercept y p := by
  rw [← ones_itinerary,← ones_itinerary,intercept,intercept]
  induction p with
  | zero => exact ⟨rfl,rfl⟩
  | succ p ih =>
    obtain ⟨a,b⟩ := ih (fun i lt => h i (lt.trans (Nat.lt_succ_self p)))
    rw [ones,ones,a,offset,offset,b,h p (Nat.lt_succ_self p)]
    exact ⟨rfl,rfl⟩

theorem clear_denominator (pp : 0 < p) (pl : p ≤ l) (up : u ≤ p) :
    (3:ℤ)^u-2^p ∣ (scale l:ℤ) := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast,scale]
  apply Nat.dvd_factorial
  · exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast Markers.powers_ne pp u))
  · refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_pow,Int.natAbs_pow]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide : 0 < 3) (up.trans pl))
      (Nat.pow_le_pow_right (by decide) pl)

theorem shift_exists (x : ℕ) (pp : 0 < p) (pl : p ≤ l) :
    ∃ a : ℤ, a.natAbs ≤ scale l * 3^l ∧
      ((3:ℤ)^oddSteps p x - 2^p)*a = scale l * intercept x p := by
  have d := clear_denominator pp pl (oddSteps_le p x)
  obtain ⟨a,eq⟩ := dvd_mul_of_dvd_left d (intercept x p : ℤ)
  refine ⟨a,?_,eq.symm⟩
  have pos : 0 < ((3:ℤ)^oddSteps p x-2^p).natAbs :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast Markers.powers_ne pp (oddSteps p x)))
  apply (Nat.le_mul_of_pos_left _ pos).trans
  rw [← Int.natAbs_mul,← eq,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ ((intercept_le _ _).trans (Nat.pow_le_pow_right (by decide) pl))

theorem translate_at {A : ℕ} (c : ((3:ℤ)^oddSteps p x - 2^p)*a = A * intercept x p)
    (h : ∀ i < p, itinerary x i = itinerary y i) :
    (2:ℤ)^p * (↑(A * orbit shortcut p y : ℕ)+a) =
      3^oddSteps p x * (↑(A*y:ℕ)+a) := by
  obtain ⟨s,t⟩ := equal_coefficients h
  have e := evaluate y p
  rw [← s,← t] at e
  have f := (Int.ofNat_inj).mpr e
  push_cast at f ⊢
  linear_combination (A:ℤ) * f - c

theorem translate (c : ((3:ℤ)^oddSteps p x - 2^p)*a = scale l * intercept x p)
    (h : ∀ i < p, itinerary x i = itinerary y i) :
    (2:ℤ)^p * (↑(scale l * orbit shortcut p y : ℕ)+a) =
      3^oddSteps p x * (↑(scale l*y:ℕ)+a) :=
  translate_at c h

end
end Sparse
end ConjectureLab.Collatz
