module

public import ConjectureLab.CollatzMismatchScan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No early visit to one except from powers of two
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

open ResidueBounds

theorem Schedule.earned (h : Schedule n p u q v) (a : 0 < y)
    (o : y%2=1) (e : x=2^s*y) (l : x ≤ n) (b : s < i) :
    gap p u + gap q v < errorTerm i x := by
  have c : y ≤ n := (Nat.le_mul_of_pos_left y (by positivity : 0 < 2^s)).trans (e ▸ l)
  have w := error_step s 1 x
  rw [e,halves_cost s a,(Partners.halves _ _).1,zero_add] at w
  rw [e]
  exact ((h.paid o c).trans_eq w.symm).trans_le (error_mono (by positivity) b)

theorem Frame.before (f : Frame n p x w j k) (h : Schedule n p u q v) (g : Peak x p w)
    (a : 0 < y) (o : y%2=1) (e : x=2^s*y) (l : x ≤ n) (b : s < i) (d : i ≤ j) :
    gap p u < phaseOf (orbit shortcut i x) := by
  have r := f.positive
  have c := (f.stop.before (w+i) (by omega)).2
  rw [drift_eq (by positivity),error_step,halves_cost w r,
    shortcut_orbit_add,(Partners.halves _ _).1] at c
  linarith only [h.earned a o e l b,c,g.high r h.pair]

theorem Frame.clear (f : Frame n p x w j k) (h : Schedule n p u q v) (g : Peak x p w)
    (l : x ≤ n) (nonpower : ∀ s, x ≠ 2^s) :
    ∀ i < j+1, 1 < orbit shortcut i x := by
  obtain ⟨s,y,o,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd f.positive.ne' 2 (by decide)
  have a : 1 < y := by
    have c := nonpower s
    by_contra! b
    rw [show y=1 by omega,mul_one] at e
    exact c e
  intro i d
  rcases le_or_gt i s with z|z
  · rw [e,during_halves _ _ _ z]
    exact a.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have c := f.before h g (by omega) (by omega) e l z (by omega)
  have v := shortcut_positive f.positive i
  by_contra! b
  rw [show orbit shortcut i x=1 by omega,phaseOf] at c
  simp at c
  exact (good h.pair.recd).not_gt c

theorem Frame.counts (f : Frame n p x w j k) :
    oddSteps (j+1) x + Nat.log 3 x + rank w + 1 =
      rank (w+j+1) + Nat.log 3 (orbit shortcut (j+1) x) := by
  have a := count_identity f.positive (j+1)
  have b := Palindrome.ones_sum (j+1) x
  have c := f.stop.prefix (by omega : w < w+j+1)
  have d := f.stop.last
  rw [Nat.add_assoc,Palindrome.ones_add,(Partners.halves _ _).1] at d
  rw [Nat.add_assoc w j 1]
  omega

end
end ConjectureLab.Collatz.Mismatch
