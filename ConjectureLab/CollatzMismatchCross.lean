module

public import ConjectureLab.CollatzMismatchCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A prescribed crossing within the common observation budget
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

open ResidueBounds

theorem during_halves (r i x : ℕ) (a : i ≤ r) :
    orbit shortcut i (2^r*x) = 2^(r-i)*x := by
  have w : 2^r*x = 2^i*(2^(r-i)*x) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le a]
  rw [w,(Partners.halves _ _).1]

theorem halves_cost (r : ℕ) (a : 0 < x) : errorTerm r (2^r*x) = 0 := by
  rw [Joint.error_gap,gap,(Partners.halves _ _).1,(Partners.halves _ _).2,
    Nat.cast_zero,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),
    log_pow]
  ring

theorem Peak.prefix (f : Peak x p r) (a : 0 < x) (l : i ≤ r) :
    0 ≤ drift i (2^r*x) ∧ drift i (2^r*x) < log 3 := by
  have b : 0 < 2^r*x := by positivity
  have e : errorTerm i (2^r*x) = 0 := le_antisymm
    ((error_mono b l).trans_eq (halves_cost r a)) (error_nonneg b _)
  rw [drift_eq b,during_halves _ _ _ l,e]
  have g := f.best (r-i) (by have := f.index; omega)
  constructor <;> linarith only [g,(phase_bounds b).2,
    (phase_bounds (by positivity : 0 < 2^(r-i)*x)).1]

theorem Schedule.after (h : Schedule n p u q v) (o : x%2 = 1) (a : x ≤ n)
    (f : Peak x p r) (l : r < i) : gap p u < drift i (2^r*x) := by
  have b : 0 < x := by omega
  have g : errorTerm 1 x ≤ errorTerm i (2^r*x) := by
    have d := error_step r 1 (2^r*x)
    rw [halves_cost r b,(Partners.halves _ _).1,zero_add] at d
    exact d.symm.le.trans (error_mono (by positivity) l)
  have c := f.high b h.pair
  rw [drift_eq (by positivity)]
  linarith only [h.paid o a,g,c,(phase_bounds
    (shortcut_positive (by positivity : 0 < 2^r*x) i)).2]

theorem Schedule.cross (h : Schedule n p u q v) (o : x%2 = 1) (a : x ≤ n)
    (f : Peak x p r) : log 3 ≤ drift p (2^r*x) := by
  have g := h.after o a f f.index
  by_contra! w
  have e : rank p = ones p (2^r*x) := by
    rw [Palindrome.rank_iff,← Palindrome.by_ones]
    exact ⟨(good h.pair.recd).le.trans g.le,w⟩
  rw [Palindrome.by_ones,← e,record_rank h.pair.recd] at g
  exact (lt_irrefl _) g

end
end ConjectureLab.Collatz.Mismatch
