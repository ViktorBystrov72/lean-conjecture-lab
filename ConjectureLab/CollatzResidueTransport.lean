module

public import ConjectureLab.CollatzResidueOffsets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Transporting the shifted logarithm along one orbit
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Peaks

def shifted (k x : ℕ) := (x:ℝ) - offset k x

def debit (k x : ℕ) := fee k x / ((x:ℝ) - 2)

def bill (t x : ℕ) :=
  ∑ i ∈ range t, debit (t-(i+1)) (orbit shortcut i x)

/-- Logarithm of the multiplicative correction on a shortcut path. -/
def errorTerm (t x : ℕ) :=
  log (orbit shortcut t x) - log (slope t x) - log x

theorem shifted_step (x k : ℕ) :
    shifted k (shortcut x) = slope 1 x * (shifted (k+1) x + fee k x) := by
  rw [shifted,shifted,offset,pull,fee,lost,Peaks.slope,InverseMass.gain,oddSteps]
  by_cases e : x%2=0
  · have m : (2:ℝ)*shortcut x=x := by
      exact_mod_cast (show 2*shortcut x=x by rw [shortcut,ite_eq_left e]; omega)
    simp only [e,ite_true,oddSteps,add_zero,pow_zero,pow_one]
    linarith only [m]
  have m : (2:ℝ)*shortcut x=3*x+1 := by
    exact_mod_cast (show 2*shortcut x=3*x+1 by rw [shortcut,ite_eq_right e]; omega)
  simp only [e,ite_false,oddSteps,zero_add,pow_one]
  linarith only [m,balance (offset k (shortcut x))]

theorem positive_charge (h : 0 < fee k x) : offset (k+1) x = 2 := by
  rw [fee,lost,charge] at h
  rw [offset,pull,back]
  split at h
  · exact False.elim (lt_irrefl _ h)
  rename_i e
  rw [ite_eq_right e]
  rcases lt_max_iff.mp h with a|a
  · exact False.elim (lt_irrefl _ a)
  exact max_eq_left (by linarith only [a])

theorem shifted_pos (p : 2 < x) (h : 0 < shifted k (shortcut x)) :
    0 < shifted (k+1) x := by
  rcases (fee_nonneg k x).eq_or_lt with a|a
  · rw [shifted_step,← a,add_zero] at h
    exact pos_of_mul_pos_right h (slope_pos 1 x).le
  rw [shifted,positive_charge a]
  exact sub_pos.mpr (by exact_mod_cast p)

theorem charge_ratio (p : 2 < x) (h : 0 < shifted k (shortcut x)) :
    log (shifted k (shortcut x)) - log (slope 1 x) - log (shifted (k+1) x) ≤
      debit k x := by
  have q := shifted_pos p h
  have z := slope_pos 1 x
  have a : 0 < shifted (k+1) x + fee k x := add_pos_of_pos_of_nonneg q (fee_nonneg _ _)
  rw [shifted_step,log_mul z.ne' a.ne',add_sub_cancel_left,← log_div a.ne' q.ne']
  apply (log_le_sub_one_of_pos (div_pos a q)).trans
  rw [add_div,div_self q.ne',add_sub_cancel_left,debit]
  rcases (fee_nonneg k x).eq_or_lt with e|e
  · simp only [← e,zero_div,le_refl]
  rw [shifted,positive_charge e]

theorem bill_step (t x : ℕ) : bill (t+1) x = bill t (shortcut x) + debit t x := by
  rw [bill,bill,sum_range_succ']
  simp only [orbit,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]

theorem transport (h : ∀ i ≤ t, 2 < orbit shortcut i x) :
    0 < shifted t x ∧
      log ((orbit shortcut t x : ℝ)-2) - log (slope t x) - log (shifted t x) ≤ bill t x := by
  induction t generalizing x with
  | zero =>
    have p : (2:ℝ) < x := by exact_mod_cast (show 2 < x from h 0 le_rfl)
    simp [shifted,bill,orbit,offset,p]
  | succ t ih =>
    have p : 2 < x := h 0 (by omega)
    obtain ⟨q,w⟩ := ih (x:=shortcut x) fun i l => h (i+1) (by omega)
    refine ⟨shifted_pos p q,?_⟩
    rw [bill_step,orbit,Nat.add_comm t 1,slope_add,log_mul (slope_pos _ _).ne'
      (slope_pos _ _).ne']
    change log ((orbit shortcut t (shortcut x) : ℝ)-2) -
      (log (slope 1 x)+log (slope t (shortcut x))) - log (shifted (1+t) x) ≤ _
    rw [Nat.add_comm 1 t]
    linarith only [w,charge_ratio p q]

end
end ResidueBounds
end ConjectureLab.Collatz
