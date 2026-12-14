module

public import ConjectureLab.CollatzContactFilter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A local Diophantine obstruction at the least counterexample
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem LeastMiss.stays (w : LeastMiss x) (t : ℕ) : x ≤ orbit shortcut t x :=
  w.cheapest t 0 (at_start _) le_rfl

theorem LeastMiss.closeness (w : LeastMiss x)
    (p : Path t j x y) (q : Path s i z y) :
    log (gain s i) - log (gain t j) ≤ j/(3*(x:ℝ)) := by
  have v := LinearScan.image_bound w.pos w.stays j
  rw [Frontier.image_of_path p,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at v
  have l : x ≤ z := w.cheapest t i
    (show Path s i z (orbit shortcut t x) from ⟨q.1.trans p.1.symm,q.2⟩) le_rfl
  have a : gain s i * x ≤ gain t j * exp (j/(3*(x:ℝ)))*x := by
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) (gain_pos s i).le).trans
      ((gain_bound q).trans ?_)
    rw [gain,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [v]
  have g := log_le_log (gain_pos s i) (le_of_mul_le_mul_right a
    (by exact_mod_cast w.pos : (0:ℝ) < x))
  rw [log_mul (gain_pos _ _).ne' (exp_pos _).ne',log_exp] at g
  linarith only [g]

theorem log_gain (t j : ℕ) : log (gain t j) = j*log 3-t*log 2 := by
  rw [gain,log_div (by positivity) (by positivity),log_pow,log_pow]

theorem small_log (a : gain t j < gain s i)
    (b : log (gain s i)-log (gain t j) < log 2) :
    (t < s ∧ j < i) ∨ (s < t ∧ i < j) := by
  have e := log_lt_log (gain_pos _ _) a
  rw [log_gain,log_gain] at e b
  have r : (0:ℝ) < log 2 := log_pos (by norm_num)
  have g : (log 2:ℝ) < log 3 := log_lt_log (by norm_num) (by norm_num)
  have v := r.trans g
  rcases lt_trichotomy s t with l|l|l
  · right
    refine ⟨l,?_⟩
    by_contra! p
    have c : (s:ℝ)+1 ≤ t := by exact_mod_cast l
    linarith only [b,mul_le_mul_of_nonneg_right c r.le,
      mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr p) v.le]
  · subst s
    have f : j < i := by
      by_contra! u
      linarith only [e,mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr u) v.le]
    have c : (j:ℝ)+1 ≤ i := by exact_mod_cast f
    linarith only [b,g,mul_le_mul_of_nonneg_right c v.le]
  left
  refine ⟨l,?_⟩
  by_contra! u
  linarith only [e,mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr u) v.le,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr l.le) r.le]

theorem close_pair (a : gain t j < gain s i)
    (b : log (gain s i)-log (gain t j) < log 2) :
    ∃ p u, 0 < p ∧ (s+p=t ∨ t+p=s) ∧
      |LogTwoThree.diff p u| = log (gain s i) - log (gain t j) := by
  have e := sub_pos.mpr (log_lt_log (gain_pos _ _) a)
  rcases small_log a b with ⟨l,q⟩ | ⟨l,q⟩
  · refine ⟨s-t,i-j,Nat.sub_pos_of_lt l,Or.inr (Nat.add_sub_of_le l.le),?_⟩
    rw [show LogTwoThree.diff (s-t) (i-j) = -(log (gain s i)-log (gain t j)) by
      rw [LogTwoThree.diff,Nat.cast_sub l.le,Nat.cast_sub q.le,log_gain,log_gain]
      ring,abs_neg,abs_of_pos e]
  refine ⟨t-s,j-i,Nat.sub_pos_of_lt l,Or.inl (Nat.add_sub_of_le l.le),?_⟩
  rw [show LogTwoThree.diff (t-s) (j-i) = log (gain s i)-log (gain t j) by
    rw [LogTwoThree.diff,Nat.cast_sub l.le,Nat.cast_sub q.le,log_gain,log_gain]
    ring,abs_of_pos e]

end
end Contacts
end ConjectureLab.Collatz
