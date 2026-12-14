module

public import ConjectureLab.CollatzResidueLate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform bound for any simple segment above the cutoff
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Peaks

theorem bill_bound (h : ∀ i < t, 16384 ≤ orbit shortcut i x)
    (s : Set.InjOn (fun i => orbit shortcut i x) ↑(range t)) :
    bill t x ≤ (521/1000)*(853/1000) + 257/16382 + 1/16382 := by
  have l := levy_sum ((range t).image (fun i => orbit shortcut i x))
  rw [sum_image s] at l
  unfold bill
  apply (sum_le_sum (s:=range t) (fun i hi =>
    debit_estimate (h i (mem_range.mp hi)) (t-(i+1)))).trans
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add (add_le_add l (late_total t)) (exception_total x t)

theorem terminal (p : 8192 ≤ y) :
    log y - log ((y:ℝ)-2) ≤ 2/8190 := by
  have a : (8192:ℝ) ≤ y := by exact_mod_cast p
  have b : (0:ℝ) < y := by linarith only [a]
  have q : 0 < (y:ℝ)-2 := by linarith only [a]
  rw [← log_div b.ne' q.ne']
  apply (log_le_sub_one_of_pos (div_pos b q)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ q]
  linarith only [a]

theorem error_step (t s x : ℕ) :
    errorTerm (t+s) x = errorTerm t x + errorTerm s (orbit shortcut t x) := by
  unfold errorTerm
  rw [shortcut_orbit_add,slope_add,log_mul (slope_pos _ _).ne' (slope_pos _ _).ne']
  ring

theorem high_bound (h : ∀ i < t, 16384 ≤ orbit shortcut i x)
    (s : Set.InjOn (fun i => orbit shortcut i x) ↑(range t)) :
    errorTerm t x ≤ 461/1000 := by
  rcases t with _|t
  · norm_num [errorTerm,orbit]
  have r : 8192 ≤ orbit shortcut (t+1) x := by
    have g := h t (by omega)
    rw [shortcut_orbit_add]
    change 8192 ≤ shortcut (orbit shortcut t x)
    rw [shortcut]
    split <;> omega
  have bound (i : ℕ) (l : i ≤ t+1) : 2 < orbit shortcut i x := by
    rcases l.eq_or_lt with e|e
    · subst i
      omega
    exact lt_of_lt_of_le (by decide : 2 < 16384) (h i e)
  obtain ⟨p,u⟩ := transport bound
  have z : shifted (t+1) x ≤ x := sub_le_self _
    ((by norm_num : (0:ℝ) ≤ 2).trans (offset_floor _ _))
  unfold errorTerm
  linarith only [u,log_le_log p z,bill_bound h s,terminal r]

theorem error_eq (p : 0 < x) (h : orbit shortcut t x = 1) :
    errorTerm t x = log (Delays.residue x t (oddSteps t x)) := by
  rw [errorTerm,h,Nat.cast_one,log_one,Peaks.slope,InverseMass.gain,
    log_div (by positivity) (by positivity),log_pow,log_pow,Delays.residue_log p]
  ring

end
end ResidueBounds
end ConjectureLab.Collatz
