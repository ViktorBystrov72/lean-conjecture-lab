module

public import ConjectureLab.CollatzResidueHigh
public import ConjectureLab.CollatzResidueSmallTable
public import ConjectureLab.CollatzDelayCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A strict residue bound and an exact clock given the odd count
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Delays

theorem small_error (p : 0 < x) (l : x < 16384) (h : orbit shortcut t x = 1)
    (e : ∀ i < t, 1 < orbit shortcut i x) :
    errorTerm t x ≤ log (251/200) := by
  rw [error_eq p h,residue]
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have b := small_bound p l h e
  rw [mul_left_comm (3^oddSteps t x),mul_comm (3^oddSteps t x)] at b
  exact_mod_cast b

theorem log_gap : 461/1000 + log (251/200) < log 2 := by
  have q : (401:ℝ)^186*251 < 400^187 := by
    exact_mod_cast (by decide +kernel : (401:ℕ)^186*251 < 400^187)
  have b : (401/400:ℝ)^186 < 2/(251/200) := by
    rw [pow_succ (400:ℝ) 186] at q
    rw [div_pow]
    field_simp
    linarith only [q]
  have g := log_lt_log (by positivity) b
  rw [log_pow,log_div (by norm_num : (2:ℝ) ≠ 0) (by norm_num)] at g
  have l := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<401/400)
  rw [inv_div] at l
  push_cast at g
  linarith only [l,g]

theorem first_error (c : Clock x t d) :
    errorTerm t x ≤ 461/1000 + log (251/200) := by
  have e : ∃ i, orbit shortcut i x < 16384 := ⟨t,by rw [c.path.1]; decide⟩
  let k := Nat.find e
  have low : orbit shortcut k x < 16384 := Nat.find_spec e
  have l : k ≤ t := Nat.find_min' e (by rw [c.path.1]; decide : orbit shortcut t x < 16384)
  have s : Set.InjOn (fun i => orbit shortcut i x) ↑(range k) :=
    c.simple.mono (fun _ h => range_mono l h)
  have a := high_bound (fun i u => not_lt.mp (Nat.find_min e u)) s
  have y := shortcut_positive c.pos k
  have w : orbit shortcut (t-k) (orbit shortcut k x) = 1 := by
    rw [← shortcut_orbit_add,Nat.add_sub_of_le l,c.path.1]
  have b := small_error y low w (by
    intro i u
    rw [← shortcut_orbit_add]
    exact c.before (by omega))
  have z := add_le_add a b
  rwa [← error_step,Nat.add_sub_of_le l] at z

theorem residue_lt_two (c : Clock x t d) : residue x t d < 2 := by
  have g := (first_error c).trans_lt log_gap
  rw [error_eq c.pos c.path.1,c.path.2] at g
  exact (log_lt_log_iff (by linarith only [c.lower]) (by norm_num)).mp g

/-- Existence of the first visit is assumed only through the clock.
No additional hypothesis on its residue is needed. -/
theorem exact_time (c : Clock x t d) :
    ⌈(log x+d*log 6)/log 2⌉ = (↑(t+d:ℕ) : ℤ) :=
  c.ceil_iff.mpr (residue_lt_two c)

theorem integer_window (c : Clock x t d) : x*3^d ≤ 2^t ∧ 2^t < 2*(x*3^d) := by
  have p := c.pos
  have a := c.lower
  have b := residue_lt_two c
  rw [residue,one_le_div (by positivity)] at a
  rw [residue,div_lt_iff₀ (by positivity)] at b
  exact_mod_cast And.intro a b

end
end ResidueBounds
end ConjectureLab.Collatz
