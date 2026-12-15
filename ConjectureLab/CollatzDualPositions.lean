module

public import ConjectureLab.CollatzDualGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The positions of all leading ones, including the initial finite segment
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

def OneAt (x i t : ℕ) : Prop := ones t x = i ∧ bit (orbit shortcut t x) = 0

theorem at_iff :
    OneAt x i t ↔ ones t x ≤ i ∧ i < ones (t+1) x := by
  have := ones_step t x
  unfold OneAt
  omega

theorem monotone (x : ℕ) : Monotone (fun t => ones t x) := by
  intro i j l
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  simp only [ones_add,Nat.le_add_right]

theorem OneAt.unique (h : OneAt x i t) (g : OneAt x i s) : t=s := by
  rw [at_iff] at h g
  exact le_antisymm (le_of_not_gt fun z => g.2.not_ge ((monotone x z).trans h.1))
    (le_of_not_gt fun z => h.2.not_ge ((monotone x z).trans g.1))

def position (x a : ℕ) := Nat.log 2 (orbit grow a x)

theorem position_lt (p : 0 < x) (t a : ℕ) :
    position x a < t ↔ Nat.log 3 x+a < ones t x := by
  rw [position,Nat.log_lt_iff_lt_pow (by decide) (grows p a).ne',smaller p]

theorem restored (p : 0 < x) (a t : ℕ) :
    OneAt x (Nat.log 3 x+a) t ↔ position x a = t := by
  rw [at_iff,← not_lt,← position_lt p,← position_lt p]
  omega

theorem initial_lt (p : 0 < x) (l : i ≤ Nat.log 3 x) (t : ℕ) :
    Nat.log 2 (x / 3^(Nat.log 3 x-i)) < t ↔ i < ones t x := by
  let b := Nat.log 3 x-i
  have a : 0 < x/3^b := Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 3)
    (Nat.sub_le _ _) |>.trans (Nat.pow_log_le_self 3 p.ne')) (by positivity)
  have f : x / 3^b / 2^t = orbit shortcut t x / 3^(oddSteps t x+b) := by
    rw [Nat.div_div_eq_div_mul,mul_comm,← Nat.div_div_eq_div_mul,
      (shortcut_digit_split t x).2.2,Nat.div_div_eq_div_mul,← pow_add]
  change Nat.log 2 (x/3^b) < t ↔ _
  rw [Nat.log_lt_iff_lt_pow (by decide) a.ne',← Nat.div_eq_zero_iff_lt (by positivity),f,
    Nat.div_eq_zero_iff_lt (by positivity),
    ← Nat.log_lt_iff_lt_pow (by decide) (shortcut_positive p t).ne']
  have := raw p t
  unfold b
  omega

theorem initial (p : 0 < x) (l : i ≤ Nat.log 3 x) (t : ℕ) :
    OneAt x i t ↔ Nat.log 2 (x / 3^(Nat.log 3 x-i)) = t := by
  rw [at_iff,← not_lt,← initial_lt p l,← initial_lt p l]
  omega

end
end ConjectureLab.Collatz.BinaryReadings
