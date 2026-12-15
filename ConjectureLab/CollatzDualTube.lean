module

public import ConjectureLab.CollatzDualSeparate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common prefix of readings for every start in a prescribed interval
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

def close (t d r x : ℕ) : Prop := ∀ j ≤ d,
  3^d*orbit grow j x ≤ 2^t*3^j+r ∧ 2^t*3^j ≤ 3^d*orbit grow j x+r

theorem threshold (p : 0 < x) (s a d : ℕ) :
    reading x a < s ↔
    16*(3^d*orbit grow (a-2) x) < 2^s*3^(d+(2-a)) := by
  have l : 0 < 16*orbit grow (a-2) x / 3^(2-a) := by
    have c := grows p (a-2)
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.sub_le 2 a)
    apply Nat.div_pos _ (by positivity)
    norm_num at h
    omega
  rw [reading,Nat.log_lt_iff_lt_pow (by decide) l.ne',
    Nat.div_lt_iff_lt_mul (by positivity),pow_add,
    show 16*(3^d*orbit grow (a-2) x) = 3^d*(16*orbit grow (a-2) x) by ring,
    show 2^s*(3^d*3^(2-a)) = 3^d*(2^s*3^(2-a)) by ring]
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < (3:ℕ)^d)).symm

theorem window_lt (p : 0 < x) (c : close t d r x) (l : (3^(d+2)+1)*r < 2^t)
    (b : a < d+2) (s : ℕ) :
    reading x a < s ↔ 2^(t+4)*3^(a-2) < 2^s*3^(d+(2-a)) := by
  rw [threshold p s a d]
  obtain ⟨u,g⟩ := c (a-2) (by omega)
  apply stable (by omega) (r:=16*r)
  · have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show d+(2-a) ≤ d+2 by omega)
    rw [pow_add 2 t]
    norm_num
    linarith only [Nat.mul_le_mul_right r h,l]
  · rw [pow_add]
    norm_num
    linarith only [u]
  rw [pow_add]
  norm_num
  linarith only [g]

theorem common (p : 0 < x) (q : 0 < y) (c : close t d r x) (e : close t d r y)
    (l : (3^(d+2)+1)*r < 2^t) (b : a < d+2) : reading x a = reading y a := by
  have u (s : ℕ) := (window_lt p c l b s).trans (window_lt q e l b s).symm
  exact le_antisymm (le_of_not_gt fun z => lt_irrefl _ ((u _).mpr z))
    (le_of_not_gt fun z => lt_irrefl _ ((u _).mp z))

end
end ConjectureLab.Collatz.BinaryReadings
