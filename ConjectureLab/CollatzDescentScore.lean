module

public import ConjectureLab.CollatzDescentMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite test for all starts of bounded binary length

A permanent minimum forces a contribution in its own block,
whether tested explicitly, covered by the slope count or still
beyond the last block. The implication needs no restriction
on the time parameter.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

theorem floor_block (h : FixedFloor x) (t : ℕ) :
    (survivors t (Nat.log 2 x)).Nonempty := by
  have p := Nat.pow_log_le_self 2 (by have := h.1; omega : x ≠ 0)
  have a := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  rw [pow_succ] at a
  refine ⟨x - 2^Nat.log 2 x,survivor_iff.mpr ⟨by omega,?_⟩⟩
  rw [Nat.add_sub_of_le p]
  exact ⟨h.1,fun i _ => h.2 i⟩

theorem floor_band (h : FixedFloor x) (k t : ℕ) :
    1 / (4:ℝ)^(Nat.log 2 x) ≤ band k t (Nat.log 2 x) := by
  rw [band]
  split
  · have p : 1 ≤ (survivors t (Nat.log 2 x)).card := card_pos.mpr (floor_block h t)
    exact div_le_div_of_nonneg_right (by exact_mod_cast p) (by positivity)
  exact untested_lower _

theorem envelope_lower (n : ℕ) : 1 / (4:ℝ)^n ≤ envelope n := by
  rw [envelope,← one_pow n,← div_pow]
  exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (1:ℝ)/4 ≤ 31/64) n).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem floor_score (h : FixedFloor x) (k n t : ℕ) :
    1 / (4:ℝ)^(Nat.log 2 x) ≤ score k n t := by
  rw [score]
  rcases lt_or_ge (Nat.log 2 x) n with a|a
  · exact (floor_band h k t).trans ((single_le_sum (fun i _ => band_nonneg k t i)
      (mem_range.mpr a)).trans (le_add_of_nonneg_right (envelope_pos _).le))
  refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun i _ => band_nonneg _ _ i))
  exact (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) a)).trans (envelope_lower n)

theorem score_certificate (h : score k n t < 1 / (4:ℝ)^b) (p : 0 < x)
    (l : x < 2^(b+1)) : ReachesOne step x := by
  by_contra e
  obtain ⟨y,le,u⟩ := fixed_below p e
  have f : Nat.log 2 y ≤ b := by
    have g := Nat.pow_log_le_self 2 (by have := u.1; omega : y ≠ 0)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((g.trans le).trans_lt l))
  exact h.not_ge ((one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) f)).trans (floor_score u _ _ _))

end
end Descent
end ConjectureLab.Collatz
