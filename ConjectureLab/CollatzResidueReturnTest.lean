module

public import ConjectureLab.CollatzResidueSlot
public import ConjectureLab.CollatzPeakSlopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A repeated orbit forces a fixed odd count
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Peaks

def Crossed (x s : ℕ) : Prop := x*3^oddSteps s x ≤ 2^s

theorem cross_iff_slope : Crossed x s ↔ slope s x * (x:ℝ) ≤ 1 := by
  rw [Peaks.slope,InverseMass.gain,div_mul_eq_mul_div,div_le_iff₀ (by positivity),
    one_mul,mul_comm,Crossed]
  norm_cast

theorem slot_cross (h : update x d ≤ d) : Crossed x (slot x d) :=
  (Nat.mul_le_mul_left x (Nat.pow_le_pow_right (by decide : 0 < 3) h)).trans
    (slot_lower x d)

theorem update_at_cross (h : Crossed x s) : update x (oddSteps s x) ≤ oddSteps s x :=
  oddSteps_mono (slot_le.mpr h) _

theorem crosses_iff_fixed : (∃ s, Crossed x s) ↔ ∃ d, update x d = d := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨_,fixed_after (update_at_cross h)⟩
  rintro ⟨d,h⟩
  exact ⟨_,slot_cross h.le⟩

theorem per_lap (u : orbit shortcut k y = y) (r : ℕ) :
    slope (k*r) y = slope k y ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ,Nat.add_comm,slope_add,u,ih,pow_succ']

theorem repeated_crosses (p : 0 < x) (h : ¬InjectiveOrbit x) : ∃ s, Crossed x s := by
  obtain ⟨i,k,u,w⟩ := (repeated_iff_cycle x).mp h
  have l := loop_lt (shortcut_positive p i) u w
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one (slope_pos _ _).le l
  have a := (e.const_mul (slope i x)).mul_const (x:ℝ)
  rw [mul_zero,zero_mul] at a
  obtain ⟨r,g⟩ := (a.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
  refine ⟨i+k*r,cross_iff_slope.mpr ?_⟩
  rw [slope_add,per_lap w]
  exact le_of_lt g

end
end ResidueBounds
end ConjectureLab.Collatz
