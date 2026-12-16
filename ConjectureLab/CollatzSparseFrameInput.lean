module

public import ConjectureLab.CollatzSparseFramePoint
public import ConjectureLab.CollatzSparseFrameSeparated
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Precise external statement for the polynomial argument

This premise is a restricted no-batch assertion from Sections
2.2 through 6 of the research manuscript on polynomially many
scales for varying rational forms. It is separate from the published
interval theorem. Only integral semistable points of the displayed
type are needed, with no coefficient height or exceptional space.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset Real

noncomputable section

variable {m t : ℕ}

/-- Parameters E, number of blocks, logarithmic factor, and separation ratio. -/
def precision (m : ℕ) := 2^30*m^4
def blocks (m : ℕ) := 2^72*m^8
def width (m : ℕ) := 103+Nat.clog 2 (m^13)
def ratio (m : ℕ) := 4*(blocks m)^2*precision m

def InstanceAt (m : ℕ) (s : ℝ) : Prop :=
  2^polynomialCut m ≤ s ∧ ∃ d : ℕ, 2 ≤ d ∧ d ≤ m ∧
    ∃ (L : Layout (Fin (d+1))) (x : Fin (d+1) → ℤ), Point L x s (1/(16384*(m:ℝ)))

/-- External premise. The dimension, omitted indices, all weights
and the point may change on every entry of the tuple. -/
def NoBatch : Prop :=
  ∀ m : ℕ, 2 ≤ m → ¬Batch (InstanceAt m) (ratio m) (blocks m)

/-- A weaker external premise suffices as well. Only the consequence
for dyadic real parameters is required by the application. -/
def SemistableIntervalTheorem : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ E : Finset ℕ, E.card ≤ polynomialCut m ∧
    ∀ b, Occupied (InstanceAt m) b → b ∈ E

theorem precision_spec (m : ℕ) :
    blocks m = 4096 * (precision m)^2 ∧
    polynomialCut m = 4096 * blocks m * width m := by
  unfold polynomialCut width blocks precision
  constructor <;> ring

theorem width_cap (m : ℕ) : 2 * blocks m * m * precision m ≤ 2^width m := by
  have a := Nat.le_pow_clog (by decide : 1 < 2) (m^13)
  unfold width blocks precision
  rw [pow_add]
  exact le_trans (by ring : 2 * (2^72*m^8) * m * (2^30*m^4) = 2^103*m^13).le
    (Nat.mul_le_mul_left _ a)

theorem ratio_cap (hm : 2 ≤ m) : 2 * ratio m ≤ 2^(2*width m) := by
  have e : 1 ≤ precision m := by unfold precision; exact Nat.succ_le_of_lt (by positivity)
  have h : 2 ≤ m^2 * precision m := by
    exact (hm.trans (Nat.le_self_pow (by decide) _)).trans (Nat.le_mul_of_pos_right _ e)
  rw [mul_comm 2 (width m),pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left (width_cap m) _)
  rw [ratio]
  calc
    _ = 4 * (blocks m)^2 * precision m * 2 := by ring
    _ ≤ 4 * (blocks m)^2 * precision m * (m^2 * precision m) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem NoBatch.intervals (h : NoBatch) : SemistableIntervalTheorem := by
  intro m hm
  have bound : 2 * (ratio m:ℝ) ≤ 2^(2*width m) := by exact_mod_cast ratio_cap hm
  obtain ⟨E,c,e⟩ := strips (by positivity) bound (h m hm)
  refine ⟨E,c.trans ?_,e⟩
  rw [(precision_spec m).2]
  calc
    _ = 2 * blocks m * width m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem cut_length (hm : 2 ≤ m) (cut : 2^polynomialCut m ≤ log (parameter t)) :
    2^14*m^2 ≤ t := by
  have pos : 0 < m := by omega
  have u : Nat.clog 2 (m^2) ≤ m^2 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=m^2)).le
  have high : 17*m^2 ≤ polynomialCut m := by
    unfold polynomialCut
    exact (Nat.mul_le_mul (by norm_num : 17 ≤ 2^84)
      (Nat.pow_le_pow_right pos (by decide : 2 ≤ 8))).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
  have cap : 17+Nat.clog 2 (m^2) ≤ polynomialCut m := by
    have : 4 ≤ m^2 := by exact Nat.pow_le_pow_left hm 2
    omega
  have a : 8*(2^14*m^2) ≤ 2^polynomialCut m := by
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < 2 by decide) cap)
    rw [pow_add]
    exact le_trans (by ring : 8*(2^14*m^2) = 2^17*m^2).le
      (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))
  have r : 8*((2:ℝ)^14*m^2) ≤ 2^polynomialCut m := by exact_mod_cast a
  have e := r.trans (cut.trans (log_parameter_bounds t).2)
  exact_mod_cast ((mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<8)).mp e)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
