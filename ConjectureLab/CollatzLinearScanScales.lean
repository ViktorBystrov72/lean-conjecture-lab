module

public import ConjectureLab.CollatzLinearScanReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A power bound on measurements at linear source limits

Use the same depth for every start in a row. A positive
decay exponent already precludes escape. With the local gap
estimate every exponent above fifteen sixteenths suffices
to leave only bounded periods.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace LinearScan

noncomputable section

open Finset Filter Partners Periods CycleRows OddMass Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}
variable {P m : ℕ}

def scaled (m : ℕ) (q : ℝ) (j : ℕ) := ((2:ℝ)^j)^q * measured m j

def decays (m : ℕ) (q : ℝ) := Tendsto (scaled m q) atTop (nhds 0)
def bounded (m : ℕ) (q : ℝ) := ∃ C, ∀ᶠ j in atTop, scaled m q j ≤ C

theorem scaled_nonneg (m : ℕ) (q : ℝ) (j : ℕ) : 0 ≤ scaled m q j :=
  mul_nonneg (by positivity) (measured_nonneg _ _)

theorem bounded.weaken (a : bounded m q) (l : r < q) : decays m r := by
  obtain ⟨C,e⟩ := a
  have g := ((tendsto_rpow_neg_atTop (sub_pos.mpr l)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).mul_const C
  rw [zero_mul] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
    (Eventually.of_forall (scaled_nonneg _ _)) ?_
  filter_upwards [e] with j b
  have u : scaled m r j = ((2:ℝ)^j)^(-(q-r)) * scaled m q j := by
    rw [scaled,scaled,← mul_assoc,← rpow_add (by positivity),show -(q-r)+q = r by ring]
  exact u.trans_le (mul_le_mul_of_nonneg_left b (by positivity))

theorem decays.no_escape (a : decays m q) (h : 0 ≤ q) : NoEscape := by
  apply (measured_zero m).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a (measured_nonneg m)
    fun j => ?_
  exact le_mul_of_one_le_left (measured_nonneg _ _) (one_le_rpow
    (one_le_pow₀ (by norm_num)) h)

theorem small_of_rate (a : decays 12 (15/16)) : ∃ k, 4 ≤ k ∧ Small k := by
  unfold decays at a
  have g := ((a.const_mul 4096).pow 16).const_mul 8
  rw [mul_zero,zero_pow (by decide : 16 ≠ 0),mul_zero] at g
  have e : Tendsto diagnostic atTop (nhds 0) := by
    apply g.congr
    intro j
    dsimp only [diagnostic,scaled]
    rw [mul_pow,mul_pow,← rpow_mul_natCast (by positivity),
      show (15/16:ℝ)*((16:ℕ):ℝ) = ((15:ℕ):ℝ) by norm_num,rpow_natCast]
    ring
  obtain ⟨i,h⟩ := eventually_atTop.mp (e.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  exact ⟨i+4,by omega,fun j l => h j (by omega)⟩

end
end LinearScan
end ConjectureLab.Collatz
