module

public import ConjectureLab.CollatzLinearScanSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An unspecified index after which all cycles must meet the initial interval

A power bound is required only for the linear readout.
The exponent and the cutting index play different roles.
Neither the power bound nor the cutoff is computed.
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

theorem high_cover (u : CurveBounds.Sharp) (a : decays 4 q) (l : 1/2 < q) :
    ∃ k, Covered k := by
  let δ := q-1/2
  have p : 0 < δ := sub_pos.mpr l
  have r : 1-(2+δ)⁻¹ ≤ q := by
    rw [sub_le_comm,← one_div,le_div_iff₀ (by positivity)]
    unfold δ
    nlinarith [sq_nonneg (q-1/2)]
  obtain ⟨m,t⟩ := eventually_atTop.mp (u.gap_lower p)
  obtain ⟨i,s⟩ := eventually_atTop.mp
    ((show Tendsto (scaled 4 q) atTop (nhds 0) from a).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)))
  let k := 200+i+8*m^16
  refine ⟨k,fun n P h => ?_⟩
  by_contra! hi
  have b : ∀ x ∈ odds n P, 2^k ≤ x :=
    fun _ hx => hi _ (mem_filter.mp hx).1
  obtain ⟨j,e,w⟩ := choose_window h b
  have z : 8*m^16 ≤ 2^j := (by unfold k at e; omega : 8*m^16 ≤ j).trans Nat.lt_two_pow_self.le
  have v := high_obstruction h w p (t P (w.large h z) _) r
    (by have := clock_large (by unfold k at e; omega : 4 ≤ j); omega)
    (fun x hx => (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold k; omega : 200 ≤ k)).trans (hi x hx))
  linarith only [v,s j (by unfold k at e; omega)]

theorem sharp_reduction (u : CurveBounds.Sharp) (a : bounded 4 q) (l : 1/2 < q) :
    NoEscape ∧ ∃ k, Covered k ∧
      (CollatzConjecture ↔ ∀ x < 2^k, 0 < x → ReachesOne step x) := by
  let r := (q+1/2)/2
  have b := a.weaken (by unfold r; linarith : r < q)
  have e := b.no_escape (by unfold r; linarith)
  obtain ⟨k,c⟩ := high_cover u b (by unfold r; linarith)
  exact ⟨e,k,c,covered_reduction e c⟩

end
end LinearScan
end ConjectureLab.Collatz
