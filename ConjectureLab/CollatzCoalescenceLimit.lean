module

public import ConjectureLab.CollatzCoalescenceSparse
import Mathlib.Tactic.Linarith

/-!
# Uniform limits and the intrinsic number of minimal prefixes
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Filter
open scoped Topology

noncomputable section

variable {L h p q : ℕ}

theorem uniform_windows (c : Cut L h p) (v : 0 < q) {ε : ℝ} (a : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ d y, 0 < d → d^q ≤ k^(q-1) → ¬3 ∣ y →
      |normalized L p k d y - (seeds L h p).card| < ε := by
  obtain ⟨N,w⟩ := exists_nat_gt ((constant L h p:ℝ)/ε)
  rw [div_lt_iff₀ a] at w
  filter_upwards [eventually_gt_atTop (3^((2*q+6).choose 2)),eventually_ge_atTop (N^q),
    eventually_ge_atTop h] with k t b l d y e z u
  have r : Range k d q := ⟨e,v,t,z⟩
  refine (sparse_windows c l r u).trans_lt ((div_lt_iff₀ r.time_pos).mpr ?_)
  have f : (N:ℝ)*d ≤ k := by exact_mod_cast scale_le b z v
  have g := mul_lt_mul_of_pos_right w (show (0:ℝ) < d by exact_mod_cast e)
  linarith only [g,mul_le_mul_of_nonneg_left f a.le]

theorem window_limit (c : Cut L h p) (v : 0 < q) {D Y : ℕ → ℕ}
    (w : ∀ᶠ k : ℕ in atTop, 0 < D k ∧ (D k)^q ≤ k^(q-1) ∧ ¬3 ∣ Y k) :
    Tendsto (fun k => normalized L p k (D k) (Y k)) atTop (𝓝 ((seeds L h p).card:ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε a
  filter_upwards [w,uniform_windows c v a] with k e f
  rw [Real.dist_eq]
  exact f _ _ e.1 e.2.1 e.2.2

theorem one_limit (c : Cut L h p) :
    Tendsto (fun k => normalized L p k 1 4) atTop (𝓝 ((seeds L h p).card:ℝ)) :=
  window_limit (D:=fun _ => 1) (Y:=fun _ => 4) c (by decide : 0 < 1)
    (Eventually.of_forall fun k => ⟨by decide,by simp,by decide⟩)

theorem same_number {g : ℕ} (c : Cut L h p) (b : Cut L g p) :
    (seeds L h p).card = (seeds L g p).card :=
  by exact_mod_cast tendsto_nhds_unique (one_limit c) (one_limit b)

def multiplicity (L : ℕ) := (seeds L (horizon (minimum L)) (minimum L)).card

theorem multiplicity_pos (L : ℕ) : 0 < multiplicity L :=
  Finset.card_pos.mpr (minimum_nonempty L)

theorem intrinsic (L : ℕ) (v : 0 < q) {D Y : ℕ → ℕ}
    (w : ∀ᶠ k : ℕ in atTop, 0 < D k ∧ (D k)^q ≤ k^(q-1) ∧ ¬3 ∣ Y k) :
    Tendsto (fun k => normalized L (minimum L) k (D k) (Y k)) atTop (𝓝 (multiplicity L:ℝ)) :=
  window_limit (minimum_cut L) v w

end

end ConjectureLab.Collatz.Coalescence
