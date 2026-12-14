module

public import ConjectureLab.CollatzQuerySparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniformity in the target and the number of odd steps

The sparse range allows any fixed positive power saving against k.
Target 4 counts first visits at shortcut time k+2.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

open Filter
open scoped Topology

/-- The time threshold precedes both quantifiers, including that on the
unbounded target. The odd count can grow with k. -/
theorem uniform_limit {q : ℕ} (v : 0 < q) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ d y, 0 < d → d^q ≤ k^(q-1) → ¬3 ∣ y →
      |relative k d y - 1| < ε := by
  obtain ⟨L,a⟩ := exists_nat_gt (408/ε)
  rw [div_lt_iff₀ p] at a
  filter_upwards [eventually_gt_atTop (3^((2*q+6).choose 2)),eventually_ge_atTop (L^q)]
    with k h l d y pd b u
  have w : (0:ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt h
  have c : (L:ℝ)*d ≤ k := by exact_mod_cast scale_le l b v
  refine (power_error pd u v h b).trans_lt ((div_lt_iff₀ w).mpr ?_)
  have g := mul_lt_mul_of_pos_right a (show (0:ℝ) < d by exact_mod_cast pd)
  linarith only [g,mul_le_mul_of_nonneg_left c p.le]

theorem relative_limit {q : ℕ} (v : 0 < q) {D Y : ℕ → ℕ}
    (h : ∀ᶠ k : ℕ in atTop, 0 < D k ∧ (D k)^q ≤ k^(q-1) ∧ ¬3 ∣ Y k) :
    Tendsto (fun k => relative k (D k) (Y k)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  filter_upwards [h,uniform_limit v p] with k a b
  rw [Real.dist_eq]
  exact b _ _ a.1 a.2.1 a.2.2

theorem clock_limit {q : ℕ} (v : 0 < q) {D : ℕ → ℕ}
    (h : ∀ᶠ k : ℕ in atTop, 0 < D k ∧ (D k)^q ≤ k^(q-1)) :
    Tendsto (fun k => 2*3^(D k-1)*((fibre k (D k) 4).card:ℝ) / k.choose (D k))
      atTop (𝓝 1) := by
  apply relative_limit (Y := fun _ => 4) v
  exact h.mono fun _ a => ⟨a.1,a.2,by decide⟩

end
end ConjectureLab.Collatz.Census
