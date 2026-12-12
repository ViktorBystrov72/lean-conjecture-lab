module

public import ConjectureLab.CollatzChoiceRays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite additive costs and two alternatives at infinity

Use a local cost 1/(x+1). With both deletions allowed the optimal
finite-horizon values either diverge at every fixed input or tend to
zero as the input grows, uniformly over the horizon.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices
open Finset

noncomputable def toll (n : ℕ) : ℝ := 1 / (n+1 : ℝ)

theorem toll_pos (n : ℕ) : 0 < toll n := by unfold toll; positivity

noncomputable def cost : ℕ → ℕ → ℝ
  | 0, _ => 0
  | t+1, n => toll n + min (cost t (n/3)) (min (cost t (n/2)) (cost t (shortcut n)))

theorem cost_succ (t n : ℕ) : cost t n ≤ cost (t+1) n := by
  induction t generalizing n with
  | zero => simp [cost, (toll_pos n).le]
  | succ t ih =>
    conv_lhs => rw [cost]
    conv_rhs => rw [cost]
    exact add_le_add le_rfl (min_le_min (ih _) (min_le_min (ih _) (ih _)))

theorem cost_step (t : ℕ) {x y : ℕ} (h : Allowed x y ∨ y = x/3) :
    cost (t+1) x ≤ toll x + cost t y := by
  rw [cost]
  refine add_le_add le_rfl ?_
  rcases h with (rfl | ⟨odd, rfl⟩) | rfl
  · exact min_le_of_right_le (min_le_left _ _)
  · exact min_le_of_right_le (min_le_of_right_le (by simp [shortcut, odd]))
  · exact min_le_left _ _

theorem ray_cost {n : ℕ} {g : ℕ → ℕ} (h : Ray n g) (t : ℕ) :
    cost t n ≤ ∑ i ∈ range t, 1 / ((g i : ℝ)+1) := by
  induction t generalizing n g with
  | zero => simp [cost]
  | succ t ih =>
    have first : Allowed n (g 1) := by rw [← h.1]; exact h.2.1 0
    apply le_trans (cost_step t (.inl first))
    rw [sum_range_succ', add_comm _ (1 / _), h.1]
    refine add_le_add le_rfl ?_
    simpa only [Nat.add_comm 1] using ih (h.shift 1)

/-- Division steps telescope, uniformly even when the horizon is
shorter than the number of divisions. -/
theorem cost_div (t x b : ℕ) (hb : b = 2 ∨ b = 3) (pos : 0 < x/b) :
    cost t x + 2*toll x ≤ cost t (x/b) + 2*toll (x/b) := by
  have step : Allowed x (x/b) ∨ x/b = x/3 := by
    rcases hb with rfl | rfl
    · exact .inl (.inl rfl)
    · exact .inr rfl
  have scale : 3*toll x ≤ 2*toll (x/b) := by
    unfold toll
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have bound : 3*(x/b+1) ≤ 2*(x+1) := by rcases hb with rfl | rfl <;> omega
    simp only [mul_one]
    exact_mod_cast bound
  linarith only [cost_succ t x, cost_step t step, scale]

theorem cost_pow (t x b i : ℕ) (hb : b = 2 ∨ b = 3) (pos : 0 < x/b^i) :
    cost t x + 2*toll x ≤ cost t (x/b^i) + 2*toll (x/b^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at pos ⊢
    exact (ih (pos.trans_le (Nat.div_le_self _ _))).trans (cost_div t _ _ hb pos)

theorem cost_truncate (t x i j : ℕ) (pos : 0 < x/(2^i * 3^j)) :
    cost t x + 2*toll x ≤ cost t (x/(2^i * 3^j)) + 2*toll (x/(2^i * 3^j)) := by
  rw [← Nat.div_div_eq_div_mul] at pos ⊢
  exact (cost_pow t x 2 i (.inl rfl) (pos.trans_le (Nat.div_le_self _ _))).trans
    (cost_pow t _ 3 j (.inr rfl) pos)


theorem ForceBounded.routes (h : ForceBounded) (n : ℕ) :
    ∃ B, ∀ t y, Route t n y → y ≤ B := by
  let cap := fun r => Classical.choose (h r)
  refine ⟨(range (n+1)).sup cap, fun t y p => ?_⟩
  obtain ⟨j, path⟩ := p.normal
  have small : n / 3^j ∈ range (n+1) := mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self _ _))
  exact le_trans (Classical.choose_spec (h _) y ⟨t, path⟩) (le_sup (f := cap) small)

theorem cost_lower {B n : ℕ} (bound : ∀ j y, Route j n y → y ≤ B) (t : ℕ) :
    t * toll B ≤ cost t n := by
  induction t generalizing n with
  | zero => simp [cost]
  | succ t ih =>
    have le : toll B ≤ toll n := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right (bound 0 n (.start n)) 1
    have next (y : ℕ) {s : ℕ} (p : Route s n y) : t * toll B ≤ cost t y :=
      ih fun _ _ q => bound _ _ (route_append p q)
    rw [cost, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add le (le_min (next _ (.ternary (.start _)))
      (le_min (next _ (.binary (.start _) (.inl rfl)))
        (next _ (.binary (.start _) (shortcut_allowed _)))))

theorem ForceBounded.expensive (h : ForceBounded) (x : ℕ) (C : ℝ) :
    ∃ t, C < cost t x := by
  obtain ⟨_, b⟩ := h.routes x
  obtain ⟨t, ht⟩ := exists_nat_gt (C / toll _)
  exact ⟨t, ((div_lt_iff₀ (toll_pos _)).mp ht).trans_le (cost_lower b t)⟩

theorem uniform_cheap (h : ¬ ForceBounded) {ε : ℝ} (pos : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ t, cost t n < ε := by
  obtain ⟨x, bad⟩ := not_forall.mp h
  obtain ⟨g, ray⟩ := (ray_iff x).mpr bad
  obtain ⟨M, hm⟩ := exists_nat_gt (4/ε)
  obtain ⟨k, high, small⟩ := ((Filter.eventually_ge_atTop M).and
    (tailCost_tends.eventually (gt_mem_nhds (half_pos pos)))).exists
  obtain ⟨y, hy, f, r, b⟩ := ray.tail k
  have hi : M ≤ y := high.trans (Nat.lt_two_pow_self.le.trans hy)
  have yp : 0 < y := (by positivity : 0 < 2^k).trans_le hy
  have tiny : 2*toll y < ε/2 := by
    have hM : 4 < (M : ℝ)*ε := (div_lt_iff₀ pos).mp hm
    have hY : (M : ℝ) ≤ y := by exact_mod_cast hi
    unfold toll
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hY pos.le]
  obtain ⟨N, hN⟩ := smooth_prefix y yp
  refine ⟨N, fun n hn t => ?_⟩
  obtain ⟨i, j, eq⟩ := hN n hn
  have step := cost_truncate t n i j (by rwa [eq])
  rw [eq] at step
  have cheap := (ray_cost r t).trans (b t)
  change tailCost k < ε/2 at small
  linarith only [step, cheap, small, tiny, toll_pos n]

/-- Testing at one fixed budget at unboundedly many starts suffices. -/
theorem forceBounded_iff_cost :
    ForceBounded ↔ ∀ N, ∃ n ≥ N, ∃ t, 1 < cost t n := by
  refine ⟨fun h N => ⟨N, le_rfl, h.expensive N 1⟩, fun test => ?_⟩
  by_contra bad
  obtain ⟨N, cheap⟩ := uniform_cheap bad (by norm_num : (0 : ℝ) < 1)
  obtain ⟨n, hn, t, gt⟩ := test N
  exact (not_lt_of_ge (cheap n hn t).le) gt

end Choices
end ConjectureLab.Collatz
