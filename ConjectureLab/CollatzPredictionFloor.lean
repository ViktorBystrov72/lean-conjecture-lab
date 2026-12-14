module

public import ConjectureLab.CollatzTernaryPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform lower bound for the number of missed digits

The bound uses the exponential upper bound on the mass of each word,
the linear number of possible prices and separation at a fixed price.
The prediction rule may depend on the root and on the entire
preceding prefix.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

open Filter

private theorem stride : ∃ R : ℕ, 0 < R ∧ factor^R < penalty := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one factor_ok.1.le factor_ok.2
  obtain ⟨R,pos,lt⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.eventually (gt_mem_nhds penalty_ok.1))).exists
  exact ⟨R,pos,lt⟩

private theorem choose_scale {R : ℕ} (small : factor^R < penalty) (K : ℕ) :
    ∃ j : ℕ, 0 < j ∧ (6*((R*j:ℕ):ℝ)+1)*3^K*factor^(R*j) ≤ penalty^j/2 := by
  let r := factor^R / penalty
  have u := penalty_ok.1
  have f := factor_ok.1
  have pos : 0 ≤ r := by unfold r; positivity
  have lt : r < 1 := (div_lt_one u).mpr small
  have h : Tendsto (fun j : ℕ => (6*((R*j:ℕ):ℝ)+1)*3^K*r^j) atTop (nhds 0) := by
    have l := tendsto_pow_const_mul_const_pow_of_lt_one 1 pos lt
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one pos lt
    have s := ((l.const_mul (6*(R:ℝ))).add t).mul_const ((3:ℝ)^K)
    simp only [mul_zero,zero_add,zero_mul,pow_one] at s
    refine s.congr' (Eventually.of_forall fun j => ?_)
    push_cast
    ring
  obtain ⟨j,hj,b⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)))).exists
  change (6*((R*j:ℕ):ℝ)+1)*3^K*r^j < 1/2 at b
  unfold r at b
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity)] at b
  exact ⟨j,hj,by rw [pow_mul]; linarith only [b]⟩

private theorem loss_lb {n j : ℕ} (hj : 0 < j) (c : Word n → ℕ)
    (small : avg n (fun w => penalty^c w) ≤ penalty^j/2) :
    (j:ℝ)/2 ≤ avg n (fun w => (c w:ℝ)) := by
  have hp := penalty_ok.1
  have b (w : Word n) :
      (j:ℝ)*penalty^j ≤ penalty^j*c w + (j:ℝ)*penalty^c w := by
    rcases le_total j (c w) with le | le
    · rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast le : (j:ℝ) ≤ c w)
        (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le
        penalty_ok.2.le le) (Nat.cast_nonneg j)).trans (le_add_of_nonneg_left (by positivity))
  have t := avg_mono b
  rw [avg_const,avg_add,avg_mul,avg_mul] at t
  apply le_of_mul_le_mul_left _ (show 0 < penalty^j by positivity)
  linarith only [t,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) j)]

/-- At some length depending only on K, every predictor makes a
positive fraction of errors in expectation, even knowing the price. -/
theorem prediction_floor :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K ≥ 3, ∃ n : ℕ, 0 < n ∧ ∀ (x : ℕ) (G : Guess),
      ε*n ≤ ∑ i ∈ range (5*n), avg n (fun w =>
        (miss G (K+i) (price w x) (endpt w x) : ℝ)) := by
  obtain ⟨R,r,h⟩ := stride
  refine ⟨1/(2*R),by positivity,fun K hk => ?_⟩
  obtain ⟨j,hj,t⟩ := choose_scale h K
  refine ⟨R*j,Nat.mul_pos r hj,fun x G => ?_⟩
  have b := loss_lb hj (fun w : Word (R*j) =>
      errors G K (5*(R*j)) (price w x) (endpt w x)) ((word_penalty G K (R*j) x hk).trans t)
  have h' : (1:ℝ)/(2*R)*(↑(R*j:ℕ)) = (j:ℝ)/2 := by
    push_cast
    field_simp
  simp only [errors,Nat.cast_sum,avg_sum] at b
  rwa [h']

end
end Routing
end ConjectureLab.Collatz
