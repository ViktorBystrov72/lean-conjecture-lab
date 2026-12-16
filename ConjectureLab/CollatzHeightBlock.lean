module

public import ConjectureLab.CollatzHeightGrid
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper and lower charges on a complete block

The two geometric series bound the sum of the logarithmic corrections
at exactly 665 odd inputs. Only the odd inputs need an upper bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

noncomputable section
open Finset Real Periods

variable {x H M k t d : ℕ}

theorem pitch_bounds : 0.00104232 ≤ pitch ∧ pitch ≤ 0.00104233 := by
  unfold pitch
  constructor <;> linarith only [log_two_gt_d9, log_two_lt_d9]

private theorem negative_series :
    ∑ i ∈ range 665, exp (-pitch)^i ≤ 665*(7222/10000)*(9999/10000) := by
  have e := geom_sum_mul (exp (-pitch)) 665
  have a : exp (-pitch)^665 = 1/2 := by
    rw [← exp_nat_mul,show ((665:ℕ):ℝ)*(-pitch) = -log 2 by unfold pitch; push_cast; ring,
      exp_neg,exp_log (by norm_num),one_div]
  rw [a] at e
  have p : 1.00104232 * exp (-pitch) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [pitch_bounds.1,add_one_le_exp pitch]
  have l := mul_le_mul_of_nonneg_left p
    (show 0 ≤ ∑ i ∈ range 665, exp (-pitch)^i from sum_nonneg fun _ _ => by positivity)
  linarith only [l,e]

theorem positive_series :
    665*(144/100) ≤ (9999/10000)^2*∑ i ∈ range 665, exp pitch^i := by
  have e := geom_sum_mul (exp pitch) 665
  have a : exp pitch^665 = 2 := by
    rw [← exp_nat_mul,show ((665:ℕ):ℝ)*pitch = log 2 by unfold pitch; push_cast; ring,
      exp_log (by norm_num)]
  rw [a] at e
  have p : (1-0.00104233) * exp pitch ≤ 1 := by
    rw [← le_div_iff₀ (exp_pos _),one_div,← exp_neg]
    linarith only [pitch_bounds.2,add_one_le_exp (-pitch)]
  have l := mul_le_mul_of_nonneg_left p
    (show 0 ≤ ∑ i ∈ range 665, exp pitch^i from sum_nonneg fun _ _ => by positivity)
  linarith only [l,e]

private theorem safety : (9999:ℝ)/10000 ≤ exp (-(1/10000)) := by
  linarith only [add_one_le_exp (-(1/10000))]

private theorem below (p : 10000 ≤ x) (q : 0 < H)
    (l : (d:ℝ)*pitch ≤ log x - log H + 1/10000) :
    9999/10000*(3*H*charge x) ≤ exp (-pitch)^d := by
  have c := charge_bounds p
  have u : 0 < x := by omega
  have v := exp_le_exp.mpr (show -(1/10000) + log H ≤ log x + d*(-pitch) by linarith only [l])
  rw [exp_add,exp_add,exp_log (by positivity),exp_log (by positivity),exp_nat_mul] at v
  have b := (mul_le_mul_of_nonneg_right safety (Nat.cast_nonneg H)).trans v
  linarith only [mul_le_mul_of_nonneg_right b c.1,
    mul_le_mul_of_nonneg_right c.2.2 (by positivity : 0 ≤ exp (-pitch)^d)]

theorem above (p : 10000 ≤ x) (q : 0 < M)
    (l : (d:ℝ)*pitch ≤ -log x + log M + 1/10000) :
    (9999/10000)^2 * exp pitch^d ≤ 3*M*charge x := by
  have c := charge_bounds p
  have u : 0 < x := by omega
  have v := exp_le_exp.mpr (show -(1/10000) + (log x + d*pitch) ≤ log M by linarith only [l])
  rw [exp_add,exp_add,exp_log (by positivity),exp_log (by positivity),exp_nat_mul] at v
  have b := (mul_le_mul_of_nonneg_right safety
    (by positivity : 0 ≤ (x:ℝ)*exp pitch^d)).trans v
  linarith only [mul_le_mul_of_nonneg_right b c.1,
    mul_le_mul_of_nonneg_right c.2.1 (by positivity : 0 ≤ exp pitch^d)]

theorem High.block (h : High H x k) (p : 2^71 ≤ H) (c : counts k x = (t,665))
    (v : OddCap M x k) :
    let E := log (orbit step k x) - log x + gap t 665
    3*H*E ≤ 665*(7222/10000) ∧ 665*(144/100) ≤ 3*M*E := by
  dsimp only
  have z : 10000 ≤ H := by omega
  obtain ⟨Y,q,e⟩ := h.inputs (by omega) c
  have bounds (i : ℕ) (a : i < 665) : H ≤ Y i ∧ Y i ≤ M := by
    obtain ⟨j,l,s,_,r,o⟩ := q i a
    rw [r] at o ⊢
    exact ⟨h j l.le,v j l o⟩
  have grid := h.grid p q
  rw [e]
  constructor
  · obtain ⟨j,a,f,b,g⟩ := grid.order
    have hi (i : ℕ) (l : i ∈ range 665) :
        9999/10000*(3*H*charge (Y i)) ≤ exp (-pitch)^(f i) := by
      have m := mem_range.mp l
      have w := bounds i m
      have r := bounds j a
      apply below (z.trans w.1) (by omega)
      linarith only [b i m, log_le_log (by positivity : (0:ℝ) < H) (Nat.cast_le.mpr r.1)]
    have u := sum_le_sum hi
    rw [g (fun i => exp (-pitch)^i),← mul_sum,← mul_sum] at u
    linarith only [u,negative_series]
  obtain ⟨j,a,f,b,g⟩ := grid.neg.order
  have lo (i : ℕ) (l : i ∈ range 665) :
      (9999/10000)^2 * exp pitch^(f i) ≤ 3*M*charge (Y i) := by
    have m := mem_range.mp l
    have w := bounds i m
    have r := bounds j a
    have y : 0 < Y j := by omega
    apply above (z.trans w.1) (by omega)
    linarith only [b i m,log_le_log (by positivity : (0:ℝ) < Y j) (Nat.cast_le.mpr r.2)]
  have u := sum_le_sum lo
  rw [← mul_sum,g (fun i => exp pitch^i),← mul_sum] at u
  exact positive_series.trans u

end
end ConjectureLab.Collatz.Returns
