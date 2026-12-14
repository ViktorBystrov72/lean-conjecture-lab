module

public import ConjectureLab.CollatzDescentPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Summability at the smaller moment's growth factor

The total decrease of the normalized potential controls the
whole series, including its endpoint. A separate geometric
estimate suffices above that factor.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

def cost (q L : ℝ) (k : ℕ) := mass q k / L^k

theorem cost_pos (p : 0 < L) (q : ℝ) (k : ℕ) : 0 < cost q L k :=
  div_pos (mass_pos _ _) (by positivity)

theorem cost_above (p : 0 ≤ s) (h : s ≤ q) (l : factor s < L) :
    Summable (cost q L) := by
  have a := factor_pos s
  have b := a.trans l
  refine Summable.of_nonneg_of_le (fun k => (cost_pos b _ _).le) ?_
    (summable_geometric_of_lt_one (div_nonneg a.le b.le) ((div_lt_one b).mpr l))
  intro k
  rw [cost,div_pow]
  exact div_le_div_of_nonneg_right (mass_le p h k) (by positivity)

def charge (q s : ℝ) := (2-factor s)*fee q s / factor s

theorem charge_pos (p : 0 ≤ s) (h : s < q) (l : factor s < 2) : 0 < charge q s :=
  div_pos (mul_pos (sub_pos.mpr l) (fee_pos p h)) (factor_pos _)

theorem pay (p : 0 ≤ s) (h : s < q) (k : ℕ) :
    charge q s * cost q (factor s) k ≤
      reserve q s k / factor s ^ k - reserve q s (k+1) / factor s ^ (k+1) := by
  have a := factor_pos s
  rw [charge,cost,pow_succ]
  field_simp
  linarith only [reserve_step p h k]

theorem cost_bound (p : 0 ≤ s) (h : s < q) (l : factor s < 2) (n : ℕ) :
    ∑ k ∈ range n, cost q (factor s) k ≤ (1-fee q s)/charge q s := by
  rw [le_div_iff₀ (charge_pos p h l),mul_comm,mul_sum]
  refine (sum_le_sum (fun k _ => pay p h k)).trans ?_
  rw [sum_range_sub',reserve_zero,pow_zero,div_one]
  exact sub_le_self _ (div_nonneg (reserve_nonneg p h _) (pow_nonneg (factor_pos _).le _))

theorem cost_at (p : 0 ≤ s) (h : s < q) (l : factor s < 2) :
    Summable (cost q (factor s)) :=
  summable_of_sum_range_le (fun k => (cost_pos (factor_pos _) _ k).le) (cost_bound p h l)

theorem cost_total (p : 0 ≤ s) (h : s < q) (l : factor s < 2) :
    ∑' k, cost q (factor s) k ≤ (1-fee q s)/charge q s :=
  (cost_at p h l).tsum_le_of_sum_range_le (cost_bound p h l)

end
end Descent
end ConjectureLab.Collatz
