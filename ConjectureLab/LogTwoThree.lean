module

public import ConjectureLab.LogTwoThreeForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An elementary power bound for the linear form in log 2 and log 3

For p > 0 and u ≥ 0 the discrepancy cannot be smaller than
(2048 p)^(-74). The proof uses the explicit signed forms constructed
with nodes 8, 9 and 12. No general theorem on logarithms is used.
-/

@[expose] public section
namespace ConjectureLab
namespace LogTwoThree

private theorem Form.triangle {n p u D : ℕ} {A K : ℝ}
    (h : Form n p u D A K) :
    1 ≤ D * |K| + D * A * |diff p u| := by
  obtain ⟨z, ne, hz⟩ := h.cleared
  have one : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs ne
  rw [← hz, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at one
  have aux := abs_sub K (A * diff p u)
  rw [abs_mul, abs_of_nonneg h.lower] at aux
  apply (one.trans (mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg _))).trans
  rw [mul_add, mul_assoc]

private theorem Form.small {n p u D : ℕ} {A K : ℝ}
    (h : Form n p u D A K) (lo : 512*(p:ℝ) < 2^n) :
    2*D*|K| ≤ 1 := by
  have ds : (D:ℝ) ≤ 4^(10*n+2) := by exact_mod_cast h.size
  have c : (4:ℝ)^10 * 2 ≤ 1500^2 := by norm_num
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 1500^(2*n))
  calc
    2*D*|K| * 1500^(2*n) = 2*D*(|K| * 1500^(2*n)) := by ring
    _ ≤ 2*4^(10*n+2)*(12*(p:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ds (by norm_num)) h.bound (by positivity) (by positivity)
    _ = (4^10)^n * (384*(p:ℝ)) := by rw [pow_add, pow_mul]; ring
    _ ≤ (4^10)^n * 2^n := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 1 * 1500^(2*n) := by
      rw [← mul_pow, one_mul, pow_mul]
      exact pow_le_pow_left₀ (by positivity) c n

private theorem Form.coeff {n p u D : ℕ} {A K : ℝ}
    (h : Form n p u D A K) (hi : (2:ℝ)^n ≤ 1024*p) :
    2 * D * A ≤ (2048*(p:ℝ))^74 := by
  have ds : (D:ℝ) ≤ 4^(10*n+2) := by exact_mod_cast h.size
  calc
    2 * D * A ≤ 2*4^(10*n+2)*(136*2^(54*n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ds (by norm_num)) h.upper h.lower (by positivity)
    _ = 4352 * (2^n:ℝ)^74 := by
      rw [pow_add, show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul,
        show 2*(10*n) = n*20 by ring, show 54*n = n*54 by ring, pow_mul, pow_mul]
      ring
    _ ≤ (2:ℝ)^74 * (1024*p)^74 :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) hi _) (by positivity) (by positivity)
    _ = (2048*(p:ℝ))^74 := by rw [← mul_pow, ← mul_assoc]; norm_num

private theorem middle {p u : ℕ} (pos : 0 < p) (lo : p < 2*u) (hi : 3*u ≤ 2*p) :
    1 ≤ (2048*(p:ℝ))^74 * |diff p u| := by
  have pp : (1:ℝ) ≤ p := by exact_mod_cast pos
  obtain ⟨r, low, high⟩ := exists_nat_pow_near (by linarith : (1:ℝ) ≤ 512*p)
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨D, A, K, h⟩ := form (r+1) p u lo hi
  have le : (2:ℝ)^(r+1) ≤ 1024*p := by rw [pow_succ]; linarith
  have bound := mul_le_mul_of_nonneg_right (h.coeff le) (abs_nonneg (diff p u))
  linarith only [bound, h.triangle, h.small high]


private theorem far {p u : ℕ} (pos : 0 < p) (outer : 2*u ≤ p ∨ 2*p < 3*u) :
    1 ≤ 27 * |diff p u| := by
  have pp : (1:ℝ) ≤ p := by exact_mod_cast pos
  have lp := Real.log_pos (by norm_num : (1:ℝ) < 3)
  rcases outer with h | h
  · have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/12)
    rw [Real.log_div (by norm_num) (by norm_num)] at l
    have low : 1/4 ≤ 2*Real.log 2 - Real.log 3 := by linarith only [l, node_logs.2]
    have scaled := mul_le_mul pp low (by norm_num) (by positivity)
    have le := mul_le_mul_of_nonneg_right (by exact_mod_cast h : 2*(u:ℝ) ≤ p) lp.le
    have g := le_abs_self (diff p u)
    unfold diff at *
    linarith only [le, scaled, g]
  have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8/9)
  rw [Real.log_div (by norm_num) (by norm_num)] at l
  have low : 1/9 ≤ 2*Real.log 3 - 3*Real.log 2 := by linarith only [l, node_logs.1]
  have scaled := mul_le_mul pp low (by norm_num) (by positivity)
  have le := mul_le_mul_of_nonneg_right (by exact_mod_cast h.le : 2*(p:ℝ) ≤ 3*u) lp.le
  have g := neg_le_abs (diff p u)
  unfold diff at *
  linarith only [le, scaled, g]

/-- A uniform lower bound including p = 1 and u = 0. -/
theorem lower_bound {p : ℕ} (pos : 0 < p) (u : ℕ) :
    1 ≤ (2048*(p:ℝ))^74 * |diff p u| := by
  by_cases h : p < 2*u ∧ 3*u ≤ 2*p
  · exact middle pos h.1 h.2
  have pp : (1:ℝ) ≤ p := by exact_mod_cast pos
  apply (far (u := u) pos (by omega)).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact le_trans (by norm_num : (27:ℝ) ≤ 2048^74) (pow_le_pow_left₀ (by norm_num) (by linarith) _)

end LogTwoThree
end ConjectureLab
