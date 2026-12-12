module

public import ConjectureLab.LogTwoThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.LogTwoThreeRatio

/-!
# A smaller exponent for the log 2 and log 3 discrepancy

Use n = 3t - 1 in the signed integral, and the denominator for
30t. Increasing t by one leaves a factor of 34000 to spare in
the error while the coefficient grows at most as 34000^14.
-/

@[expose] public section
namespace ConjectureLab
namespace LogTwoThree
open Finset

private def base : ℕ := 323 * growth

private theorem base_pos : 0 < (base:ℝ) := by
  exact_mod_cast (by decide : 0 < base)

private theorem bases :
    (base:ℝ)*34000 ≤ 1500^6 ∧ (base:ℝ)*2^162 ≤ 34000^14 := by
  exact_mod_cast (by decide +kernel :
    base*34000 ≤ 1500^6 ∧ base*2^162 ≤ 34000^14)

private theorem choose_form {p u : ℕ} (lo : p < 2*u) (hi : 3*u ≤ 2*p) (r : ℕ) :
    ∃ D A K, Form (3*r+2) p u D A K ∧ (D:ℝ) ≤ 323^5 * (base:ℝ)^(r+1) := by
  obtain ⟨E,ep,eb,clr⟩ := sharp_denominator (r+1)
  have both : ∃ D : ℕ, 0 < D ∧ D ≤ 4^(10*(3*r+2)+2) ∧ Clears D (10*(3*r+2)+2) ∧ D ≤ E := by
    rcases le_total E (4^(10*(3*r+2)+2)) with h | h
    · exact ⟨E,ep,h,fun k kp hk => clr k kp (by omega),le_rfl⟩
    obtain ⟨D,dp,db,c⟩ := denominator (10*(3*r+2)+2)
    exact ⟨D,dp,db,c,db.trans h⟩
  obtain ⟨D,dp,db,c,le⟩ := both
  obtain ⟨A,K,f⟩ := form_of_clears _ p u lo hi dp db c
  exact ⟨D,A,K,f,by exact_mod_cast le.trans eb⟩

private theorem small_error {p u r D : ℕ} {A K : ℝ} (h : Form (3*r+2) p u D A K)
    (db : (D:ℝ) ≤ 323^5 * (base:ℝ)^(r+1))
    (lo : 24*323^5*1500^2*(p:ℝ) ≤ 34000^(r+1)) :
    2*D*|K| ≤ 1 := by
  have bp := base_pos
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 1500^(6*(r+1)))
  calc
    2*D*|K| * 1500^(6*(r+1)) =
        2*D*1500^2*(|K| * 1500^(2*(3*r+2))) := by
      rw [show 6*(r+1) = 2+2*(3*r+2) by omega,pow_add]
      ring
    _ ≤ 2*(323^5 * (base:ℝ)^(r+1))*1500^2*(12*p) :=
      mul_le_mul (by gcongr) h.bound (by positivity) (by positivity)
    _ = (base:ℝ)^(r+1)*(24*323^5*1500^2*p) := by ring
    _ ≤ (base:ℝ)^(r+1)*34000^(r+1) := by gcongr
    _ ≤ 1*1500^(6*(r+1)) := by
      rw [one_mul, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) bases.1 _

private theorem coefficient {p u r D : ℕ} {A K : ℝ} (h : Form (3*r+2) p u D A K)
    (db : (D:ℝ) ≤ 323^5 * (base:ℝ)^(r+1)) :
    2*D*A ≤ ((34000:ℝ)^(r+1))^14 := by
  have bp := base_pos
  have small : (2:ℝ)*323^5*136 ≤ 2^54 := by norm_num
  calc
    _ ≤ 2*(323^5 * (base:ℝ)^(r+1))*(136 * 2^(54*(3*r+2))) :=
      mul_le_mul (by gcongr) h.upper h.lower (by positivity)
    _ = (2*323^5*136) * ((base:ℝ)^(r+1)*2^(54*(3*r+2))) := by ring
    _ ≤ 2^54*((base:ℝ)^(r+1)*2^(54*(3*r+2))) := by gcongr
    _ = ((base:ℝ)*2^162)^(r+1) := by
      rw [mul_pow,← pow_mul,show 162*(r+1) = 54 + 54*(3*r+2) by omega,pow_add]
      ring
    _ ≤ ((34000:ℝ)^14)^(r+1) := pow_le_pow_left₀ (by positivity) bases.2 _
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]


private theorem improved_middle {p u : ℕ} (pos : 0 < p)
    (lo : p < 2*u) (hi : 3*u ≤ 2*p) :
    1 ≤ (2^83*(p:ℝ))^14 * |diff p u| := by
  have pp : (1:ℝ) ≤ p := by exact_mod_cast pos
  obtain ⟨r,low,high⟩ := exists_nat_pow_near
    (by linarith : (1:ℝ) ≤ 24*323^5*1500^2*p) (by norm_num : (1:ℝ) < 34000)
  obtain ⟨D,A,K,h,db⟩ := choose_form lo hi r
  have le : (34000:ℝ)^(r+1) ≤ 2^83*p := by rw [pow_succ]; linarith
  have c := (coefficient h db).trans (pow_le_pow_left₀ (by positivity) le _)
  linarith only [h.triangle, small_error h db high.le,
    mul_le_mul_of_nonneg_right c (abs_nonneg (diff p u))]

/-- The exponent 14 holds with the same positive discrepancy
constant for every p > 0 and every nonnegative u. -/
theorem improved {p : ℕ} (pos : 0 < p) (u : ℕ) :
    1 ≤ (2^83*(p:ℝ))^14 * |diff p u| := by
  by_cases h : p < 2*u ∧ 3*u ≤ 2*p
  · exact improved_middle pos h.1 h.2
  have pp : (1:ℝ) ≤ p := by exact_mod_cast pos
  apply (far (u := u) pos (by omega)).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (show (27:ℝ) ≤ (2^83)^14 by norm_num).trans
  exact pow_le_pow_left₀ (by norm_num) (by linarith) _

end LogTwoThree
end ConjectureLab
