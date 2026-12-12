module

public import ConjectureLab.LogTwoThreePrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A rational enclosure of the logarithm ratio

Repeated squaring with downward rounding gives k binary digits
up to a final uncertainty of two units. Both the algorithm and
its error bound use integer arithmetic for the mantissa.
-/

@[expose] public section
namespace ConjectureLab
namespace LogTwoThree
open Finset

namespace Digits

def doubleDigit (B : ℕ) (w : ℕ × ℕ) : ℕ × ℕ :=
  let z := w.2*w.2/B
  if z < 2*B then (2*w.1,z) else (2*w.1+1,z/2)

def digits (B : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,3*B/2)
  | j+1 => doubleDigit B (digits B j)

def binary (k : ℕ) := (digits (2^(k+1)) k).1

private noncomputable def value (B : ℕ) (w : ℕ × ℕ) : ℝ :=
  w.1 * Real.log 2 + Real.log (w.2/B : ℝ)

private theorem log_step {B m d δ : ℕ} (bp : 0 < B) (dp : 0 < d)
    (digit : (d:ℝ) = 2^δ) (lo : B ≤ m*m/B/d) :
    let z := m*m/B/d
    δ * Real.log 2 + Real.log ((z:ℝ)/B) ≤ 2*Real.log ((m:ℝ)/B) ∧
    2*Real.log ((m:ℝ)/B) ≤ δ * Real.log 2 + Real.log ((z:ℝ)/B) + 1/B := by
  let z := m*m/B/d
  have zp : 0 < z := bp.trans_le lo
  have low : z*(B*d) ≤ m*m := by
    unfold z
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  have high : m*m < (z+1)*(B*d) := by
    rw [← Nat.div_lt_iff_lt_mul (by positivity), ← Nat.div_div_eq_div_mul]
    exact Nat.lt_succ_self _
  have mp : 0 < m := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) low)
  have one : (1:ℝ) ≤ ((m:ℝ)*m)/(z*(B*d)) := by
    rw [one_le_div (by positivity)]
    exact_mod_cast low
  have cap : ((m:ℝ)*m)/(z*(B*d)) ≤ 1 + 1/z := by
    rw [div_le_iff₀ (by positivity)]
    apply le_trans (b := ((z:ℝ)+1)*(B*d)) (by exact_mod_cast high.le)
    field_simp
    exact le_rfl
  have tiny : (1:ℝ)/z ≤ 1/B := by gcongr
  have eq : Real.log (((m:ℝ)*m)/(z*(B*d))) =
      2*Real.log ((m:ℝ)/B) - (δ * Real.log 2 + Real.log ((z:ℝ)/B)) := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      digit,Real.log_pow,Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    ring
  have h := Real.log_nonneg one
  have g := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) one)
  rw [eq] at h g
  exact ⟨sub_nonneg.mp h,by linarith only [g,cap,tiny]⟩

private theorem double_value {B : ℕ} (bp : 0 < B) {w : ℕ × ℕ}
    (lo : B ≤ w.2) (hi : w.2 < 2*B) :
    let w' := doubleDigit B w
    B ≤ w'.2 ∧ w'.2 < 2*B ∧ value B w' ≤ 2*value B w ∧
      2*value B w ≤ value B w' + 1/B := by
  let z := w.2*w.2/B
  have lower : B ≤ z := (Nat.le_div_iff_mul_le bp).mpr (Nat.mul_le_mul lo lo)
  have upper : z < 4*B := by
    apply (Nat.div_lt_iff_lt_mul bp).mpr
    apply (Nat.mul_lt_mul_of_lt_of_lt hi hi).trans_eq
    ring
  by_cases h : z < 2*B
  · have wd : doubleDigit B w = (2*w.1,z) := by simp [doubleDigit,z] at h ⊢; exact h
    have bounds := log_step (m := w.2) (d := 1) (δ := 0) bp (by decide)
      (by norm_num) (by simpa only [Nat.div_one] using lower)
    simp only [Nat.div_one,Nat.cast_zero,zero_mul,zero_add] at bounds
    simp only [wd,value,Nat.cast_mul,Nat.cast_ofNat]
    refine ⟨lower,h,?_,?_⟩ <;> unfold z <;> linarith only [bounds.1,bounds.2]
  have wd : doubleDigit B w = (2*w.1+1,z/2) := by
    unfold doubleDigit
    rw [ite_eq_right h]
  have zn : B ≤ z/2 := by omega
  have bounds := log_step (m := w.2) (d := 2) (δ := 1) bp (by decide) (by norm_num) zn
  simp only [Nat.cast_one,one_mul] at bounds
  simp only [wd,value,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  refine ⟨zn,by omega,?_,?_⟩ <;> unfold z <;> linarith only [bounds.1,bounds.2]


private theorem iterate_bounds {B : ℕ} (bp : 0 < B) (even : 2 ∣ B) (j : ℕ) :
    let w := digits B j
    B ≤ w.2 ∧ w.2 < 2*B ∧ value B w ≤ 2^j * Real.log 3 ∧
      2^j * Real.log 3 ≤ value B w + (2^j-1)/B := by
  induction j with
  | zero =>
    have ie : (3*B/2)*2 = 3*B := Nat.div_mul_cancel (dvd_mul_of_dvd_right even 3)
    have eq : ((3*B/2:ℕ):ℝ)*2 = 3*B := by exact_mod_cast ie
    have r : ((3*B/2:ℕ):ℝ)/B = 3/2 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]
      exact eq
    simp only [digits,value,pow_zero,one_mul,Nat.cast_one,sub_self,zero_div,add_zero,r,
      Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    exact ⟨by omega,by omega,by linarith,by linarith⟩
  | succ j ih =>
    obtain ⟨lo,hi,lower,upper⟩ := ih
    obtain ⟨l,h,d,e⟩ := double_value bp lo hi
    rw [digits,pow_succ]
    refine ⟨l,h,?_,?_⟩
    · linarith only [lower,d]
    rw [show ((2:ℝ)^j*2-1)/B = 2*((2^j-1)/B)+1/B by ring]
    linarith only [upper,e]

theorem low_two : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

/-- The lower endpoint is computed entirely with natural numbers. -/
theorem enclosure (k : ℕ) :
    binary k * Real.log 2 ≤ 2^k * Real.log 3 ∧
      2^k * Real.log 3 ≤ ((binary k:ℝ)+2) * Real.log 2 := by
  let B := 2^(k+1)
  have bp : 0 < B := by unfold B; positivity
  have even : 2 ∣ B := dvd_pow_self 2 (by omega)
  obtain ⟨lo,hi,lower,upper⟩ := iterate_bounds bp even k
  have l : (1:ℝ) ≤ (digits B k).2 / (B:ℝ) :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast lo)
  have u : (digits B k).2 / (B:ℝ) < 2 :=
    (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast hi)
  have rem : ((2:ℝ)^k-1)/B ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold B
    push_cast
    rw [pow_succ]
    linarith
  change (digits B k).1 * Real.log 2 ≤ 2^k * Real.log 3 ∧
    2^k * Real.log 3 ≤ (((digits B k).1:ℝ)+2) * Real.log 2
  unfold value at lower upper
  constructor
  · linarith only [lower,Real.log_nonneg l]
  have h := Real.log_le_log (lt_of_lt_of_le (by norm_num) l) u.le
  linarith only [upper,h,rem,low_two]

end Digits

end LogTwoThree
end ConjectureLab
