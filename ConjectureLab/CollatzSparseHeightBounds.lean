module

public import ConjectureLab.CollatzSparseHeightEvertse
public import ConjectureLab.CollatzSparseHeightSeparation

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Effective Collatz word bounds from the rational interval theorem

The parameter called EvertseFerretti is the explicit external theorem.
All the other estimates, including the integer separation constants,
are derived here and in the imported modules.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open Real HeightIncrements

noncomputable section

variable {K k x l t p r m g D : ℕ}

def bits (v : ℝ) : ℝ := log v / log 2

def slope : ℝ := bits (7/4)

theorem slope_pos : 0 < slope := div_pos (log_pos (by norm_num)) log_two_pos

theorem slope_lt : 16 * slope < 13 := by
  have h := log_lt_log (by positivity) (show (7/4:ℝ)^16 < 2^13 by norm_num)
  rw [log_pow,log_pow] at h
  norm_num at h
  unfold slope bits
  rw [← mul_div_assoc,div_lt_iff₀ log_two_pos]
  exact h

theorem bits_mono {v w : ℝ} (pv : 0 < v) (h : v ≤ w) : bits v ≤ bits w :=
  div_le_div_of_nonneg_right (log_le_log pv h) log_two_pos.le

theorem bits_one : bits 1 = 0 := by simp [bits]

theorem bits_nonneg {v : ℝ} (p : 1 ≤ v) : 0 ≤ bits v :=
  div_nonneg (log_nonneg p) log_two_pos.le

theorem bits_product {v w : ℝ} (pv : 0 < v) (pw : 0 < w) :
    bits (v*w) = bits v + bits w := by
  rw [bits,log_mul pv.ne' pw.ne',add_div]
  rfl

theorem bits_pow (v : ℝ) (q : ℕ) : bits (v^q) = (q:ℝ)*bits v := by
  rw [bits,log_pow,mul_div_assoc]
  rfl

theorem bits_two (q : ℕ) : bits (2^q) = q := by
  rw [bits_pow,bits,div_self log_two_pos.ne',mul_one]

theorem bits_of_estimate {v : ℝ} (pv : 0 < v) (pm : 0 < m) (c g : ℕ)
    (le : v ≤ 2^c * (m:ℝ)^2 * ((7/4)^g * 2^(overhead m))) :
    bits v ≤ c + 2*bits m + g*slope + overhead m := by
  apply (bits_mono pv le).trans_eq
  rw [bits_product (by positivity) (by positivity),
    bits_product (by positivity) (by positivity), bits_product (by positivity) (by positivity),
    bits_two,bits_two,bits_pow,bits_pow]
  unfold slope
  push_cast
  ring

/-- Ceiling of k/m when m>0, given by integer division. -/
def groupCount (k m : ℕ) := (k+m-1)/m

theorem groupCount_le_iff (pm : 0 < m) :
    groupCount k m ≤ g ↔ k ≤ m*g := by
  unfold groupCount
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pm, Nat.succ_mul,mul_comm g]
  omega

theorem cover_count (pm : 0 < m) (k : ℕ) : k ≤ m*(groupCount k m) :=
  (groupCount_le_iff pm).mp le_rfl

/-- One exceptional set suffices for all choices of l ≥ 1. -/
theorem EvertseFerretti.exceptional (ef : EvertseFerretti) (pk : 0 < K) :
    ∃ E : Finset ℕ, E.card ≤ scaleCount K ∧
      ∀ l : ℕ, 0 < l → Exceptional l K (threshold K l) E :=
  ef.intervals.exceptional pk

/-- The estimate for the true segment, with a ceiling division. -/
theorem EvertseFerretti.description (ef : EvertseFerretti) (pm : 0 < m) (pl : 0 < l)
    (px : 0 < x) (e : Description l k x t) :
    bits (1 + (t:ℝ)/(h x + l)) ≤
      37 + 2*bits m + (groupCount k m:ℝ)*slope + overhead m := by
  have hx := h_nonneg x
  have a := bits_of_estimate (by positivity) pm 37 _
    (ef.intervals.description pm pl _ (cover_count pm k) px e)
  norm_num only [Nat.cast_ofNat] at a
  exact a

/-- In the ordinary case a short repeat is the only obstruction to
constructing a valid description from a concatenation of powers. -/
theorem EvertseFerretti.pointwise (ef : EvertseFerretti) (pm : 0 < m) (pl : 0 < l)
    (px : 0 < x) (e : Blocks l k x t) (av : ¬Short l x t) :
    bits (1 + (t:ℝ)/(h x + l)) ≤
      37 + 2*bits m + (groupCount k m:ℝ)*slope + overhead m :=
  ef.description pm pl px (e.describe av)

/-- A single group of slack suffices even when the cut lies strictly
inside a translated segment. -/
theorem EvertseFerretti.translated_near (ef : EvertseFerretti) (pm : 0 < m) (pl : 0 < l)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p) (e : Description l k x t)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    bits (1 + (p:ℝ)/((l:ℝ)+5+16*bits p)) ≤
      39 + 2*bits m + ((groupCount k m:ℝ)+1)*slope + overhead m := by
  have h := bits_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pp)
  have a := ef.intervals.translated_near pm pl _ (cover_count pm k) px pp len e fail
  change 1 + (p:ℝ)/((l:ℝ)+5+16*bits p) ≤ _ at a
  have b := bits_of_estimate (by positivity) pm 39 _ a
  norm_num only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at b
  exact b

theorem EvertseFerretti.near (ef : EvertseFerretti) (pm : 0 < m) (pl : 0 < l)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Blocks l k x t) (allow : (¬Short l x t) ∨ 2*3^l < x)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    bits (1 + (p:ℝ)/((l:ℝ)+5+16*bits p)) ≤
      39 + 2*bits m + ((groupCount k m:ℝ)+1)*slope + overhead m :=
  ef.translated_near pm pl px pp len (e.describe (no_short_of_failure pp len allow fail)) fail

theorem EvertseFerretti.translated_polynomial (ef : EvertseFerretti) (pd : 0 < D) (pl : 0 < l)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p) (e : Description l k x t)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    p^D ≤ polyConstant l D * 2^k :=
  ef.intervals.translated_polynomial pd pl px pp len e fail

theorem EvertseFerretti.polynomial (ef : EvertseFerretti) (pd : 0 < D) (pl : 0 < l)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Blocks l k x t) (allow : (¬Short l x t) ∨ 2*3^l < x)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    p^D ≤ polyConstant l D * 2^k :=
  ef.intervals.polynomial pd pl px pp len e allow fail

theorem EvertseFerretti.separation (ef : EvertseFerretti) (pd : 0 < D) (pl : 0 < l)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Blocks l k x t) (allow : (¬Short l x t) ∨ 2*3^l < x)
    (long : polyConstant l D * 2^k < p^D) :
    Separated p r x (orbit shortcut t x) (oddSteps t x) :=
  ef.intervals.separation pd pl px pp len e allow long

theorem EvertseFerretti.near_period (ef : EvertseFerretti) (pd : 0 < D) (pl : 0 < l)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p) (e : Blocks l k x t)
    (long : fullConstant l D * 2^k < p^D)
    (near : DyadicNear p r x (orbit shortcut t x)) :
    orbit shortcut t x = 2^r*x ∧ ∃ b, 0 < b ∧ b ≤ l ∧ orbit shortcut b x = x :=
  ef.intervals.near_period pd pl px pp len e long near

end
end ConjectureLab.Collatz.Sparse.HeightGrid
