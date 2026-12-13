module

public import ConjectureLab.CollatzRecordStepPrevious
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lower bounds for the minimum of a return

A forced halving at the minimum pays at least one unit of
log gap after multiplication by 2(m+1). For a sharp record
this gives a linear lower bound in the binary length.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordSteps

noncomputable section

open Periods Filter
open Markers (Record Near)

variable {p u q v r w n m j i k l x y : ℕ}

theorem log_upper : Real.log 3 < 11/10 := by
  have x : (3:ℝ) < (401/400:ℝ)^440 := by
    rw [div_pow,lt_div_iff₀ (by positivity)]
    exact_mod_cast (by decide +kernel : 3*400^440 < 401^440)
  have l := Real.log_lt_log (by norm_num) x
  rw [Real.log_pow] at l
  have t := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<401/400)
  norm_num at l t
  linarith

theorem gap_lower (p u : ℕ) :
    1 - (3:ℝ)^u / 2^p ≤ gap p u := by
  have a := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 3^u/2^p)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at a
  unfold gap
  linarith only [a]

theorem lower (lo : 3^u < 2^p) (h : Markers.Band p u m) :
    1 ≤ 2*((m:ℝ)+1)*gap p u := by
  have a : (2:ℝ)^p ≤ 2*((2:ℝ)^p-3^u)*(m+1) := by
    have b := (Nat.cast_le (α:=ℝ)).mpr h.2.1
    rw [Markers.gap,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub lo.le] at b
    push_cast at b
    exact b
  apply le_trans _ (mul_le_mul_of_nonneg_left (gap_lower p u)
    (by positivity : (0:ℝ) ≤ 2*(m+1)))
  field_simp
  linarith only [a]

theorem Neighbor.minimum (h : Neighbor p u q v) (a : Markers.Band p u m) :
    5*(p-q) < 11*(m+1) := by
  have e := h.split
  have pos := mul_pos (by exact_mod_cast h.pos.trans h.short : (0:ℝ) < p)
    (sub_pos.mpr h.larger)
  rw [h.opposite] at e
  have f : ((p-q:ℕ):ℝ)*gap p u < 11/10 := by linarith only [pos,e,log_upper]
  have d := mul_le_mul_of_nonneg_left (lower h.recd.gap a)
    (Nat.cast_nonneg (α:=ℝ) (p-q))
  have g := mul_lt_mul_of_pos_left f (by positivity : (0:ℝ)<m+1)
  exact_mod_cast (by linarith only [g,d] : 5*((p-q:ℕ):ℝ)<11*(m+1:ℝ))

theorem Neighbor.sharp_minimum (h : Neighbor p u q v)
    (s : Separation.Sharp p u) (a : Markers.Band p u m) :
    5*(p+(p-q)) < 11*(m+1) := by
  have f := (h.sharp_gap s).trans log_upper
  have d := mul_le_mul_of_nonneg_left (lower h.recd.gap a)
    (by positivity : (0:ℝ) ≤ (p:ℝ)+(p-q:ℕ))
  have g := mul_lt_mul_of_pos_left f (by positivity : (0:ℝ)<m+1)
  exact_mod_cast (by linarith only [g,d] : 5*((p:ℝ)+(p-q:ℕ))<11*(m+1:ℝ))

theorem sharp_return (hp : 1 < p) (s : Separation.Sharp p u)
    (a : Markers.Return p u x k l y) (b : Markers.Bottom x k m i) :
    5*(p+1) < 11*(m+1) := by
  obtain ⟨q,v,h⟩ := neighbor s.toRecord hp
  have := h.sharp_minimum s (b.band a s.gap)
  have := h.short
  omega

end
end RecordSteps
end ConjectureLab.Collatz
