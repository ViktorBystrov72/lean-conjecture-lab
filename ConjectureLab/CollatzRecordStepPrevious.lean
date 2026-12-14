module

public import ConjectureLab.CollatzRecordStepNeighbor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Successive positive records and the opposite error

The closest shorter positive gap is attained uniquely.
Subtract its numerator and denominator from the current pair.
The negative gap on the difference measures the improvement.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordSteps

noncomputable section

open Periods Filter
open Markers (Record Near)

variable {p u q v r w n m j i k l x y : ℕ}

theorem gap_ne (lt : r < q) (w v : ℕ) : gap r w ≠ gap q v := by
  intro e
  have z := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have b := mul_lt_mul_of_pos_right (by exact_mod_cast lt : (r:ℝ) < q) z
  have t : w ≤ v := by
    by_contra! le
    have a := mul_lt_mul_of_pos_right (by exact_mod_cast le : (v:ℝ) < w)
      (Real.log_pos (by norm_num : (1:ℝ) < 3))
    unfold gap at e
    linarith only [a,b,e]
  have f := LogTwoThree.uniform_bound (Nat.sub_pos_of_lt lt) (v-w)
  change 1 ≤ 16*((q-r:ℕ):ℝ)^15*|gap (q-r) (v-w)| at f
  rw [gap_sub lt.le t,e,sub_self,abs_zero,mul_zero] at f
  norm_num at f

theorem Neighbor.previous (h : Neighbor p u q v) : Record q v := by
  refine ⟨positive.mp h.good,fun r lt w lo => smaller.mp ?_⟩
  exact lt_of_le_of_ne (h.shortest (lt.trans h.short) (positive.mpr lo))
    (gap_ne lt w v).symm

theorem Neighbor.no_middle (h : Neighbor p u q v) (lt : r < p) (a : Record r w) :
    r ≤ q := by
  by_contra! up
  exact (h.shortest lt (RecordSteps.good a)).not_gt (best a up h.good)

theorem Neighbor.opposite (h : Neighbor p u q v) :
    |gap (p-q) (u-v)| = gap q v - gap p u := by
  rw [gap_sub h.short.le h.low.le,abs_of_neg (sub_neg.mpr h.larger),neg_sub]

theorem Neighbor.split (h : Neighbor p u q v) :
    p * |gap (p-q) (u-v)| + ((p-q:ℕ):ℝ)*gap p u = Real.log 3 := by
  rw [h.opposite,Nat.cast_sub h.short.le]
  linarith only [h.log_det]

theorem Neighbor.sharp_iff (h : Neighbor p u q v) :
    Separation.Sharp p u ↔ 2*gap p u < gap q v := by
  refine ⟨fun a => sharp_best a h.short h.good,fun a => ⟨h.recd,?_⟩⟩
  intro r lt w lo
  apply smaller.mp
  have e : gap (p+p) (u+u) = 2*gap p u := by unfold gap; push_cast; ring
  rw [e]
  exact a.trans_le (h.shortest lt (positive.mpr lo))

theorem Neighbor.sharp_gap (h : Neighbor p u q v) (a : Separation.Sharp p u) :
    ((p:ℝ)+(p-q:ℕ))*gap p u < Real.log 3 := by
  have e := mul_lt_mul_of_pos_left (h.sharp_iff.mp a)
    (by exact_mod_cast h.pos.trans h.short : (0:ℝ) < p)
  rw [Nat.cast_sub h.short.le]
  linarith only [e,h.log_det]

end
end RecordSteps
end ConjectureLab.Collatz
