module

public import ConjectureLab.CollatzRecordStepGaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The predecessor of a positive record

Solve u q = p v + 1 with q smaller than p. The determinant
forces the error at q to be positive. There is no smaller
positive error at any denominator below p.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordSteps

noncomputable section

open Periods Filter
open Markers (Record Near)

variable {p u q v r w n m j i k l x y : ℕ}

structure Neighbor (p u q v : ℕ) : Prop where
  recd : Record p u
  pos : 0 < q
  short : q < p
  low : v < u
  det : u*q = p*v+1

theorem neighbor (h : Record p u) (hp : 1 < p) : ∃ q v, Neighbor p u q v := by
  obtain ⟨q,lt,e⟩ := Nat.exists_mul_mod_eq_one_of_coprime (coprime h).symm hp
  let v := u*q/p
  have det : u*q = p*v+1 := by
    rw [Nat.add_comm,← e]
    exact (Nat.mod_add_div _ _).symm
  have pq : 0 < q := by
    by_contra! bad
    simp [show q = 0 by omega] at det
  have low : v < u := by
    by_contra! bad
    have := Nat.mul_le_mul lt.le bad
    rw [Nat.mul_comm q] at this
    omega
  exact ⟨q,v,h,pq,lt,low,det⟩

theorem determinant (p u q v : ℕ) :
    (p:ℝ)*gap q v - q*gap p u = ((q:ℝ)*u-p*v)*Real.log 3 := by
  unfold gap
  ring

theorem Neighbor.log_det (h : Neighbor p u q v) :
    (p:ℝ)*gap q v - q*gap p u = Real.log 3 := by
  rw [determinant, mul_comm (q:ℝ),show (u:ℝ)*q=p*v+1 by exact_mod_cast h.det]
  ring

theorem Neighbor.good (h : Neighbor p u q v) : 0 < gap q v := by
  have l := mul_pos (by exact_mod_cast h.pos : (0:ℝ) < q) (RecordSteps.good h.recd)
  exact pos_of_mul_pos_right (by linarith only [l,h.log_det,CurveBounds.log_three] :
    0 < (p:ℝ)*gap q v) (by positivity)

theorem Neighbor.larger (h : Neighbor p u q v) : gap p u < gap q v :=
  best h.recd h.short h.good

theorem Neighbor.shortest (h : Neighbor p u q v) (lt : r < p) (a : 0 < gap r w) :
    gap q v ≤ gap r w := by
  have e := best h.recd lt a
  have pg := RecordSteps.good h.recd
  have pp := h.pos.trans h.short
  have l : (0:ℝ) < p := by exact_mod_cast pp
  have d : (p:ℝ)*gap r w - r*gap p u > 0 := by
    have x : (r:ℝ) < p := by exact_mod_cast lt
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right x pg).trans (mul_lt_mul_of_pos_left e l))
  rw [determinant] at d
  have a1 : p*w < r*u := by
    have z : (0:ℝ) < r*u-p*w := pos_of_mul_pos_left d
      (Real.log_nonneg (by norm_num))
    exact_mod_cast sub_pos.mp z
  let k : ℤ := (r:ℤ)*u-p*w
  let t : ℤ := (r:ℤ)*v-q*w
  have det : (u:ℤ)*q=p*v+1 := by exact_mod_cast h.det
  have pk : 0 < k := sub_pos.mpr (by exact_mod_cast a1)
  have coord : k*q-t*p=(r:ℤ) := by
    unfold k t
    linear_combination (r:ℤ) * det
  have num : k*v-t*u=(w:ℤ) := by
    unfold k t
    linear_combination (w:ℤ) * det
  have tk : t < k := by
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℤ) ≤ p)
    have b := mul_lt_mul_of_pos_left (by exact_mod_cast h.short : (q:ℤ) < p) pk
    linarith only [coord,b,Int.natCast_nonneg r]
  have c : (k:ℝ)*q-t*p=r := by exact_mod_cast coord
  have f : (k:ℝ)*v-t*u=w := by exact_mod_cast num
  have linear : gap r w = k*gap q v-t*gap p u := by
    unfold gap
    rw [← c,← f]
    ring
  have d₁ : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have d₂ : (1:ℝ) ≤ k-t := by exact_mod_cast (show 1 ≤ k-t by omega)
  rw [linear]
  have d₃ := le_mul_of_one_le_left (sub_nonneg.mpr h.larger.le) d₁
  have d₄ := le_mul_of_one_le_left pg.le d₂
  linarith only [d₃,d₄]

end
end RecordSteps
end ConjectureLab.Collatz
