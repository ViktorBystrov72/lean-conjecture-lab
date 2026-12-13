module

public import ConjectureLab.CollatzRecordStepLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The first record covering all starts through n

The first record close enough for the marker argument misses
the same threshold at its predecessor. This places a bound on
the difference in binary lengths in terms of n alone.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordSteps

noncomputable section

open Periods Filter
open Markers (Record Near)

variable {p u q v r w n m j i k l x y : ℕ}

structure First (n p u : ℕ) : Prop where
  pos : 0 < n
  recd : Record p u
  near : Near n p u
  earlier : ∀ q < p, ∀ v, Record q v → ¬Near n q v

theorem first_exists (pn : 0 < n) : ∃ p u, First n p u := by
  classical
  have a := Markers.record_near n
  obtain ⟨u,r,f⟩ : ∃ u, Record (Nat.find a) u ∧ Near n (Nat.find a) u := Nat.find_spec a
  exact ⟨_,u,pn,r,f,fun q lt v h m => Nat.find_min a lt ⟨v,h,m⟩⟩

theorem First.long (f : First n p u) : 1 < p := by
  have := f.near.rises f.pos
  have := Markers.binary_longer f.recd.gap
  omega

theorem First.neighbor (f : First n p u) : ∃ q v, Neighbor p u q v :=
  RecordSteps.neighbor f.recd f.long

theorem First.covers (f : First n p u) (le : m ≤ n) : Near m p u :=
  f.near.smaller le

theorem First.minimum (f : First n p u) (a : Markers.Band p u m) :
    3*n+1 ≤ 2*(m+1) := by
  have e : Markers.gap p u + 3^u = 2^p := Nat.sub_add_cancel f.recd.gap.le
  have b := f.near.2
  rw [← e] at b
  have c := a.2.1
  have d : (3*n+1)*Markers.gap p u ≤ 2^p := by nlinarith only [e,b]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Markers.gap p u from Nat.sub_pos_of_lt f.recd.gap)
  exact d.trans (c.trans_eq (by ring))

theorem First.previous_miss (f : First n p u) (a : Neighbor p u q v) :
    1 < (3*(n:ℝ)+1)*gap q v := by
  have l := (f.earlier q a.short v a.previous)
  have t : (3*n+1)*3^v < 3*n*2^q := lt_of_not_ge fun le => l ⟨a.previous.gap,le⟩
  have c : (3*(n:ℝ)+1)*3^v < 3*n*2^q := by exact_mod_cast t
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (gap_lower q v)
    (by positivity : (0:ℝ) ≤ 3*n+1))
  field_simp
  linarith only [c]

theorem First.width (f : First n p u) (a : Neighbor p u q v) :
    p-q < 2*(3*n+1) := by
  have span := mul_lt_mul_of_pos_left a.larger (by exact_mod_cast a.pos : (0:ℝ) < q)
  have eq := a.log_det
  have z : ((p-q:ℕ):ℝ)*gap q v < 2 := by
    rw [Nat.cast_sub a.short.le]
    linarith only [span,eq,log_upper]
  have low := mul_lt_mul_of_pos_left (f.previous_miss a)
    (by exact_mod_cast Nat.sub_pos_of_lt a.short : (0:ℝ)< (p-q:ℕ))
  have hi := mul_lt_mul_of_pos_left z (by positivity : (0:ℝ)<3*n+1)
  exact_mod_cast (by linarith only [low,hi] : ((p-q:ℕ):ℝ) < 2*(3*n+1))

end
end RecordSteps
end ConjectureLab.Collatz
