module

public import ConjectureLab.CollatzMidpointSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A convergent series exactly on escaping orbits

The series can be formed with any nonnegative base below the
specified threshold. Repetition gives infinitely many terms equal
to one, including at base zero.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

variable {q : ℝ}

theorem sum_of_escape (pn : 0 < n) (inj : InjectiveOrbit n)
    (pq : 0 ≤ q) (l : 2^19*q^20 < 1) : Summable (fun j => q^delay n j) := by
  obtain ⟨B,h⟩ := some_threshold pn inj
  exact summable_of_sum_range_le (fun _ => by positivity)
    (fun j => series_tail pn inj h pq l (S := range j) (k := 0) (fun _ _ => Nat.zero_le _))

theorem sum_bound (pn : 0 < n) (inj : InjectiveOrbit n)
    (h : 1 ≤ (B:ℝ)*survival n) (pq : 0 ≤ q) (l : 2^19*q^20 < 1) :
    ∑' j, q^delay n j ≤ 12*scale B/(1-scale 2*q) := by
  apply le_of_tendsto (sum_of_escape pn inj pq l).hasSum.tendsto_sum_nat
  exact Eventually.of_forall fun j => by
    simpa only [pow_zero,mul_one] using
      series_tail pn inj h pq l (S := range j) (k := 0) (fun _ _ => Nat.zero_le _)

theorem long_zero (pn : 0 < n) (rep : ¬InjectiveOrbit n) (L : ℕ) :
    ∃ j, L ≤ j ∧ delay n j = 0 := by
  obtain ⟨p,u,_,l,h⟩ := (repetition pn).mp rep
  have b := Nat.mul_le_mul_left (L+1) l
  have m := multiples h (L+1)
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (L+1)*u ≠ 0)
  rw [e] at m
  exact ⟨j,by omega,(delay_zero_iff pn).mpr ⟨_,m⟩⟩

theorem escape_of_sum (pn : 0 < n) (h : Summable (fun j => q^delay n j)) :
    InjectiveOrbit n := by
  by_contra rep
  obtain ⟨B,f⟩ := eventually_atTop.mp
    (h.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  obtain ⟨j,l,e⟩ := long_zero pn rep B
  have b : q^delay n j < 1 := f j l
  rw [e,pow_zero] at b
  exact (lt_irrefl _) b

theorem escape_iff_sum (pn : 0 < n) (pq : 0 ≤ q) (l : 2^19*q^20 < 1) :
    InjectiveOrbit n ↔ Summable (fun j => q^delay n j) :=
  ⟨fun inj => sum_of_escape pn inj pq l,escape_of_sum pn⟩

theorem binary_sum (pn : 0 < n) :
    InjectiveOrbit n ↔ Summable (fun j => (1/2:ℝ)^delay n j) :=
  escape_iff_sum pn (by norm_num) (by norm_num)

theorem binary_bound (pn : 0 < n) (inj : InjectiveOrbit n) (h : 1 ≤ (B:ℝ)*survival n) :
    ∑' j, (1/2:ℝ)^delay n j ≤ 384*scale B := by
  have l : 2^19*(1/2:ℝ)^20 < 1 := by norm_num
  apply (sum_bound pn inj h (by norm_num) l).trans
  have c : scale 2 ≤ 31/16 := by
    apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by norm_num)
    rw [scale_pow (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [div_le_iff₀ (by linarith only [c] : 0 < 1-scale 2*(1/2))]
  have b := scale_nonneg (by positivity : (0:ℝ) ≤ B)
  linarith only [mul_le_mul_of_nonneg_right c b]

end
end Midpoints
end ConjectureLab.Collatz
