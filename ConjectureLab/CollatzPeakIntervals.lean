module

public import ConjectureLab.CollatzPeakTerminals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Power savings over all inverse slopes in translated intervals

The largest slope is taken over all times and odd counts at each
target, then divided by the target. Only the width of the interval
enters the estimate. Periodic targets are included.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {H : ℕ} {A : Finset ℕ}

open scoped Classical

theorem enough_pos (a : Intervals.Enough (D.log2+1) H) : 0 < H := by
  rcases a with h|h
  · nlinarith
  omega

theorem count_real (e : A.card^20 ≤ 12^20*D^19) :
    (A.card:ℝ) ≤ 12*(D:ℝ)^(19/20:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 20 ≠ 0)).mp
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ D),
    show (19/20:ℝ)*((20:ℕ):ℝ) = ((19:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact_mod_cast e

theorem high_root (py : 0 < y) (high : 1 ≤ (N:ℝ)*normalized y) : root y ≤ N := by
  have a := high.trans (mul_le_mul_of_nonneg_left (normalized_bound py) (by positivity))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast root_pos py),one_mul] at a
  exact_mod_cast a

theorem high_count (pos : 0 < D) (inside : ∀ x ∈ A, B ≤ x ∧ x < B+D)
    (time : Intervals.Enough (D.log2+1) H)
    (high : ∀ x ∈ A, 0 < x ∧ 1 ≤ (N:ℝ)*normalized x) :
    (A.card:ℝ) ≤ 12*(D:ℝ)^(19/20:ℝ)+H*N := by
  have a := count_real (long_count (A := A.filter (Continues H)) pos
    (fun x hx => inside _ (mem_filter.mp hx).1) time
    (fun x hx => ⟨(high _ (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩))
  have b := terminal_count (A := A.filter (fun x => ¬Continues H x)) (enough_pos time)
    (fun x hx => ⟨(high _ (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩)
    (fun x hx => high_root (high _ (mem_filter.mp hx).1).1 (high _ (mem_filter.mp hx).1).2)
  rw [← card_filter_add_card_filter_not (s := A) (Continues H),Nat.cast_add]
  exact add_le_add a (by exact_mod_cast b)

theorem low_sum (pos : 0 < D) (inside : ∀ x ∈ A, B ≤ x ∧ x < B+D)
    (h : ∀ x ∈ A, 0 < x ∧ D < root x) : ∑ x ∈ A, normalized x ≤ 1 := by
  have le : A.card ≤ D := by
    have sub : A ⊆ Ico B (B+D) := fun _ hx => mem_Ico.mpr (inside _ hx)
    simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card sub
  calc
    _ ≤ ∑ _x ∈ A, 1/(D:ℝ) := sum_le_sum fun x hx => (normalized_bound (h x hx).1).trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (h x hx).2.le))
    _ = (A.card:ℝ)/D := by simp [div_eq_mul_inv]
    _ ≤ _ := (div_le_one (by positivity)).mpr (by exact_mod_cast le)

theorem window_sum (pos : 0 < D) (inside : ∀ x ∈ A, B ≤ x ∧ x < B+D)
    (time : Intervals.Enough (D.log2+1) H) (px : ∀ x ∈ A, 0 < x) :
    ∑ x ∈ A, normalized x ≤ 12*(D:ℝ)^(19/20:ℝ) + H*(1+Real.log D) + 1 := by
  let F := A.filter (Continues H)
  let R := A.filter fun x => ¬Continues H x
  have f : ∑ x ∈ F, normalized x ≤ 12*(D:ℝ)^(19/20:ℝ) := by
    refine le_trans (sum_le_sum (g := fun _ => (1:ℝ))
      (fun x hx => normalized_one (px _ (mem_filter.mp hx).1))) ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact count_real (long_count pos (fun x hx => inside _ (mem_filter.mp hx).1)
      time (fun x hx => ⟨px _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩))
  have s (x : ℕ) (hx : x ∈ R) : 0 < x ∧ ¬Continues H x :=
    ⟨px _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  rw [← sum_filter_add_sum_filter_not A (Continues H),add_assoc
    (12*(D:ℝ)^(19/20:ℝ))]
  apply add_le_add f
  rw [← sum_filter_add_sum_filter_not R (fun x => root x ≤ D)]
  refine add_le_add (terminal_sum (enough_pos time) (fun x hx =>
    s x (mem_filter.mp hx).1) (fun x hx => (mem_filter.mp hx).2)) ?_
  exact low_sum pos (fun x hx => inside x (mem_filter.mp (mem_filter.mp hx).1).1)
    (fun x hx => ⟨(s x (mem_filter.mp hx).1).1,lt_of_not_ge (mem_filter.mp hx).2⟩)

end
end Peaks
end ConjectureLab.Collatz
