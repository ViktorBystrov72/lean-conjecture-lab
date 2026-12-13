module

public import ConjectureLab.CollatzSlopeOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact loss in the geometric transform

Summing the overlap count at every time with geometric weights
gives the loss of the normalized transform at the next depth.
This holds for every parameter strictly between zero and one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace SlopeLaw
open Finset

noncomputable section

open InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

variable {q : ℝ}

def penalty (q : ℝ) (d : ℕ) := ∑ z ∈ units d, q^joint d z

theorem penalty_pos (lo : 0 < q) (pos : 0 < d) : 0 < penalty q d := by
  have v : 1 ∈ units d :=
    mem_filter.mpr ⟨mem_range.mpr (one_lt_pow₀ (by decide) pos.ne'),by decide⟩
  exact sum_pos (fun _ _ => pow_pos lo _) ⟨1,v⟩

theorem penalty_sum (lo : 0 ≤ q) (hi : q < 1) (d : ℕ) :
    HasSum (fun t => q^t * ((overlap d t).card : ℝ)) (penalty q d/(1-q)) := by
  classical
  have a := hasSum_sum (s := units d)
    (f := fun z t => if joint d z ≤ t then q^t else 0)
    (a := fun z => q^joint d z/(1-q))
    (fun z _ => geometric_tail lo hi (joint d z))
  simpa only [← sum_filter,overlap,penalty,sum_const,nsmul_eq_mul,div_eq_mul_inv,← sum_mul,
    mul_comm _ (q^_)] using a

theorem shift_hits (lo : 0 ≤ q) (hi : q < 1) (pos : 0 < d) :
    HasSum (fun t => q^(t+1) * ((hits d (t+1)).card : ℝ)) (prices q d/(1-q)) := by
  have a := (hasSum_nat_add_iff' 1).mpr (hit_sum lo hi d)
  have z := (hits_le pos 0).trans_eq (Nat.choose_eq_zero_of_lt pos)
  simpa [Nat.eq_zero_of_le_zero z] using a

theorem price_rec (lo : 0 ≤ q) (hi : q < 1) (pos : 0 < d) :
    prices q (d+1) = q/(1-q) * (prices q d - penalty q d) := by
  have a := (shift_hits lo hi (Nat.succ_pos d)).add ((penalty_sum lo hi d).mul_left q)
  have b := ((hit_sum lo hi (d+1)).add (hit_sum lo hi d)).mul_left q
  have e := a.unique (b.congr_fun (by
    intro t
    have c : ((hits (d+1) (t+1)).card : ℝ) + (overlap d t).card =
        (hits (d+1) t).card + ((hits d t).card : ℝ) := by exact_mod_cast recurrence pos t
    rw [pow_succ,← mul_add,← c]
    ring))
  have p := sub_pos.mpr hi
  field_simp at e ⊢
  linarith only [e]

theorem price_drop (lo : 0 < q) (hi : q < 1) (pos : 0 < d) :
    prices q (d+1) < q/(1-q) * prices q d := by
  rw [price_rec lo.le hi pos]
  exact mul_lt_mul_of_pos_left (sub_lt_self _ (penalty_pos lo pos))
    (div_pos lo (sub_pos.mpr hi))

theorem square_diff (pos : 0 < d) :
    square d - square (d+1) = 3^d * penalty (1/4) d := by
  rw [square_eq,square_eq,price_rec (by norm_num) (by norm_num) pos,pow_succ]
  ring

theorem square_lt (pos : 0 < d) : square (d+1) < square d := by
  apply sub_pos.mp
  rw [square_diff pos]
  exact mul_pos (by positivity) (penalty_pos (by norm_num) pos)

end
end SlopeLaw
end ConjectureLab.Collatz
