module

public import ConjectureLab.CollatzOccupancyUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# From interval counts to critical Dirichlet sums

Use the same majorant on every translated interval of the
given width. Each point is counted once, including on cycles.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

open Classical

def portion (U : Set ℕ) (k : ℕ) : Finset ℕ :=
  ((range (2^k)).image fun i => 2^k + i).filter (· ∈ U)

def toll (x : ℕ) : ℝ := (x:ℝ)^(-exponent) * weight (Nat.log 2 x)
def bill (U : Set ℕ) (x : ℕ) := if x ∈ U then toll x else 0

theorem toll_nonneg (x : ℕ) : 0 ≤ toll x :=
  mul_nonneg (by positivity) (weight_pos _).le

theorem bill_nonneg (U : Set ℕ) (x : ℕ) : 0 ≤ bill U x :=
  ite_nonneg (toll_nonneg x) le_rfl

theorem bill_zero (U : Set ℕ) : bill U 0 = 0 := by
  simp [bill,toll,zero_rpow (neg_ne_zero.mpr exponent_pos.ne')]

theorem portion_inside (U : Set ℕ) (k : ℕ) : Inside (2^k) k (portion U k) := by
  intro x a
  obtain ⟨i,b,rfl⟩ := mem_image.mp (mem_filter.mp a).1
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (mem_range.mp b) _⟩

theorem portion_sub (U : Set ℕ) (k : ℕ) : ↑(portion U k) ⊆ U :=
  fun _ h => (mem_filter.mp h).2

theorem toll_block {U : Set ℕ} (p : x ∈ portion U k) : toll x ≤ normal k := by
  obtain ⟨i,b,rfl⟩ := mem_image.mp (mem_filter.mp p).1
  have a := rpow_le_rpow_of_nonpos (by positivity : (0:ℝ) < 2^k)
    (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) i)) (neg_nonpos.mpr exponent_pos.le)
  rw [power_block,base_eq] at a
  rw [toll,side_log (mem_range.mp b),normal]
  push_cast
  simpa only [one_div,inv_mul_eq_div] using mul_le_mul_of_nonneg_right a (weight_pos k).le

theorem bill_bound (U : Set ℕ) (k : ℕ) :
    block (bill U) k ≤ normal k * (portion U k).card := by
  have h : block (bill U) k = ∑ x ∈ portion U k, toll x := by
    rw [block,portion,sum_filter,sum_image]
    · rfl
    exact fun _ _ _ _ e => Nat.add_left_cancel e
  rw [h]
  exact (sum_le_sum (fun x b => toll_block b)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_comm])

end
end Occupancy
end ConjectureLab.Collatz
