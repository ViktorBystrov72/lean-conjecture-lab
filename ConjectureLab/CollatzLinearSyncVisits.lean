module

public import ConjectureLab.CollatzLinearSyncStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reusing a label across many different strips
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

def presence (t s x : ℕ) (P : Row) : ℝ :=
  if P ∈ strip t s x (s+1) then 1 else 0

def frequency (t b n x : ℕ) (P : Row) :=
  ∑ j ∈ range (100*n-b), presence t (b+j) x P

theorem frequency_bound (l : b ≤ 100*n) (v : 100*n ≤ t) (i x : ℕ) :
    (visits (100*n) x i:ℝ) ≤ b + frequency t b n x (label t 0 (x+i)) := by
  have e : visits (100*n) x i =
      (∑ s ∈ range b, spot s x i) + ∑ j ∈ range (100*n-b), spot (b+j) x i := by
    simpa only [visits,Nat.add_sub_of_le l] using
      sum_range_add (fun s => spot s x i) b (100*n-b)
  rw [e,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  have g : (∑ s ∈ range b, (spot s x i:ℝ)) ≤ ∑ _ ∈ range b, (1:ℝ) := by
    apply sum_le_sum
    intro j _
    unfold spot
    split <;> norm_num
  refine add_le_add (by simpa using g) (sum_le_sum ?_)
  intro j u
  have := mem_range.mp u
  unfold spot presence
  split
  · rename_i h
    rw [ite_eq_left (spot_strip h (by omega : b+j ≤ t))]
    simp
  split <;> norm_num

theorem presence_sum (t s x : ℕ) (S : Finset Row) :
    ∑ P ∈ S, presence t s x P ≤ 1+130*row t s x := by
  unfold presence
  rw [sum_ite_mem S (strip t s x (s+1)) (fun _ => 1),sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (strip_size _ _ _ _)

theorem frequency_sum (t b n x : ℕ) (S : Finset Row) :
    ∑ P ∈ S, frequency t b n x P ≤ 100*n+130*rows t b n x := by
  unfold frequency rows
  rw [sum_comm]
  refine (sum_le_sum fun j _ => presence_sum t (b+j) x S).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,card_range]
  exact add_le_add_left (by exact_mod_cast Nat.sub_le (100*n) b) _

end
end ConjectureLab.Collatz.LinearSync
