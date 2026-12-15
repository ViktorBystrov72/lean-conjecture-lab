module

public import ConjectureLab.CollatzSyncReadings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of actual integer intervals by complete periods and a short initial segment
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

variable {D N A : ℕ}

/-- A sample of N consecutive starts, beginning at A. -/
def total (A N : ℕ) (f : ℕ → ℝ) := ∑ z ∈ range N, f (A+z)

theorem total_mono (A : ℕ) {f : ℕ → ℝ} (e : m ≤ N) (p : ∀ x, 0 ≤ f x) :
    total A m f ≤ total A N f :=
  sum_le_sum_of_subset_of_nonneg (range_mono e) fun _ _ _ => p _

theorem total_failure (l : s ≤ t) (A D : ℕ) :
    total A (2^t) (failure s D) = tail D s * 2^t := by
  have h := failure_bits D s
  have u := (h.weaken l).twist 0 A
  simp only [pow_zero,one_mul,add_comm _ A,h.avg_eq l] at u
  exact (div_eq_iff (by positivity : (2:ℝ)^t ≠ 0)).mp u

theorem initial (A N m : ℕ) : total A N (fun x => mark (x < m)) ≤ m := by
  have e (z : ℕ) : mark (A+z < m) = if A+z < m then (1:ℝ) else 0 := by
    split
    · exact yes ‹_›
    exact no ‹_›
  unfold total
  simp only [e]
  rw [sum_boole (fun z => A+z < m)]
  norm_cast
  apply le_trans _ (card_range m).le
  apply card_le_card
  intro i g
  have := (mem_filter.mp g).2
  rw [mem_range]
  omega

theorem exception_sandwich (A N D s : ℕ) :
    total A N (failure s D) ≤ total A N (exception s D) ∧
    total A N (exception s D) ≤ total A N (failure s D) + 9*2^s := by
  refine ⟨sum_le_sum fun _ _ => mark_mono (fun h g => h g.1),?_⟩
  have v := initial A N (9*2^s)
  push_cast at v
  refine le_trans ?_ (add_le_add le_rfl v)
  unfold total
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => exception_le _ _ _

theorem interval_tail (l : 2^t ≤ N) (u : N ≤ 2^(t+1)) (e : s ≤ t) (A D : ℕ) :
    tail D s*N ≤ 2*total A N (exception s D) ∧
      total A N (exception s D) ≤ 2*tail D s*N + 9*2^s := by
  have p : ∀ x, 0 ≤ failure s D x := fun _ => mark_nonneg _
  have q : 0 ≤ tail D s := (avg _).nonneg p
  obtain ⟨a,b⟩ := exception_sandwich A N D s
  have c := (total_mono A l p).trans a
  rw [total_failure e] at c
  have f := total_mono A u p
  rw [total_failure (e.trans (Nat.le_succ _)),pow_succ] at f
  have v : (2:ℝ)^t ≤ N := by exact_mod_cast l
  have w : (N:ℝ) ≤ 2^t*2 := by rw [← pow_succ]; exact_mod_cast u
  constructor
  · linarith only [c,mul_le_mul_of_nonneg_left w q]
  linarith only [b,f,mul_le_mul_of_nonneg_left v q]

end
end ConjectureLab.Collatz.Synchronization
