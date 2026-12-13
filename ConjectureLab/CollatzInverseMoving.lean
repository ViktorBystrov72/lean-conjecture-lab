module

public import ConjectureLab.CollatzInverseProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Splitting the sum about the current depth

The center at inverse depth d moves as the target advances. On one
side the row has finite support. On the other it is an infinite tail.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

/-- Dominated convergence for nonnegative rows that eventually
attain each individual upper bound. -/
theorem stable_sum {w : ℕ → ℝ} {F : ℕ → ℕ → ℝ} (s : Summable w)
    (pos : ∀ d i, 0 ≤ F d i) (bound : ∀ d i, F d i ≤ w i)
    (exactly : ∀ i, ∀ᶠ d in atTop, F d i = w i) :
    Tendsto (fun d => ∑' i, F d i) atTop (nhds (∑' i, w i)) := by
  have sums (d) : Summable (F d) := Summable.of_nonneg_of_le (pos d) (bound d) s
  refine tendsto_order.mpr ⟨fun a low => ?_,fun a high => ?_⟩
  · obtain ⟨k,b⟩ := (s.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds low)).exists
    have h : ∀ᶠ d in atTop, ∀ i ∈ range k, F d i = w i :=
      (eventually_all_finset _).mpr fun i _ => exactly i
    apply h.mono
    intro d equal
    apply lt_of_lt_of_le _ ((sums d).sum_le_tsum (range k) (fun i _ => pos d i))
    rw [sum_congr rfl equal]
    exact b
  · exact Eventually.of_forall fun d => ((sums d).tsum_le_tsum (bound d) s).trans_lt high

def front (Y : ℕ → ℕ) (d i : ℕ) := if i ≤ d then share (Y d) (d-i) else 0

def back (Y : ℕ → ℕ) (d i : ℕ) := share (Y d) (i+1+d)

theorem split_mass (Y : ℕ → ℕ) (d : ℕ) (unit : ¬3 ∣ Y d) :
    mass (Y d) = (∑' i, front Y d i) + ∑' i, back Y d i := by
  have eq : mass (Y d) = ∑' i, share (Y d) i := ((converges unit).tsum_mul_right _).symm
  have s : Summable (share (Y d)) := (converges unit).mul_right _
  rw [eq,← s.sum_add_tsum_nat_add (d+1)]
  congr 1
  · rw [tsum_eq_sum (s := range (d+1)) (fun i hi => by
      simp [front,show ¬i ≤ d by have := mt mem_range.mpr hi; omega])]
    rw [← sum_range_reflect (share (Y d)) (d+1)]
    exact sum_congr rfl fun i hi => by simp [front,Nat.le_of_lt_succ (mem_range.mp hi)]
  · congr 1
    funext i
    simp only [back,show i+(d+1) = i+1+d by omega]

end
end InverseMass
end ConjectureLab.Collatz
