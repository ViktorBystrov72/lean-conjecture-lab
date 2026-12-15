module

public import ConjectureLab.CollatzRouteChunk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting a finite expectation at the first chunk
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

def fits (h k : ℕ) : Prop := ∀ w ∈ flips k, chunk h w ≤ k

def starts (h k : ℕ) := range (k+1-readout h)

theorem mem_starts : j ∈ starts h k ↔ j+readout h ≤ k := by
  rw [starts,mem_range]
  omega

theorem split_at (g : fits h k) (f : List Bool → ℝ) :
    (𝔼 w ∈ flips k, f w) = ∑ j ∈ starts h k, 𝔼 u ∈ flips (j+readout h),
      if skip h u = j then 𝔼 v ∈ flips (k-(j+readout h)), f (u++v) else 0 := by
  calc
    _ = (𝔼 w ∈ flips k, ∑ j ∈ starts h k, if skip h w = j then f w else 0) := by
      apply expect_congr rfl
      intro w hw
      have m : skip h w ∈ starts h k := mem_starts.mpr (g w hw)
      rw [sum_ite_eq]
      simp only [m,↓reduceIte]
    _ = _ := by
      rw [expect_sum_comm]
      apply sum_congr rfl
      intro j hj
      have l := mem_starts.mp hj
      conv_lhs => rw [← Nat.add_sub_of_le l,average_append]
      apply expect_congr rfl
      intro u hu
      have q : j < u.length := by rw [mem_flips.mp hu]; have := readout_min h; omega
      by_cases a : skip h u = j
      · simp only [skip_prefix q,a,↓reduceIte]
      simp only [skip_prefix q,a,↓reduceIte,expect_const_zero]

theorem split_first (g : fits h k) (f : List Bool → ℝ) :
    (𝔼 w ∈ flips k, f (w.take (chunk h w))) =
      ∑ j ∈ starts h k, 𝔼 u ∈ flips (j+readout h),
        if skip h u = j then f u else 0 := by
  rw [split_at g]
  apply sum_congr rfl
  intro j _
  apply expect_congr rfl
  intro u hu
  split
  · rename_i e
    have l := mem_flips.mp hu
    have q : skip h u < u.length := by have := readout_min h; omega
    simp only [chunk,skip_append _ _ q,e,← l,List.take_left,expect_const (has_flips _)]
  rfl

theorem at_stop (g : fits h k) (a f : List Bool → ℝ)
    (step : ∀ u : List Bool, chunk h u = u.length → u.length ≤ k →
      (𝔼 v ∈ flips (k-u.length), a (u++v)) ≤ f u) :
    (𝔼 w ∈ flips k, a w) ≤ 𝔼 w ∈ flips k, f (w.take (chunk h w)) := by
  rw [split_at g,split_first g]
  apply sum_le_sum
  intro j hj
  apply expect_le_expect
  intro u hu
  split
  · have e := mem_flips.mp hu
    have q := step u (by unfold chunk; omega) (e.le.trans (mem_starts.mp hj))
    rw [e] at q
    exact q
  exact le_rfl

end
end ConjectureLab.Collatz.Route
