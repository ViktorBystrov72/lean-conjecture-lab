module

public import ConjectureLab.CollatzSevenRuns
import Mathlib.Tactic.Linarith

/-!
# A bound relating the number of runs to the sum of reciprocal weights
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Seven
noncomputable section
open Finset

variable {Y T : ℕ → ℕ} {i n : ℕ}

def weight (Y : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, mass (Y i)

theorem pointwise (r : Run Y T) (w : i+47 < n) (l : ∀ j < n, H ≤ Y j) :
    mass (Y i) ≤ 44/125 * mass (Y (i+47)) + 1/2^15 + penalty Y T i + badcost Y n i := by
  by_cases h : Safe (fun j => Y (i+j)) 47
  · exact (safe_step r (fun j b => l j (by omega)) h).trans
      (le_add_of_nonneg_right ((marked_nonneg Y i).trans (cost_le Y n i)))
  linarith only [unsafe_cost w h,penalty_nonneg Y T i,mass_nonneg (Y (i+47))]

theorem weight_le (l : ∀ i < n, H ≤ Y i) : weight Y n ≤ n := by
  have c := sum_le_sum (s:=range n) (f:=fun i => mass (Y i)) (g:=fun _ => (1:ℝ))
    fun i h => mass_le (l i (mem_range.mp h))
  simpa [weight] using c

private theorem left_sum (b : 47 ≤ n) (l : ∀ i < n, H ≤ Y i) :
    weight Y n ≤ (∑ i ∈ range (n-47), mass (Y i)) + 47 := by
  unfold weight
  conv_lhs => rw [← Nat.sub_add_cancel b,sum_range_add]
  apply add_le_add le_rfl
  have a := weight_le (Y:=fun i => Y (n-47+i)) (n:=47) (fun i h => l _ (by omega))
  simpa only [weight,Nat.cast_ofNat] using a

private theorem right_sum (Y : ℕ → ℕ) (b : 47 ≤ n) :
    ∑ i ∈ range (n-47), mass (Y (i+47)) ≤ weight Y n := by
  unfold weight
  conv_rhs => rw [← Nat.add_sub_of_le b,sum_range_add]
  simp only [Nat.add_comm 47]
  exact le_add_of_nonneg_left (sum_nonneg (fun _ _ => mass_nonneg _))

theorem cost_bound (r : Run Y T) (b : 47 ≤ n) (l : ∀ i < n, H ≤ Y i)
    (u : Set.InjOn Y (range n)) :
    648/1000 * weight Y n ≤ 47 + (n:ℝ)/32768 + 400000000 +
      ∑ i ∈ range (n-47), badcost Y n i := by
  have a := sum_le_sum (s:=range (n-47)) fun i h =>
    pointwise (i:=i) r (by have := mem_range.mp h; omega) l
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range] at a
  have c := penalty_sum r (range (n-47))
    (u.mono (range_mono (by omega))) (fun i h => l i (by have := mem_range.mp h; omega))
  have f : ((n-47 : ℕ):ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  linarith only [c,f,a,left_sum b l,right_sum Y b]

theorem starts_bound (r : Run Y T) (b : 47 ≤ n) (l : ∀ i < n, H ≤ Y i)
    (u : Set.InjOn Y (range n)) :
    648/1000 * weight Y n ≤ 47 + (n:ℝ)/32768 + 400000000 +
      36134/1000 * (starts Y n).card := by
  exact (cost_bound r b l u).trans (add_le_add le_rfl (cost_sum r b l))

theorem ends_bound (r : Run Y T) (b : 47 ≤ n) (l : ∀ i < n, H ≤ Y i)
    (u : Set.InjOn Y (range n)) :
    648/1000 * weight Y n ≤ 47 + (n:ℝ)/32768 + 400000000 +
      36134/1000 * ((ends Y n).card + 1) := by
  have c : ((starts Y n).card:ℝ) ≤ (ends Y n).card + 1 := by
    exact_mod_cast starts_le r (show 0 < n by omega)
  linarith only [starts_bound r b l u,c]

theorem many_ends (r : Run Y T) (l : ∀ i < n, H ≤ Y i)
    (u : Set.InjOn Y (range n)) (q : n ≤ 10^12) (g : 6365666400 ≤ weight Y n) :
    102000000 ≤ (ends Y n).card := by
  have h : 6365666400 ≤ n := by exact_mod_cast g.trans (weight_le l)
  have c : (n:ℝ) ≤ 10^12 := by exact_mod_cast q
  have f : (102000000:ℝ) ≤ (ends Y n).card := by
    linarith only [g,c,ends_bound r (by omega) l u]
  exact_mod_cast f

end
end ConjectureLab.Collatz.Returns.Seven
