module

public import ConjectureLab.CollatzBlockSmoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform upper bounds from fresh-block estimates

Start with a uniform ceiling for a local cost and subtract the
constant from the transfer bound at each smoothing. Only a bounded
endpoint charge is incurred before the desired slope is reached.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

variable {m : ℕ} {f : ℕ → ℝ} {A c : ℝ}

theorem Ceiling.deficit (h : Ceiling m A f) {lo hi : ℝ}
    (low : ∀ x, lo ≤ f x) (high : ∀ x, f x ≤ hi) (room : A+1 ≤ hi) :
    Rich 3 m (hi-lo) (fun x => hi-f x) := by
  refine ⟨?_,fun x => sub_nonneg.mpr (high x),fun x =>
    sub_le_sub le_rfl (low x),fun x => ?_⟩
  · intro x i
    simp only [h.loc x]
  · rw [cell,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    have a := h.bound x
    rw [cell] at a
    linarith only [a,mul_le_mul_of_nonneg_left room (show (0:ℝ) ≤ 3^m by positivity)]

private theorem reduce
    (hc : 0 < c)
    (tr : ∀ (m : ℕ) (B : ℝ), ∃ T : ℕ, 0 < T ∧
      ∀ N ≥ T, ∀ g, Rich 3 m B g → ∀ x, c*N ≤ total N g x) (d : ℕ) (lo A : ℝ)
    (h : Ceiling m A f) (low : ∀ x, lo ≤ f x) (high : ∀ x, f x ≤ A+1+d*c) :
    ∃ C : ℝ, ∀ N x, total N f x ≤ N*(A+1)+C := by
  induction d generalizing m f with
  | zero =>
    refine ⟨0,fun N x => ?_⟩
    have b := total_mono (g := fun _ => A+1+(↑(0:ℕ))*c) high N x
    simpa only [total_const,Nat.cast_zero,zero_mul,add_zero] using b
  | succ d ih =>
    let M := A+1+((d+1:ℕ):ℝ)*c
    have room : A+1 ≤ M := le_add_of_nonneg_right (by positivity)
    obtain ⟨T,ht,step⟩ := tr m (M-lo)
    have next_bound (x : ℕ) : smooth T f x ≤ A+1+d*c := by
      have a := step T le_rfl _ (h.deficit low high room) x
      unfold M at a
      rw [total_sub,total_const,Nat.cast_add,Nat.cast_one] at a
      rw [smooth,div_le_iff₀ (by positivity)]
      linarith only [a]
    obtain ⟨C,all⟩ := ih (h.smooth ht) (fun x => (smooth_bounds low high ht x).1) next_bound
    refine ⟨C+T*(M-lo),fun N x => ?_⟩
    have t := smoothing_cost low high ht N x
    apply t.trans
    rw [← add_assoc]
    exact add_le_add_left (all N x) _

/-- Costs whose fresh-block means are at most A admit a uniform
accumulated bound with slope A+1 independent of the starting point. -/
theorem fresh_bound (h : Ceiling m A f) {lo hi : ℝ}
    (low : ∀ x, lo ≤ f x) (high : ∀ x, f x ≤ hi) :
    ∃ C : ℝ, ∀ N x, total N f x ≤ N*(A+1)+C := by
  obtain ⟨c,hc,tr⟩ := transfer
  obtain ⟨d,hd⟩ := exists_nat_gt ((hi-(A+1))/c)
  apply reduce hc tr d lo A h low
  intro x
  linarith only [(div_lt_iff₀ hc).mp hd,high x]

end
end Routing
end ConjectureLab.Collatz
