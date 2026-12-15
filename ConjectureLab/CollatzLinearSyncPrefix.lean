module

public import ConjectureLab.CollatzLinearSyncMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leaving few labels while prescribing every low digit
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

theorem below_mean (t : ℕ) (f : ℕ → ℝ) : ∃ z < 2^t, f z ≤ avg t f := by
  by_contra! h
  have p : (∑ _ ∈ range (2^t), avg t f) < ∑ z ∈ range (2^t), f z :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (Nat.two_pow_pos t).ne')
      fun z l => h z (mem_range.mp l)
  have e : avg t (fun _ => avg t f) < avg t f :=
    div_lt_div_of_pos_right p (by positivity)
  rw [avg_const] at e
  exact lt_irrefl _ e

theorem few_at (a : 0 < n) (l : b ≤ n) (u : r < 2^b) (v : D+1 ≤ 2^n)
    (h : (2^200*M)^2 ≤ n) :
    ∃ x < 2^(201*n), x%2^b=r ∧ M*(starts (201*n) D x).card ≤ n := by
  let t := 201*n
  let H := 2^200*M
  have e : H^2 ≤ n := h
  have q := count_mean a l u v (by unfold t; omega : 100*(2*n)+H^2 ≤ t)
    ((Nat.le_self_pow (by decide : 2 ≠ 0) H).trans e)
  obtain ⟨z,k,g⟩ := below_mean (t-b) (fun z => count t D (2^b*z+r))
  refine ⟨2^b*z+r,?_,by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt u],?_⟩
  · have := append_lt k u
    rw [Nat.add_sub_of_le (by unfold t; omega : b ≤ t)] at this
    exact this
  have j := (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) H)).trans q
  unfold H count at j
  norm_num [mul_assoc] at j
  exact_mod_cast j

theorem few (C : ℕ) : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ b ≤ n, ∀ r < 2^b, ∃ x < 2^(201*n), x%2^b = r ∧
      C*Route.readout n^2*(starts (201*n) (2^n-1) x).card ≤ n := by
  filter_upwards [Route.polylog (2^200*C) 2 2,Filter.eventually_ge_atTop 1] with n h e
  rw [mul_assoc] at h
  exact fun b l r u => few_at e l u (by have := Nat.two_pow_pos n; omega) h

end
end ConjectureLab.Collatz.LinearSync
