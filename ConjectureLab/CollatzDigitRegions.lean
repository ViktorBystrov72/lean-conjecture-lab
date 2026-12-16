module

public import ConjectureLab.CollatzDigitHistograms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transferring a clock prediction to a region of similar histograms

The synchronization loss can be summed over disjoint regions even if
their histograms and tests differ.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real Synchronization
noncomputable section

variable {σ : Type*} {A B k X n H h m t V u : ℕ}
variable {L S : σ → Test} {s r : ℕ → σ} {δ : ℝ}

theorem region (x : 2^(2*h) ≤ X) (p : A+k*B ≤ X) (hn : 0 < n) (b : Accuracy n H)
    (hm : 0 < m) (down : ∀ c, Lower (L c)) (S : σ → Test)
    (q : ∀ i < B, Histogram s r (A+k*i) k δ) (hk : 0 < k)
    (v : 2*k ≤ V+1) (a : 0 ≤ δ) (t : ℕ) :
    |score L S m X s A (k*B)| ≤
      2*X*allowance m n H h + B*δ + 2*k + 2*errorMass t V A (k*B) := by
  have e := block_sum L S m X q v a t
  unfold excess at e
  rw [sum_sub_distrib,← mul_sum,← score_slice] at e
  have f := mix_slice x p hn b hm down S r
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by positivity)
  rw [← abs_of_pos (show (0:ℝ) < k by positivity),← abs_mul,
    abs_of_pos (show (0:ℝ) < k by positivity)]
  rw [abs_le] at e f ⊢
  constructor <;> linarith only [e.1,e.2,f.1,f.2]

theorem periodic (x : 2^(2*h) ≤ X) (p : A+k*B ≤ X) (hn : 0 < n) (b : Accuracy n H)
    (hm : 0 < m) (down : ∀ c, Lower (L c)) (S : σ → Test)
    (q : ∀ i < B, ∀ j < k, s (A+k*i+j+1) = r j)
    (hk : 0 < k) (v : 2*k ≤ V+1) (t : ℕ) :
    |score L S m X s A (k*B)| ≤
      2*X*allowance m n H h + 2*k + 2*errorMass t V A (k*B) := by
  have f (i : ℕ) (l : i < B) : Histogram s r (A+k*i) k 0 := by
    intro g _
    have d : (∑ j ∈ range k, g (s (A+k*i+j+1))) = ∑ j ∈ range k, g (r j) :=
      sum_congr rfl (fun j z => congrArg g (q i l j (mem_range.mp z)))
    rw [d,sub_self,abs_zero]
  simpa using region x p hn b hm down S f hk v le_rfl t

theorem mass_upper (x : 2^h ≤ X) (w : V+1 ≤ 2^u) (a : 0 < u)
    (e : t = Nat.log 2 X / 2) :
    errorMass t V 0 X ≤ u*X*rate h := by
  have y := (Nat.two_pow_pos h).trans_le x
  have l := Nat.le_log_of_pow_le (by decide : 1 < 2) x
  have f := interval_upper (Nat.pow_log_le_self 2 y.ne')
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le e a w 1
  have g : errorMass t V 0 X = total 1 X (exception t V) :=
    sum_congr rfl fun i _ => by rw [Nat.zero_add,Nat.add_comm _ 1]
  have c : √((h:ℝ)+1) ≤ √((Nat.log 2 X:ℝ)+1) :=
    sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right l 1)
  rw [rate,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  apply (mul_le_mul_of_nonneg_right c (mass_nonneg _ _ _ _)).trans
  rw [g]
  apply f.trans
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) u) (Nat.cast_nonneg (α:=ℝ) X)]

end
end ConjectureLab.Collatz.ClockLaw
