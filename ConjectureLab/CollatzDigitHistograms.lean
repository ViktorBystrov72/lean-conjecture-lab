module

public import ConjectureLab.CollatzDigitScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer from a block histogram to clocks

A whole bad block can be charged to the preceding block. Every source
in the preceding block misses the common synchronization deadline.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real Synchronization
noncomputable section

variable {σ : Type*} {A B k i j X n H h m t V : ℕ}
variable {L S : σ → Test} {s r : ℕ → σ} {δ : ℝ}

/-- The error in a sum over one block, without division by its length. -/
def Histogram (s r : ℕ → σ) (A k : ℕ) (δ : ℝ) : Prop :=
  ∀ f : σ → ℝ, (∀ c, |f c| ≤ 1) →
    |(∑ i ∈ range k, f (s (A+i+1))) - ∑ j ∈ range k, f (r j)| ≤ δ

def excess (L S : σ → Test) (m X : ℕ) (s r : ℕ → σ) (A k : ℕ) : ℝ :=
  k*score L S m X s A k - mix L S m X r A k

theorem rough (L S : σ → Test) (m X : ℕ) (s r : ℕ → σ) (A k : ℕ) :
    |excess L S m X s r A k| ≤ k*(2*(k:ℝ)) := by
  have e := abs_sub _ _ |>.trans (add_le_add
    (show |(k:ℝ)*score L S m X s A k| ≤ (k:ℝ)*k by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (score_bound _ _ _ _ _ _ _) (Nat.cast_nonneg k))
    (mix_bound L S m X r A k))
  exact e.trans_eq (by ring)

private theorem common {z : ℕ} (q : Histogram s r A k δ)
    (a : ∀ i < k, ∀ c, gain L S m X (A+i+1) c = gain L S m X z c) :
    |excess L S m X s r A k| ≤ k*δ := by
  have w : score L S m X s A k = ∑ i ∈ range k, gain L S m X z (s (A+i+1)) :=
    sum_congr rfl fun i v => a i (mem_range.mp v) _
  have p : mix L S m X r A k = k*∑ i ∈ range k, gain L S m X z (r i) := by
    rw [mix,mul_sum]
    apply sum_congr rfl
    intro j _
    apply Eq.trans (b:=∑ _i ∈ range k, gain L S m X z (r j))
    · exact sum_congr rfl fun i v => a i (mem_range.mp v) _
    simp
  rw [excess,w,p,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_mul_of_nonneg_left (q _ (gain_bound L S m X z)) (Nat.cast_nonneg k)

private theorem charge (L S : σ → Test) (m X : ℕ) (q : Histogram s r (A+k) k δ)
    (v : 2*k ≤ V+1) (a : 0 ≤ δ) (t : ℕ) :
    |excess L S m X s r (A+k) k| ≤ k*(δ+2*errorMass t V A k) := by
  by_cases g : ∃ j < k, Together t V (A+j+1)
  · obtain ⟨j,h,f⟩ := g
    apply le_trans (b:=(k:ℝ)*δ) _ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (mass_nonneg _ _ _ _))) (by positivity))
    apply common (z:=A+j+1) q
    intro i l c
    have w : Same (A+j+1) (A+k+i+1) := by
      have d := f.2 (k+i-j) (by omega)
      rwa [show A+j+1+(k+i-j)=A+k+i+1 by omega] at d
    unfold gain
    rw [same_obs _ (by omega : 0 < A+j+1) (by omega : 0 < A+k+i+1) w]
  have u : errorMass t V A k = k := by
    apply Eq.trans (b:=∑ _i ∈ range k, (1:ℝ))
    · exact sum_congr rfl fun j h => yes (fun e => g ⟨j,mem_range.mp h,e⟩)
    simp
  rw [u]
  exact (rough _ _ _ _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left a) (by positivity))

theorem block_sum (L S : σ → Test) (m X : ℕ)
    (q : ∀ i < B, Histogram s r (A+k*i) k δ)
    (v : 2*k ≤ V+1) (a : 0 ≤ δ) (t : ℕ) :
    |∑ i ∈ range B, excess L S m X s r (A+k*i) k| ≤
      k*(B*δ+2*k+2*errorMass t V A (k*B)) := by
  apply (abs_sum_le_sum_abs _ _).trans
  cases B with
  | zero =>
    simp only [range_zero,sum_empty,Nat.cast_zero,zero_mul,zero_add]
    have := mass_nonneg t V A (k*0)
    positivity
  | succ B =>
    rw [sum_range_succ']
    have e (i : ℕ) (w : i ∈ range B) :
        |excess L S m X s r (A+k*(i+1)) k| ≤ k*(δ+2*errorMass t V (A+k*i) k) := by
      have y := q (i+1) (Nat.succ_lt_succ (mem_range.mp w))
      rw [Nat.mul_succ,← Nat.add_assoc] at y ⊢
      exact charge L S m X y v a t
    have h := sum_le_sum e
    rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,← mass_slice] at h
    rw [Nat.mul_zero,Nat.add_zero,Nat.mul_succ,mass_add,Nat.cast_succ]
    linarith only [h,rough L S m X s r A k,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) a,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (mass_nonneg t V (A+k*B) k)]

end
end ConjectureLab.Collatz.ClockLaw
