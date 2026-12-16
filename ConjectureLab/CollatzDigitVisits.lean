module

public import ConjectureLab.CollatzDigitRelative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A mass bound for any test of bounded occupancy on a finite route

The bound also applies to periodic tests. The infinite width in the
packing theorem may be infinite for such a test.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real Fusion Synchronization
open scoped Classical
noncomputable section

variable {A : Test} {N p R P : ℕ}

theorem Budget.shorten (w : Budget A P R) (h : p ≤ P) : Budget A p R := by
  intro t d
  obtain ⟨F,b,f⟩ := w t d
  exact ⟨F,b,fun i u => f i (u.trans h)⟩

theorem Budget.visits (w : Budget A P R) (x : ℕ) :
    (∑ p ∈ range (P+1), obs (shift A p (odds p)) x) ≤ R := by
  obtain ⟨F,b,u⟩ := w.cover x
  have z : ((range (P+1)).filter fun p => event (shift A p (odds p)) x) ⊆ F := by
    intro i h
    obtain ⟨l,v⟩ := mem_filter.mp h
    exact u i (Nat.le_of_lt_succ (mem_range.mp l)) (yes v)
  unfold obs mark
  rw [sum_boole]
  exact_mod_cast (card_le_card z).trans b

theorem Budget.total (w : Budget A P R) (N : ℕ) :
    (∑ p ∈ range (P+1), count (shift A p (odds p)) N) ≤ N*(R:ℝ) := by
  unfold count
  rw [sum_comm]
  exact (sum_le_sum fun i _ => w.visits (i+1)).trans_eq (by simp)

private theorem crude (w : Budget A p R) (N : ℕ) :
    count A N ≤ 3*count (shift A p (odds p)) N + 12*R*(edges N).card := by
  have e : count A N*(3:ℝ)^odds p ≤
      count (shift A p (odds p)) N*2^p + 12*R*(edges N).card*3^odds p := by
    rw [count_starts,count_starts]
    exact_mod_cast copies_transfer w N
  have s : (2:ℝ)^p ≤ 3*3^odds p := by exact_mod_cast (odds_high p).le
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 3^odds p by positivity)
  linarith only [e,mul_le_mul_of_nonneg_left s (count_range (shift A p (odds p)) N).1]

/-- Averaging the transfer inequality over all P+1 route positions. -/
theorem budget_count (w : Budget A P R) (N : ℕ) :
    ((P:ℝ)+1)*count A N ≤ 3*N*R + ((P:ℝ)+1)*(12*R*(edges N).card) := by
  have e : (∑ _p ∈ range (P+1), count A N) ≤
      ∑ p ∈ range (P+1), (3*count (shift A p (odds p)) N + 12*R*(edges N).card) :=
    sum_le_sum fun _ l => crude (w.shorten (Nat.le_of_lt_succ (mem_range.mp l))) N
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at e
  linarith only [e,w.total N]

theorem budget_mass (w : Budget A P R) (x : 0 < N) :
    freq A N ≤ 3*(R:ℝ)/((P:ℝ)+1) + 12*R*(edges N).card/(N:ℝ) := by
  unfold freq
  field_simp
  linarith only [budget_count w N]

end
end ConjectureLab.Collatz.ClockLaw
