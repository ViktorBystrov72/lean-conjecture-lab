module

public import ConjectureLab.CollatzArrivalRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The same critical rate with first arrivals, prescribed residues and runs

A uniform clock bound gives disjoint intervals of first arrivals
for each odd count d ≥ rowDepth r D b and every sufficiently late
time for that count. Conversely one such time per allowed odd count
bounds the unrestricted clock. The constants can depend on the pattern.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Fusion
open Finset

noncomputable section

open Partners Savings

open Frontier Positions

variable {r D b d t k L x s : ℕ} {ρ : ℝ}

theorem tight_at_rate (h : Rate ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d s : ℕ}, 0 < d → C*ρ^d < 2^s → Tight d s := by
  obtain ⟨C,cp,cap⟩ := h
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro d s hd high
  apply Block.tight (n := 1) (b := 0) _ (by decide) hd
  intro i _
  have l := cap d (2^(0+i)*1) (by positivity)
  have p := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans l) cp
  have g := l.trans_lt ((mul_le_mul_of_nonneg_right (le_max_right 1 C) p).trans_lt high)
  exact_mod_cast g

theorem rows_above (h : Rate ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d s L k r D b x : ℕ}, C*ρ^d < 2^s → ¬3 ∣ x →
      2 ≤ L → rowDepth r D b ≤ d → rowWidth r D b ≤ k →
      Rows (k+s+L) d x k L r D b := by
  obtain ⟨C,cp,a⟩ := tight_at_rate h
  exact ⟨C,cp,fun p u l lo w =>
    rows_of_tight u l (a (by unfold rowDepth at lo; omega) p) lo w⟩

/-- For fixed row data a single exact time must work for all
targets at each sufficiently large odd count. -/
def RowRate (ρ : ℝ) (k L r D b : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d ≥ rowDepth r D b,
    ∃ t : ℕ, (2:ℝ)^t ≤ C*ρ^d ∧ ∀ x : ℕ, ¬3 ∣ x → Rows t d x k L r D b

theorem row_rate (hr : 3 < ρ) (l : 2 ≤ L) (w : rowWidth r D b ≤ k)
    (h : Rate ρ) : RowRate ρ k L r D b := by
  obtain ⟨C,cp,a⟩ := rows_above h
  have p : 0 < C := by linarith
  refine ⟨(2:ℝ)^(k+L+1)*C,by positivity,fun d hd => ?_⟩
  have hi := one_le_mul_of_one_le_of_one_le cp (one_le_pow₀ (by linarith : 1 ≤ ρ) (n := d))
  obtain ⟨j,lo,u⟩ := exists_nat_pow_near hi (by norm_num : (1:ℝ) < 2)
  refine ⟨k+(j+1)+L,?_,fun x hx => a u hx l hd w⟩
  rw [show k+(j+1)+L=k+L+1+j by omega,pow_add 2 (k+L+1),mul_assoc]
  exact mul_le_mul_of_nonneg_left lo (by positivity)

theorem RowRate.clock (hr : 3 < ρ) (h : RowRate ρ k L r D b) : ClockRate ρ := by
  obtain ⟨C,p,a⟩ := h
  let A := (2:ℝ)^(4*rowDepth r D b)
  refine ⟨max C A,lt_of_lt_of_le p (le_max_left _ _),fun d => ?_⟩
  have u : 1 ≤ ρ^d := one_le_pow₀ (by linarith)
  by_cases l : rowDepth r D b ≤ d
  · obtain ⟨t,le,f⟩ := a d l
    have q : worst d ≤ t := worst_le.mpr (fun x hx => (f x hx).cover)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) q).trans
      (le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
  have lo : (2:ℝ)^worst d ≤ A := by
    unfold A
    exact pow_le_pow_right₀ (by norm_num) (by have := (worst_bounds d).2; omega)
  exact (lo.trans (le_max_right _ _)).trans
    (le_mul_of_one_le_right (le_trans p.le (le_max_left _ _)) u)

theorem row_rate_iff (hr : 3 < ρ) (l : 2 ≤ L) (w : rowWidth r D b ≤ k) :
    RowRate ρ k L r D b ↔ Rate ρ :=
  ⟨fun h => (h.clock hr).rate hr,row_rate hr l w⟩

theorem row_endpoint (l : 2 ≤ L) (w : rowWidth r D b ≤ k) :
    RowRate critical k L r D b ↔ ClockRate critical :=
  (row_rate_iff critical_gt_three l w).trans endpoint_iff


theorem tight_uniform :
    ∃ K : ℕ, ∀ {d t : ℕ}, 0 < d → K+Routing.clock d ≤ t → Tight d t := by
  obtain ⟨K,h⟩ := Routing.preimage_rate
  refine ⟨K,?_⟩
  intro d t pd hi
  apply Block.tight (n := 1) (b := 0) _ (by decide) pd
  intro i _
  have u := h (2^(0+i)*1) (by positivity) d
  have l : K*2^Routing.clock d < 2^t := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (show K < 2^K from Nat.lt_two_pow_self) (Nat.two_pow_pos (Routing.clock d)))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hi
  unfold defect
  omega

/-- Uniform over the target, the length of the run, the requested
low digits and the multiplicity, including variable parameters. -/
theorem rows_uniform :
    ∃ K : ℕ, ∀ {t d x k L r D b : ℕ}, ¬3 ∣ x → 2 ≤ L →
      rowDepth r D b ≤ d → rowWidth r D b ≤ k →
      K+Routing.clock d+k+L ≤ t → Rows t d x k L r D b := by
  obtain ⟨K,h⟩ := tight_uniform
  refine ⟨K,?_⟩
  intro t d x k L r D b u l dep w hi
  have p : 0 < d := by unfold rowDepth at dep; omega
  have f := rows_of_tight u l (h p (show K+Routing.clock d ≤ t-(k+L) by omega)) dep w
  rwa [show k+(t-(k+L))+L=t by omega] at f

/-- Every sufficiently late ordinary time H = t+d is available
with an odd count as large as floor((H-K-k-L)*210/629), provided
it covers the initial pattern. -/
theorem rows_ordinary :
    ∃ K : ℕ, ∀ {H d x k L r D b : ℕ}, ¬3 ∣ x → 2 ≤ L →
      rowDepth r D b ≤ d → rowWidth r D b ≤ k →
      210*(K+k+L)+629*d ≤ 210*H →
      ∃ t, t+d=H ∧ Rows t d x k L r D b := by
  obtain ⟨K,h⟩ := rows_uniform
  refine ⟨K,?_⟩
  intro H d x k L r D b u l dep w hi
  exact ⟨H-d,by omega,h u l dep w (by unfold Routing.clock; omega)⟩

end
end Fusion
end ConjectureLab.Collatz
