module

public import ConjectureLab.CollatzHarmonicShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Summable reciprocals of all eligible starts

The same bound works for the union over every depth, with an
explicit geometric error after truncating the set of starts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

variable {s : Finset ℕ}

theorem finite_tail (a : ∀ x ∈ s, Eligible x) (l : ∀ x ∈ s, 32^k ≤ x) :
    ∑ x ∈ s, (1:ℝ)/x ≤ 1300*(243/256:ℝ)^k := by
  suffices ∀ r : ℕ, ∀ u ⊆ s, ∀ j, (∀ x ∈ u, 32^j ≤ x) →
      (∀ x ∈ u, x < 32^(j+r)) → ∑ x ∈ u, (1:ℝ)/x ≤ 1300*(243/256:ℝ)^j from
    this (s.sup id) s (by exact fun _ hx => hx) k l (fun x hx =>
      (le_trans (le_sup (f := id) hx) (Nat.le_add_left _ k)).trans_lt (Nat.lt_pow_self (by decide)))
  intro r
  induction r with
  | zero =>
    intro u _ j low high
    rw [show u = ∅ from eq_empty_of_forall_notMem fun x hx => (high x hx).not_ge (low x hx),
      sum_empty]
    positivity
  | succ r ih =>
    intro u sub j low high
    let p (x : ℕ) := x < 32^(j+1)
    have top := shell_charge (s := u.filter p) (k := j) (fun _ hx => a _ (sub (mem_filter.mp hx).1))
      (fun _ hx => low _ (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
    have rest := ih (u.filter fun x => ¬p x) ((filter_subset _ _).trans sub) (j+1)
      (fun _ hx => le_of_not_gt (mem_filter.mp hx).2) (fun x hx => by
        rw [show j+1+r=j+(r+1) by omega]
        exact high x (mem_filter.mp hx).1)
    rw [← sum_filter_add_sum_filter_not u p]
    apply (add_le_add top rest).trans
    rw [pow_succ]
    linarith only [show (0:ℝ) ≤ (243/256)^j by positivity]

open Classical in
def envelope (x : ℕ) : ℝ := if Eligible x then 1/(x:ℝ) else 0

theorem envelope_nonneg (x : ℕ) : 0 ≤ envelope x := by
  unfold envelope
  split <;> positivity

theorem envelope_tail (s : Finset ℕ) (l : ∀ x ∈ s, 32^k ≤ x) :
    ∑ x ∈ s, envelope x ≤ 1300*(243/256:ℝ)^k := by
  classical
  unfold envelope
  rw [← sum_filter]
  exact finite_tail (fun _ hx => (mem_filter.mp hx).2) fun _ hx => l _ (mem_filter.mp hx).1

theorem envelope_sum (s : Finset ℕ) : ∑ x ∈ s, envelope x ≤ 1300 := by
  classical
  unfold envelope
  rw [← sum_filter]
  simpa only [pow_zero,mul_one] using finite_tail (s := s.filter Eligible) (k := 0)
    (fun _ hx => (mem_filter.mp hx).2) (fun _ hx => (mem_filter.mp hx).2.pos)

theorem envelope_summable : Summable envelope :=
  summable_of_sum_range_le envelope_nonneg fun _ => envelope_sum _

end
end OddMass
end ConjectureLab.Collatz
