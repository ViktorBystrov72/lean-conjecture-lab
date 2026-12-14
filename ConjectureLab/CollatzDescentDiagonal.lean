module

public import ConjectureLab.CollatzDescentScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Vanishing of the rational upper bound

Fix a cutoff first. If all positive starts reach one, all
its finite tests will eventually be empty at the same time.
Larger cutoffs can then be handled by monotonicity.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

theorem cleared (c : CollatzConjecture) (x : ℕ) :
    ∀ᶠ t in atTop, 1 < x → ¬ Stays t x := by
  by_cases p : 1 < x
  · obtain ⟨i,h⟩ := (reachesOne_iff_shortcut x).mp (c x (Nat.zero_lt_of_lt p))
    filter_upwards [eventually_ge_atTop i] with t a
    exact fun _ h' => p.not_ge ((h' i a).trans_eq h)
  exact Eventually.of_forall fun _ h => (p h).elim

theorem tested_empty (c : CollatzConjecture) (j : ℕ) :
    ∀ᶠ t in atTop, tested t j = 0 := by
  have e : ∀ᶠ t : ℕ in atTop, ∀ i ∈ range (2^j), 1 < 2^j+i → ¬ Stays t (2^j+i) :=
    (eventually_all_finset _).mpr fun i _ => cleared c _
  filter_upwards [e] with t h
  have z : survivors t j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨b,p,a⟩ := survivor_iff.mp hi
    exact h i (mem_range.mpr b) p a
  simp [tested,z]

theorem score_empty (c : CollatzConjecture) (k : ℕ) :
    ∀ᶠ t in atTop, score k k t = envelope k := by
  have e : ∀ᶠ t in atTop, ∀ j ∈ range k, tested t j = 0 :=
    (eventually_all_finset _).mpr fun j _ => tested_empty c _
  filter_upwards [e] with t h
  have a : ∑ j ∈ range k, band k t j = 0 :=
    sum_eq_zero fun j b => (ite_eq_left (mem_range.mp b)).trans (h j b)
  rw [score,a,zero_add]

theorem diagonal_le (h : k ≤ n) : diagonal n ≤ score k k n :=
  (score_size h le_rfl n).trans (score_bound le_rfl h n)

theorem diagonal_iff : CollatzConjecture ↔ Tendsto diagonal atTop (nhds 0) := by
  constructor
  · intro c
    apply tendsto_order.mpr
    refine ⟨fun _ l => Eventually.of_forall fun _ => l.trans (score_pos _ _ _),?_⟩
    intro ε p
    obtain ⟨k,b⟩ := (envelope_limit.eventually (gt_mem_nhds p)).exists
    filter_upwards [eventually_ge_atTop k,score_empty c k] with n h z
    exact ((diagonal_le h).trans_eq z).trans_lt b
  intro a x p
  obtain ⟨n,b⟩ := (a.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/4^(Nat.log 2 x)))).exists
  exact score_certificate b p (Nat.lt_pow_succ_log_self (by decide) x)

end
end Descent
end ConjectureLab.Collatz
