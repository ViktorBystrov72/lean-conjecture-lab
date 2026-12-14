module

public import ConjectureLab.CollatzMinimumLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Eventual separation of the minimizing targets under escape

At all sufficiently large depths a minimizing path can be chosen
from a fixed finite set of starts with the same maximal positive
balance weight. Equal targets then force equal labels.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem peak_positive (h : ¬NoEscape) : 0 < peakLimit :=
  lt_of_le_of_ne ((survival_bounds 1).1.trans (survival_le_peak (by decide)))
    (fun e => h (peak_zero_iff.mp e.symm))

theorem peak_strict (p : 0 < d) : peakLimit < peak d := by
  have l : peakLimit ≤ peak (d+1) := le_of_tendsto peak_converges
    ((eventually_gt_atTop (d+1)).mono fun _ e => (peak_lt (Nat.succ_pos d) e).le)
  exact l.trans_lt (peak_lt p (Nat.lt_succ_self d))

theorem top_sources (h : ¬NoEscape) : ∃ B, ∀ᶠ d in atTop,
    ∃ x < B, 0 < x ∧ survival x = peakLimit ∧ Path (time d) d x (target d) := by
  classical
  obtain ⟨k,a⟩ := threshold_exists (peak_positive h)
  refine ⟨2^k,((eventually_ge_atTop 1).and (sources_stable a)).mono ?_⟩
  intro d w
  obtain ⟨x,u,v⟩ := peak_source w.1
  have s : x ∈ sources d peakLimit :=
    mem_sources.mpr ⟨u,by rw [v]; exact peak_strict w.1⟩
  have l := sources_small a s
  rw [w.2] at s
  have b := (mem_filter.mp s).2.2
  obtain ⟨y,c⟩ := u
  have p := c.leader.pos
  refine ⟨x,l,p,(survival_le_peak p).antisymm b,target_path p ?_⟩
  have e : level d x = normalized d := inv_injective (v.trans (peak_normalized w.1))
  rw [level,normalized,div_left_inj₀ (by positivity)] at e
  exact_mod_cast e

theorem targets_separate (h : ¬NoEscape) :
    ∃ N, Set.InjOn target (Set.Ici N) := by
  obtain ⟨_,f⟩ := top_sources h
  obtain ⟨N,g⟩ := eventually_atTop.mp f
  refine ⟨N,?_⟩
  intro i hi j hj e
  obtain ⟨_,_,_,a,r⟩ := g i hi
  obtain ⟨_,_,_,b,s⟩ := g j hj
  have u := (gain_balance r).trans a
  have v := (gain_balance s).trans b
  rw [e] at u
  have p : survival (target j) ≠ 0 := fun l =>
    (peak_positive h).ne' (by rw [← v,l,mul_zero])
  exact (Midpoints.gain_eq (mul_right_cancel₀ p (u.trans v.symm))).2

theorem unbounded (h : NoEscape) (M : ℝ) : ∃ d, M < normalized d := by
  obtain ⟨N,e⟩ := exists_nat_gt (max M 1)
  have p := (lt_of_le_of_lt (le_max_right _ _) e)
  have pn : 0 < (N:ℝ) := by linarith
  have z := peak_converges
  rw [peak_zero_iff.mpr h] at z
  obtain ⟨d,a,b⟩ := ((eventually_ge_atTop 1).and
    (z.eventually (gt_mem_nhds (show (0:ℝ) < (N:ℝ)⁻¹ by positivity)))).exists
  rw [peak_normalized a,inv_lt_inv₀ (normalized_pos _) pn] at b
  exact ⟨d,((le_max_left _ _).trans_lt e).trans b⟩

end
end Minima
end ConjectureLab.Collatz
