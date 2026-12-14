module

public import ConjectureLab.CollatzInverseSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# What uniform decay of the inverse mass means

When periodic targets are removed, decay is equivalent to no escape.
Without that removal it also requires a bound on the periodic points.
Both assertions still allow a finite collection of other cycles.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

/-- The quantifiers range only over targets prime to three. -/
def Decay (P : ℕ → Prop) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ M : ℕ, ∀ y ≥ M, ¬3 ∣ y → P y → ratio y < a

theorem unit_tail (pos : 0 < n) : ∃ t, ¬3 ∣ orbit shortcut t n := by
  obtain ⟨t,e⟩ := odd_clock pos 1
  exact ⟨t,unit_target (by omega : 0 < oddSteps t n)⟩

theorem no_escape_iff_cluster :
    NoEscape ↔ ∀ a > 0, ¬Cluster a := by
  constructor
  · intro no a pos c
    obtain ⟨x,u,h,_⟩ := (cluster_iff pos).mp c
    exact no x (by omega) h
  · intro h n pos inj
    obtain ⟨t,u⟩ := unit_tail pos
    exact h _ (limit_pos u (inj.tail t)) (cluster_of_escape u (inj.tail t))

theorem no_escape_iff_decay :
    NoEscape ↔ Decay (fun y => y ∉ Periods.periodicPoints) := by
  constructor
  · intro no a pos
    obtain ⟨k,l⟩ := choose_floor pos
    obtain ⟨B,b⟩ := large_sources k
    refine ⟨B,fun y hy u tr => ?_⟩
    by_contra! bad
    obtain ⟨x,_,v,inj,_⟩ := b y hy u tr (l.trans_le bad)
    exact no x (by omega) inj
  · intro decay
    apply no_escape_iff_cluster.mpr
    rintro a pos ⟨Y,high,u,h⟩
    obtain ⟨M,b⟩ := decay (a/2) (by linarith)
    obtain ⟨i,p,q⟩ := ((high.eventually (eventually_ge_atTop M)).and
      (h.eventually (lt_mem_nhds (by linarith : a/2 < a)))).exists
    exact lt_asymm (b _ p (u i).1 (u i).2) q

theorem cycle_unit (pos : 0 < y) (per : y ∈ Periods.periodicPoints) : ¬3 ∣ y := by
  obtain ⟨p,u,c⟩ := has_circuit per
  have count := (show Savings.Lap y p u from ⟨0,c.path⟩).positive pos c.pos
  have b := unit_target (by rw [c.path.2]; exact count : 0 < oddSteps p y)
  rwa [c.path.1] at b

theorem cycle_ratio (pos : 0 < y) (per : y ∈ Periods.periodicPoints) :
    2 ≤ ratio y := by
  have a : (1:ℝ) ≤ y := by exact_mod_cast pos
  rw [ratio,le_div_iff₀ (by positivity)]
  linarith only [cycle_mass (cycle_unit pos per) per,a]

theorem bounded_cycles (M : ℕ) (h : ∀ y ≥ M, ¬3 ∣ y → ratio y < 2)
    (pos : 0 < y) (per : y ∈ Periods.periodicPoints) : y < M :=
  lt_of_not_ge fun l => (h _ l (cycle_unit pos per)).not_ge (cycle_ratio pos per)

theorem decay_iff :
    Decay (fun _ => True) ↔ NoEscape ∧ ∃ M : ℕ, ∀ y ∈ Periods.periodicPoints, y < M := by
  constructor
  · intro h
    obtain ⟨M,b⟩ := h 2 (by norm_num)
    refine ⟨no_escape_iff_decay.mpr ?_,M+1,fun y per => ?_⟩
    · intro a p
      obtain ⟨N,l⟩ := h a p
      exact ⟨N,fun y hy u _ => l y hy u trivial⟩
    rcases Nat.eq_zero_or_pos y with rfl|pos
    · omega
    exact (bounded_cycles M (fun n l u => b n l u trivial) pos per).trans (by omega)
  · rintro ⟨no,M,b⟩ a p
    obtain ⟨N,l⟩ := no_escape_iff_decay.mp no a p
    exact ⟨M+N,fun y hy u _ => l y (by omega) u (fun per => by have := b y per; omega)⟩

end
end InverseMass
end ConjectureLab.Collatz
