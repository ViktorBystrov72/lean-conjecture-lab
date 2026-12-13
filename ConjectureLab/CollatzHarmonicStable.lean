module

public import ConjectureLab.CollatzHarmonicThresholds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The boundary of the limiting count is included

A start with limiting weight exactly at the threshold stays
strictly above it at all sufficiently large finite depths.
This identifies the stable count at every positive threshold.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

variable {c : ℝ}

open Classical in
def heavy (k : ℕ) (c : ℝ) := (range (2^k)).filter fun x => Head x ∧ c ≤ survival x

theorem source_test (x : ℕ) (c : ℝ) :
    ∀ᶠ d in atTop, x ∈ sources d c ↔ Head x ∧ c ≤ survival x := by
  by_cases h : Head x
  · by_cases l : c ≤ survival x
    · exact h.active.mono fun d a => iff_of_true
        (mem_sources.mpr ⟨a,l.trans_lt (survival_lt h.prim.pos d)⟩) ⟨h,l⟩
    exact ((weight_limit h.prim.pos).eventually (gt_mem_nhds (lt_of_not_ge l))).mono
      fun d e => iff_of_false (fun m => (mem_sources.mp m).2.not_ge e.le) (fun a => l a.2)
  exact (inactive h).mono fun d e =>
    iff_of_false (fun m => e (mem_sources.mp m).1) (fun a => h a.1)

theorem sources_stable (h : 1/(2:ℝ)^k ≤ c) :
    ∀ᶠ d in atTop, sources d c = heavy k c := by
  classical
  have a : ∀ᶠ d in atTop, ∀ x ∈ range (2^k),
      x ∈ sources d c ↔ Head x ∧ c ≤ survival x :=
    (eventually_all_finset _).mpr fun x _ => source_test x c
  apply a.mono
  intro d f
  ext x
  rw [heavy,mem_filter]
  exact ⟨fun b => ⟨mem_range.mpr (sources_small h b),
      (f x (mem_range.mpr (sources_small h b))).mp b⟩,
    fun b => (f x b.1).mpr b.2⟩

theorem stable_count (h : 1/(2:ℝ)^k ≤ c) :
    ∀ᶠ d in atTop, (large d c).card = (heavy k c).card :=
  (sources_stable h).mono fun d e => by rw [← sources_card,e]

theorem heavy_sub (h : 1/(2:ℝ)^k ≤ c) (l : k ≤ d) : heavy k c ⊆ sources d c := by
  obtain ⟨n,b,e⟩ := ((eventually_ge_atTop d).and (sources_stable h)).exists
  rw [← e]
  exact sources_later h l b

theorem heavy_iff (h : 1/(2:ℝ)^k ≤ c) :
    (heavy k c).Nonempty ↔ ∃ x : ℕ, c ≤ survival x := by
  classical
  have p : 0 < c := lt_of_lt_of_le (by positivity) h
  constructor
  · rintro ⟨x,m⟩
    exact ⟨x,(mem_filter.mp m).2.2⟩
  · rintro ⟨x,l⟩
    have px : 0 < x := by
      by_contra! e
      rw [Nat.eq_zero_of_le_zero e,survival_balance.zero_start (by decide)] at l
      exact p.not_ge l
    obtain ⟨z,a,b⟩ := head_weight px ((survival_positive_iff px).mp (p.trans_le l))
    obtain ⟨d,e,f⟩ := ((sources_stable h).and (source_test z c)).exists
    rw [← e]
    exact ⟨z,f.mpr ⟨a,l.trans b⟩⟩

end
end OddMass
end ConjectureLab.Collatz
