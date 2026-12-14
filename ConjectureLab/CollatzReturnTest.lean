module

public import ConjectureLab.CollatzReturnBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An escape criterion using only the elapsed visit times

On a late escaping tail all pairs of marked endpoints give an
elapsed time within 10.5 of the same linear prediction. Conversely,
an infinite subsequence with bounded lateness forces escape.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

variable {x n : ℕ}

theorem mean_bounds : 28 < meanTime ∧ meanTime < 29 := by
  have h : radix^9 < stride^27 ∧ stride^27 < radix^10 := by decide +kernel
  have pr : (0:ℝ) < radix := by exact_mod_cast radix_pos
  have ps : (0:ℝ) < stride := by exact_mod_cast stride_pos
  have a : (radix:ℝ)^9 < (stride:ℝ)^27 := by exact_mod_cast h.1
  have b : (stride:ℝ)^27 < (radix:ℝ)^10 := by exact_mod_cast h.2
  have l := Real.log_lt_log (by positivity) a
  have u := Real.log_lt_log (by positivity) b
  rw [Real.log_pow,Real.log_pow] at l u
  push_cast at l u
  have w := width_pos
  unfold meanTime angle
  constructor <;> field_simp <;> unfold width <;> linarith only [l,u]

theorem Marked.lower (m : Marked x) (n : ℕ) :
    n*meanTime - 51/5 ≤ (ticks n x:ℝ) := by
  rw [m.timeline]
  linarith only [(delay_bounds m.hit).1,(delay_bounds (m.iterate n).hit).2,
    drift_nonneg m.pos (ticks n x)]

theorem Marked.precise (m : Marked x) (small : driftAt (ticks n x) x < 1/90) :
    |(ticks n x:ℝ) - n*meanTime| < 21/2 := by
  have low := m.lower n
  rw [abs_lt]
  exact ⟨by linarith only [low],by linarith only [m.timeline n,small,
    (delay_bounds m.hit).2,(delay_bounds (m.iterate n).hit).1]⟩

theorem late_precise (inj : InjectiveOrbit x) :
    ∃ J : ℕ, ∀ i ≥ J, Visit (path x i) →
      ∀ n : ℕ, |(ticks n (path x i):ℝ) - n*meanTime| < 21/2 := by
  obtain ⟨J,small⟩ := late_drift (show (0:ℝ) < 1/90 by norm_num) inj
  refine ⟨J,fun i l v n => ?_⟩
  have p : 0 < path x i := by
    obtain ⟨a,h⟩ := v
    exact lt_of_lt_of_le (small_words _ h).1 (Nat.div_le_self _ _)
  have miss : ¬ReachesOne step (path x i) := by
    intro one
    obtain ⟨k,q⟩ := (reachesOne_iff_shortcut _).mp one
    obtain ⟨j,h⟩ := (injectiveOrbit_iff_escape _).mp (inj.tail i) 3
    have bad : 3 ≤ 2 := (h (k+j) (by omega)).trans (past_one q (by omega))
    omega
  exact (show Marked (path x i) from ⟨p,miss,v⟩).precise (small i l _)

theorem Marked.escape_of_subsequence (m : Marked x) (C : ℝ)
    (h : ∀ N : ℕ, ∃ n ≥ N, (ticks n x:ℝ) ≤ n*meanTime+C) : InjectiveOrbit x := by
  apply (injectiveOrbit_iff_adjusted m.pos).mpr
  refine ⟨2*(Real.exp (((C+51/5)/27)*width)*x),fun i => ?_⟩
  obtain ⟨n,le,u⟩ := h i
  have l : driftAt (ticks n x) x ≤ (C+51/5)/27 := by
    linarith only [m.timeline n,u,(delay_bounds m.hit).1,(delay_bounds (m.iterate n).hit).2]
  rw [driftAt,div_le_iff₀ width_pos,Real.log_le_iff_le_exp (gain_pos m.pos _),
    gain,div_le_iff₀ (by exact_mod_cast m.pos : (0:ℝ) < x)] at l
  exact (adjusted_mono (le.trans (ticks_spec n x).1) x).trans
    ((height_bounds m.pos _).2.trans (mul_le_mul_of_nonneg_left l (by norm_num)))

theorem Marked.escape_iff (m : Marked x) :
    InjectiveOrbit x ↔ ∃ j : ℕ, ∀ n : ℕ,
      |(ticks n (state j x):ℝ) - n*meanTime| < 21/2 := by
  constructor
  · intro inj
    obtain ⟨J,h⟩ := late_precise inj
    obtain ⟨l,_,w⟩ := ticks_spec J x
    refine ⟨J,?_⟩
    have v := (m.iterate J).hit
    rw [w] at v ⊢
    exact h _ l v
  · rintro ⟨j,t⟩
    have p := (m.iterate j).escape_of_subsequence (21/2)
      (fun n => ⟨n,le_rfl,by linarith only [(abs_lt.mp (t n)).2]⟩)
    rw [(ticks_spec j x).2.2] at p
    intro i k eq
    apply p
    change orbit shortcut i x = orbit shortcut k x at eq
    change orbit shortcut i (orbit shortcut (ticks j x) x) =
      orbit shortcut k (orbit shortcut (ticks j x) x)
    rw [← shortcut_orbit_add,← shortcut_orbit_add,add_comm _ i,add_comm _ k,
      shortcut_orbit_add i,shortcut_orbit_add k,eq]


end
end ReturnRotation
end ConjectureLab.Collatz
