module

public import ConjectureLab.CollatzPeakThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The limit test includes all positive targets

Every sufficiently high superlevel set agrees with a union of disjoint
rays beyond a threshold depending on the level. Pointwise decay over
all targets excludes escape, with no restriction on possible cycles.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {H : ℕ} {A : Finset ℕ}

variable {α : ℝ}

theorem traces_track (α : ℝ) : Track (traces α) := by
  constructor
  · rintro y ⟨x,h,i,rfl⟩
    exact ⟨x,h,i+1,shortcut_orbit_add i 1 x⟩
  rintro y ⟨x,⟨a,_⟩,i,rfl⟩ z ⟨w,⟨b,_⟩,j,rfl⟩ e
  have f : orbit shortcut (i+1) x = orbit shortcut (j+1) w := by
    rw [shortcut_orbit_add,shortcut_orbit_add j]
    exact e
  obtain rfl := a.unique b ⟨_,_,f⟩
  have h := a.escape f
  rw [Nat.succ.inj h]

theorem tail_count (a : 0 < α) :
    ∃ M, ∀ B ≥ M, ∀ D > 0, ∀ A : Finset ℕ,
      (∀ y ∈ A, B ≤ y ∧ y < B+D ∧ α ≤ normalized y) →
      A.card^20 ≤ 12^20 * D^19 := by
  obtain ⟨M,h⟩ := exact_levels a
  refine ⟨M,fun B b D d A g => Intervals.track_power (B := B) (traces_track α) ?_ d ?_⟩
  · intro x hx
    obtain ⟨l,_,r⟩ := g x hx
    exact (h _ (b.trans l)).1.mp r
  exact fun x hx => ⟨(g x hx).1,(g x hx).2.1⟩

theorem cycle_decay (a : 0 < α) :
    ∃ M, ∀ y ≥ M, y ∈ periodicPoints → normalized y < α := by
  obtain ⟨M,h⟩ := exact_levels a
  refine ⟨M,fun y l per => ?_⟩
  by_contra! e
  obtain ⟨x,⟨r,_⟩,i,rfl⟩ := (h y l).1.mp e
  exact off_cycle (r.escape.tail i) per

theorem decay_iff : NoEscape ↔ Tendsto normalized atTop (nhds 0) := by
  constructor
  · intro no
    apply tendsto_order.2
    constructor
    · intro b l
      filter_upwards [eventually_gt_atTop 0] with y py
      exact l.trans (normalized_pos py)
    intro b l
    obtain ⟨M,h⟩ := threshold_cut l
    filter_upwards [eventually_ge_atTop M] with y hy
    by_contra! e
    have r := (h y hy e).1
    exact no _ r.1 r.escape
  intro a n pn inj
  obtain ⟨x,e,r⟩ := ray_exists pn inj
  have f := tendsto_nhds_unique (r.component_limit e) (a.comp (tendsto_height inj))
  exact (survival_positive_iff r.1).mpr r.escape |>.ne' f

end
end Peaks
end ConjectureLab.Collatz
