module

public import ConjectureLab.CollatzInverseLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# High normalized mass comes from a finite set of starts

Off the periodic points, an arbitrarily small positive threshold
leaves only targets on finitely many forward orbits. The bound on
the starts is explicit. The forward orbits need not be disjoint.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem unit_start (h : orbit shortcut t x = y) (unit : ¬3 ∣ y) :
    ∃ z ≤ 2*x, ¬3 ∣ z ∧ ∃ i, orbit shortcut i z = y := by
  induction t generalizing x with
  | zero =>
    have e : x=y := h
    exact ⟨x,by omega,by rwa [e],0,h⟩
  | succ t ih =>
    have rest : orbit shortcut t (shortcut x) = y := h
    by_cases a : x%2 = 0
    · obtain ⟨z,l,u,q⟩ := ih rest
      refine ⟨z,?_,u,q⟩
      rw [shortcut,ite_eq_left a] at l
      omega
    · exact ⟨shortcut x,by rw [shortcut,ite_eq_right a]; omega,
        by rw [shortcut,ite_eq_right a]; omega,t,rest⟩

theorem short_list (unit : ¬3 ∣ y) (tr : y ∉ Periods.periodicPoints)
    (large : 2600*(243/256:ℝ)^k < ratio y) :
    ∃ x ∈ range (2*32^k), ¬3 ∣ x ∧ ∃ t, orbit shortcut t x = y := by
  have short : ¬Floor (32^k) y := fun h => large.not_ge (ratio_bound unit tr h)
  unfold Floor at short
  push Not at short
  obtain ⟨w,i,e,l⟩ := short
  obtain ⟨x,h,u,q⟩ := unit_start e unit
  exact ⟨x,mem_range.mpr (by omega),u,q⟩

theorem choose_floor {a : ℝ} (pos : 0 < a) :
    ∃ k : ℕ, 2600*(243/256:ℝ)^k < a := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 243/256) (by norm_num)).const_mul 2600
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds pos)).exists

/-- A fixed finite prefix of a fixed orbit misses every sufficiently
large target. -/
theorem late_time (x i : ℕ) :
    ∃ B : ℕ, ∀ y ≥ B, ∀ t, orbit shortcut t x = y → i ≤ t := by
  let f := fun j => orbit shortcut j x
  refine ⟨(range i).sup f + 1,fun y hy t e => ?_⟩
  by_contra! small
  have le : orbit shortcut t x ≤ (range i).sup f := le_sup (f := f) (mem_range.mpr small)
  omega

theorem eventually_periodic (h : ¬InjectiveOrbit x) :
    ∃ i, ∀ t ≥ i, orbit shortcut t x ∈ Periods.periodicPoints := by
  obtain ⟨i,p,pos,e⟩ := (repeated_iff_cycle x).mp h
  refine ⟨i,fun t l => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [shortcut_orbit_add]
  exact ⟨p,pos,Periods.returns_after e _⟩

theorem late_targets (M : ℕ) :
    ∃ B : ℕ, ∀ y ≥ B, y ∉ Periods.periodicPoints →
      ∀ x < M, (∃ t, orbit shortcut t x = y) → InjectiveOrbit x := by
  have single (x : ℕ) : ∃ B : ℕ, ∀ y ≥ B, y ∉ Periods.periodicPoints →
      (∃ t, orbit shortcut t x = y) → InjectiveOrbit x := by
    by_cases inj : InjectiveOrbit x
    · exact ⟨0,fun _ _ _ _ => inj⟩
    obtain ⟨i,h⟩ := eventually_periodic inj
    obtain ⟨B,b⟩ := late_time x i
    exact ⟨B,fun y hy tr ⟨t,e⟩ => (tr (e ▸ h t (b y hy t e))).elim⟩
  choose f hf using single
  exact ⟨(range M).sup f,fun y hy tr x l =>
    hf x y ((le_sup (f := f) (mem_range.mpr l)).trans hy) tr⟩

theorem large_sources (k : ℕ) :
    ∃ B : ℕ, ∀ y ≥ B, ¬3 ∣ y → y ∉ Periods.periodicPoints →
      2600*(243/256:ℝ)^k < ratio y →
      ∃ x ∈ range (2*32^k), ¬3 ∣ x ∧ InjectiveOrbit x ∧ ∃ t, orbit shortcut t x = y := by
  obtain ⟨B,b⟩ := late_targets (2*32^k)
  refine ⟨B,fun y hy unit tr r => ?_⟩
  obtain ⟨x,l,v,h⟩ := short_list unit tr r
  exact ⟨x,l,v,b y hy tr x (mem_range.mp l) h,h⟩

end
end InverseMass
end ConjectureLab.Collatz
