module

public import ConjectureLab.CollatzInverseFirstSum
public import ConjectureLab.CollatzLaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Separating first arrivals from full circuits

When the target has a least positive period, a cheapest arrival
that has visited the target earlier can be shortened by that
period. Conversely one lap extends every arrival.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

/-- A least positive shortcut period with its odd count. -/
structure Circuit (y p u : ℕ) : Prop where
  pos : 0 < p
  path : Path p u y y
  least : ∀ r, 0 < r → orbit shortcut r y = y → p ≤ r

theorem has_circuit (h : y ∈ Periods.periodicPoints) :
    ∃ p u, Circuit y p u := by
  classical
  change ∃ r, 0 < r ∧ orbit shortcut r y = y at h
  obtain ⟨pos,cl⟩ := Nat.find_spec h
  exact ⟨_,_,pos,⟨cl,rfl⟩,fun _ l e => Nat.find_min' h ⟨l,e⟩⟩

theorem Circuit.below (c : Circuit y p u) (unit : ¬3 ∣ y) : gain p u < 1 := by
  rw [gain,div_lt_one (by positivity),← c.path.2]
  exact_mod_cast cycle_strict_slope (by omega : 0 < y) c.pos c.path.1

theorem transient_fresh (unit : ¬3 ∣ y) (h : y ∉ Periods.periodicPoints) (d : ℕ) :
    Fresh y d := by
  obtain ⟨x,a⟩ := cost_spec d unit
  refine ⟨x,⟨a.1,?_⟩,a.2⟩
  intro i l e
  apply h
  refine ⟨cost d y-i,by omega,?_⟩
  have b := a.1
  rwa [← Nat.add_sub_of_le l.le,shortcut_orbit_add,e] at b

theorem Circuit.remove (c : Circuit y p u) (h : Path t d x y)
    (lt : i < t) (e : orbit shortcut i x = y) :
    ∃ r b, t = r+p ∧ d = b+u ∧ Path r b x y := by
  have rest : orbit shortcut (t-i) y = y := by
    rw [← e,← shortcut_orbit_add,Nat.add_sub_of_le lt.le,h.1,e]
  have le := c.least _ (by omega) rest
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le le
  have a : orbit shortcut j y = y := by
    rwa [eq,shortcut_orbit_add,c.path.1] at rest
  have time : t = i+j+p := by omega
  have b : orbit shortcut (i+j) x = y := by rw [shortcut_orbit_add,e,a]
  refine ⟨i+j,oddSteps (i+j) x,time,?_,b,rfl⟩
  rw [← h.2,time,oddSteps_add,b,c.path.2]

/-- Contribution from extending a shorter inverse path by one lap. -/
def extension (y p u d : ℕ) : ℝ :=
  if u ≤ d then best y (d-u) * gain p u else 0

theorem extension_nonneg (y p u d : ℕ) : 0 ≤ extension y p u d := by
  unfold extension
  split
  · exact (mul_pos (best_pos _ _) (gain_pos _ _)).le
  · exact le_rfl

theorem Circuit.renew (c : Circuit y p u) (unit : ¬3 ∣ y) (d : ℕ) :
    best y d ≤ initial y d + extension y p u d := by
  by_cases h : Fresh y d
  · rw [initial_eq h]
    exact le_add_of_nonneg_right (extension_nonneg _ _ _ _)
  obtain ⟨x,a⟩ := cost_spec d unit
  have earlier : ∃ i < cost d y, orbit shortcut i x = y := by
    by_contra! bad
    exact h ⟨x,⟨a.1,bad⟩,a.2⟩
  obtain ⟨i,l,e⟩ := earlier
  obtain ⟨r,b,t,dq,f⟩ := c.remove a l e
  apply le_add_of_nonneg_of_le (initial_nonneg _ _)
  change gain (cost d y) d ≤ _
  rw [t,dq,extension,ite_eq_left (by omega : u ≤ b+u),Nat.add_sub_cancel,gain_add]
  exact mul_le_mul_of_nonneg_right (gain_le f) (gain_pos _ _).le

theorem extension_sum (y p u n : ℕ) :
    ∑ i ∈ range n, extension y p u i ≤ (∑ i ∈ range n, best y i)*gain p u := by
  have le := sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n ≤ u+n))
    (fun i _ _ => extension_nonneg y p u i)
  apply le.trans
  rw [sum_range_add]
  have h : ∑ i ∈ range u, extension y p u i = 0 := by
    exact sum_eq_zero fun i hi =>
      by simp [extension,not_le.mpr (mem_range.mp hi)]
  rw [h,zero_add,sum_mul]
  exact le_of_eq (sum_congr rfl fun i _ => by simp [extension])

end
end InverseMass
end ConjectureLab.Collatz
