module

public import ConjectureLab.CollatzInverseComponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The contribution of each odd suffix

An odd first step contributes precisely the slope of the whole
suffix to three times the target. Bounding each contribution by
the largest slope gives a finite inequality. Primitive odd starts
give equality term by term.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

/-- Positive depths only, up to and including d. -/
def part (y d : ℕ) := ∑ i ∈ range d, best y (i+1)

theorem part_succ (y d : ℕ) : part y (d+1) = part y d + best y (d+1) :=
  sum_range_succ _ _

theorem part_mono (y : ℕ) : Monotone (part y) := by
  apply monotone_nat_of_le_succ
  intro d
  rw [part_succ]
  exact le_add_of_nonneg_right (best_pos _ _).le

theorem part_limit (unit : ¬3 ∣ y) :
    Tendsto (part y) atTop (nhds (total y-1)) := by
  have s : Summable fun i => best y (i+1) := (summable_nat_add_iff 1).mpr (converges unit)
  rw [← tail_sum unit]
  exact s.hasSum.tendsto_sum_nat

theorem optimal (a : Primitive x) (unit : ¬3 ∣ y) (h : Path t d x y) :
    cost d y = t := by
  refine (cost_le h).antisymm ?_
  simpa using (synced_price (t := t) (d := d) (k := 0) a unit
    (by rw [pow_zero,one_mul,Frontier.image_of_path h]; exact Same.refl _)).1

/-- Every odd start encountered on the segment is primitive. -/
def PrimitiveOdds (x t : ℕ) := ∀ i < t, orbit shortcut i x % 2 = 1 → Primitive (orbit shortcut i x)

theorem PrimitiveOdds.next (a : PrimitiveOdds x (t+1)) : PrimitiveOdds (shortcut x) t :=
  fun i hi => a (i+1) (by omega)

/-- The sum of the differences between optimal and actual suffix slopes. -/
def loss (y t d x : ℕ) : ℝ := 3*(x : ℝ)*gain t d + part y d - 3*(y : ℝ)

theorem loss_even (y t d : ℕ) (e : x%2=0) :
    loss y (t+1) d x = loss y t d (shortcut x) := by
  have a : 2*(shortcut x : ℝ) = (x : ℝ) := by
    exact_mod_cast (by simp [shortcut,e]; omega : 2*shortcut x=x)
  rw [loss,loss,show gain (t+1) d = gain t d / 2 by
    unfold gain; rw [pow_succ,div_mul_eq_div_div]]
  linarith only [congrArg (fun w => w*gain t d) a]

theorem loss_odd (y t d : ℕ) (e : x%2≠0) :
    loss y (t+1) (d+1) x =
      loss y t d (shortcut x) + (best y (d+1) - gain (t+1) (d+1)) := by
  have a : 2*(shortcut x : ℝ) = 3*x+1 := by
    exact_mod_cast (by simp [shortcut,e]; omega : 2*shortcut x=3*x+1)
  rw [loss,loss,part_succ,gain_add,show gain 1 1 = 3/2 by norm_num [gain]]
  linarith only [congrArg (fun z => z*gain t d) a]

theorem losses (h : Path t d x y) :
    0 ≤ loss y t d x ∧ (¬3 ∣ y → PrimitiveOdds x t → loss y t d x = 0) := by
  induction t generalizing x d with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    simp [loss,part,orbit,oddSteps,gain]
  | succ t ih =>
    let b := oddSteps t (shortcut x)
    have q : Path t b (shortcut x) y := ⟨h.1,rfl⟩
    have count : d = b + if x % 2 = 0 then 0 else 1 := h.2.symm
    by_cases e : x%2=0
    · have ed : d=b := by simpa [e] using count
      rw [ed,loss_even _ _ _ e]
      exact ⟨(ih q).1,fun u a => (ih q).2 u a.next⟩
    · have ed : d = b+1 := by simpa [e] using count
      clear count
      subst d
      rw [loss_odd _ _ _ e]
      refine ⟨add_nonneg (ih q).1 (sub_nonneg.mpr (gain_le h)),fun u a => ?_⟩
      have pr : Primitive x := a 0 (by omega) (by change x%2=1; omega)
      rw [(ih q).2 u a.next,best,optimal pr u h,sub_self,add_zero]

end
end InverseMass
end ConjectureLab.Collatz
