module

public import ConjectureLab.CollatzTallyFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Forcing the nine words on ordinary trajectories

The height of any counterexample gives windows on the whole
shortcut orbit, including a possible cycle. The window size is
best possible on unrestricted high shortcut segments.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {n i t q : ℕ}

def path (n i : ℕ) := orbit shortcut i n

theorem path_step (n i : ℕ) : Allowed (path n i) (path n (i+1)) := by
  unfold path
  rw [shortcut_orbit_add]
  exact shortcut_allowed _

theorem path_weight (n t : ℕ) : weight (path n) t = oddSteps t n := by
  have eq := track_weight n t t
  rw [min_self,weight] at eq
  rw [weight,← eq]
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [track_first _ _ lt.le,track_first _ _ lt]
  rfl

theorem miss_high (pn : 0 < n) (miss : ¬ ReachesOne step n) (i : ℕ) :
    High ref 27 (path n i) := high_ref ((by decide : 297 ≤ 8192).trans (high_miss pn miss i))

theorem orbit_count (pn : 0 < n) (miss : ¬ ReachesOne step n) (t : ℕ) :
    potential ref 27 (path n t) + t*17 + visits (path n) t =
      potential ref 27 n + 27*oddSteps t n := by
  have h := count reference.toLap (t := t) (fun k _ => miss_high pn miss k)
    (fun k _ => path_step n k)
  rw [path_weight,visit_count] at h
  exact h

theorem cycle_count (pn : 0 < n) (miss : ¬ ReachesOne step n)
    (back : orbit shortcut q n = n) :
    q*17 + visits (path n) q = 27*oddSteps q n := by
  have h := orbit_count pn miss q
  rw [show path n q = n from back] at h
  omega

theorem each_window (pn : 0 < n) (miss : ¬ ReachesOne step n) (i : ℕ) :
    ∃ j < 38, Visit (orbit shortcut (i+j) n) := by
  have hi (j : ℕ) (_ : j < 38) : 8192 ≤ path (orbit shortcut i n) j := by
    rw [path,← shortcut_orbit_add]
    exact high_miss pn miss _
  obtain ⟨j,lt,h⟩ := cover_38 hi (fun k _ => path_step _ k)
  exact ⟨j,lt,by rw [shortcut_orbit_add]; exact h⟩

theorem optimal (B : ℕ) :
    ∃ n, (∀ i ≤ 38, B < orbit shortcut i n) ∧ Visit n ∧ Visit (orbit shortcut 38 n) ∧
      ∀ i, 0 < i → i < 38 → ¬ Visit (orbit shortcut i n) := by
  refine ⟨block B 0,?_,(block_endpoints B).1,?_,?_⟩
  · intro i le
    rw [block_true _ _ le]
    have bound : B < 3^(B+1) := (Nat.lt_succ_self B).trans
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _))
    exact bound.trans_le ((Nat.le_mul_of_pos_left _ (by decide : 0 < 189)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))
  · rw [block_true B 38 le_rfl]; exact (block_endpoints B).2
  · intro i pi lt
    rw [block_true _ _ lt.le]
    exact block_gap B pi lt

theorem some_hit (n : ℕ) :
    ∃ i, 0 < i ∧ i ≤ 38 ∧ (orbit shortcut i n < 8192 ∨ Visit (orbit shortcut i n)) := by
  by_cases miss : ∀ j < 38, 8192 ≤ path (shortcut n) j
  · obtain ⟨j,lt,h⟩ := cover_38 miss (fun k _ => path_step _ k)
    exact ⟨j+1,by omega,by omega,.inr h⟩
  · push Not at miss
    obtain ⟨j,lt,h⟩ := miss
    exact ⟨j+1,by omega,by omega,.inl h⟩

end
end Tally
end ConjectureLab.Collatz
