module

public import ConjectureLab.CollatzFluxTwentySeven
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A box with a two-step maximizing path

Only 5 leaves the box in one step. Its parent 3 raises
the maximum, and no smaller start ever leaves.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

variable {C : Finset ℕ}

theorem five_out : outward 5 = {5} := by
  ext x
  rw [mem_outward,mem_singleton]
  omega

theorem five_profile : boxed 5 3 = 1/12 ∧ boxed 5 5 = 3/40 := by
  have h3 : update (boxed 5) 3 = boxed 5 3 :=
    profile_update (by decide : 3 ∈ Icc (1:ℕ) 5)
  have h5 : update (boxed 5) 5 = boxed 5 5 :=
    profile_update (by decide : 5 ∈ Icc (1:ℕ) 5)
  have e3 : boxed 5 3 = 1/12 := by
    rw [← h3]
    norm_num [update,side,outside_box (by decide : 5 < 6),supply]
  refine ⟨e3,?_⟩
  rw [← h5]
  norm_num [update,side,outside_box (by decide : 5 < 10),e3,
    discount_exact (by decide : 0 < 3),shortcut,supply]

theorem five_exit : update (boxed 5) 8 = 9/128 := by
  have h : 5 ∈ outward 5 := by rw [five_out]; exact mem_singleton_self _
  change update (boxed 5) (shortcut 5) = _
  rw [exit_mass h,five_profile.2,discount_exact (by decide)]
  norm_num [shortcut]

theorem five_optimum : optimum 5 = 257/1152 := by
  rw [optimum_eq,five_out,sum_singleton,extra,five_profile.2,discount_exact (by decide)]
  norm_num [shortcut,supply]

theorem five_crest : crest 5 = 9/128 := by
  have e : exits 5 = {8} := by rw [exits,five_out,image_singleton]; rfl
  have h : update (boxed 5) 6 = supply 6 :=
    no_exit (by decide) (by rw [e]; decide)
  refine le_antisymm (sup'_le _ _ ?_) (five_exit.symm.trans_le (outside_le (by decide : 5 < 8)))
  intro y a
  rw [candidates,e,mem_insert,mem_singleton] at a
  rcases a with rfl|rfl
  · rw [h]
    norm_num [supply]
  exact five_exit.le

theorem five_least : least 5 = 3 := by
  have a : Above 5 3 := ⟨by decide,2,by decide⟩
  apply le_antisymm a.lower
  by_contra! l
  obtain ⟨p,t,e⟩ := least_spec 5
  have low (i : ℕ) : orbit shortcut i (least 5) ≤ 2 := by
    induction i with
    | zero => exact Nat.le_of_lt_succ l
    | succ i ih =>
      rw [shortcut_orbit_add]
      change shortcut _ ≤ _
      generalize orbit shortcut i (least 5) = v at *
      unfold shortcut
      split <;> omega
  exact (low t).not_gt (by omega)

end
end Flux
end ConjectureLab.Collatz
