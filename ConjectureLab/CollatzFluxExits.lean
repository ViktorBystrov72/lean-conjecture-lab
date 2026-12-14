module

public import ConjectureLab.CollatzFluxExhaustion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The deficit outside a finite interval

Only an odd vertex can send mass out of the interval. Its
transported value beats the empty path at the next vertex.
These destinations are pairwise distinct.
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

def boxed (B : ℕ) := profile (Icc 1 B)

def exits (B : ℕ) := (outward B).image shortcut

theorem outside_box (h : B < x) : boxed B x = 0 :=
  profile_support _ _ (fun m => h.not_ge (mem_Icc.mp m).2)

theorem exit_inj (B : ℕ) : Set.InjOn shortcut ↑(outward B) := by
  intro x a y b e
  have l := (mem_outward.mp a).2.1
  have r := (mem_outward.mp b).2.1
  simp only [shortcut,l,r,one_ne_zero,↓reduceIte] at e
  omega

theorem exit_range (h : y ∈ exits B) : B < y := by
  obtain ⟨x,a,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp a).2

theorem outbound (h : x ∈ outward B) :
    (9/4:ℝ) * supply (shortcut x) ≤ discount x * boxed B x := by
  obtain ⟨l,r,_⟩ := mem_outward.mp h
  have p : 0 < x := by omega
  have a := mul_le_mul_of_nonneg_left
    (profile_supply (mem_Icc.mpr (show 1 ≤ x ∧ x ≤ B from ⟨p,l⟩))) (discount_nonneg x)
  have e : Peaks.slope 1 x = 3/2 := by
    simp [Peaks.slope,InverseMass.gain,oddSteps,r]
  refine le_trans ?_ a
  rw [discount,div_mul_cancel₀ _ (supply_pos p).ne',e]
  norm_num

theorem exit_mass (h : x ∈ outward B) :
    update (boxed B) (shortcut x) = discount x * boxed B x := by
  apply le_antisymm _ (update_parent _ rfl)
  have b := outbound h
  have u := supply_nonneg (shortcut x)
  refine update_le_iff.mpr ⟨by linarith only [b,u],?_⟩
  intro z hz
  rcases lt_or_ge B z with e|e
  · rw [outside_box e,mul_zero]
    linarith only [b,u]
  have m : z ∈ outward B :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le e),hz.symm ▸ (mem_filter.mp h).2⟩
  rw [exit_inj B m h hz]

theorem no_exit (a : B < y) (m : y ∉ exits B) : update (boxed B) y = supply y := by
  refine le_antisymm (update_le_iff.mpr ⟨le_rfl,fun x hx => ?_⟩) (update_supply _ _)
  have b : B < x := by
    by_contra! l
    exact m (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),
      hx.symm ▸ a⟩,hx⟩)
  rw [outside_box b,mul_zero]
  exact supply_nonneg _

theorem deficit_inside (h : y ≤ B) : deficit (boxed B) y = 0 := by
  rcases eq_or_ne y 0 with rfl|p
  · simp [deficit,update,side,discount,boxed]
    exact profile_nonneg _ _
  rw [deficit,boxed,profile_update (mem_Icc.mpr ⟨Nat.pos_of_ne_zero p,h⟩),sub_self,max_self]

theorem deficit_outside (h : B < y) : deficit (boxed B) y = update (boxed B) y := by
  rw [deficit,outside_box h,sub_zero,max_eq_right ((supply_nonneg _).trans (update_supply _ _))]

end
end Flux
end ConjectureLab.Collatz
