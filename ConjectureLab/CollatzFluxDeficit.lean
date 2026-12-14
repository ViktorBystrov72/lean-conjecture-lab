module

public import ConjectureLab.CollatzFluxVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A variational characterization of the escape rate

Every nonnegative summable profile gives an upper bound by
summing its positive deficits. Clipping the profile to the
all-time maximum proves the bound. Iterates from zero approach
it arbitrarily closely.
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

def deficit (F : ℕ → ℝ) (y : ℕ) := max 0 (update F y - F y)

def price (F : ℕ → ℝ) := ∑' y, deficit F y

theorem deficit_nonneg (F : ℕ → ℝ) (y : ℕ) : 0 ≤ deficit F y := le_max_left _ _

theorem deficit_sum (h : 0 ≤ F) (a : Summable F) : Summable (deficit F) := by
  refine Summable.of_nonneg_of_le (deficit_nonneg F) (fun y => ?_) (update_sum h a)
  exact max_le ((supply_nonneg y).trans (update_supply F _)) (sub_le_self _ (h y))

theorem price_eq (h : 0 ≤ F) (a : Summable F) (m : F ≤ update F) :
    price F = changeSum F := by
  have e : deficit F = fun y => update F y - F y :=
    funext fun y => max_eq_right (sub_nonneg.mpr (m y))
  rw [price,e]
  exact ((update_sum h a).hasSum.sub a.hasSum).tsum_eq

theorem clipped_sum (h : 0 ≤ F) (g : 0 ≤ G) (a : Summable F) : Summable (F ⊓ G) :=
  Summable.of_nonneg_of_le (le_inf h g) (fun _ => min_le_left _ _) a

theorem clipped_le (h : 0 ≤ F) (g : 0 ≤ G) (a : Summable F)
    (b : ∀ y, G y < F y → update G y ≤ G y) :
    changeSum (F ⊓ G) ≤ price F := by
  have s := clipped_sum h g a
  have r := update_sum (le_inf h g) s
  have le (y : ℕ) : update (F ⊓ G) y - (F ⊓ G) y ≤ deficit F y := by
    change _ - min (F y) (G y) ≤ _
    rcases le_or_gt (F y) (G y) with l|l
    · rw [min_eq_left l]
      exact le_max_of_le_right (sub_le_sub_right (update_mono inf_le_left y) _)
    rw [min_eq_right l.le]
    exact (sub_nonpos.mpr ((update_mono inf_le_right y).trans (b _ l))).trans
      (deficit_nonneg F y)
  have k := (r.sub s).tsum_le_tsum le (deficit_sum h a)
  rwa [(r.hasSum.sub s.hasSum).tsum_eq] at k

theorem rate_le_price (h : 0 ≤ F) (a : Summable F) : rate ≤ price F := by
  have p : 0 ≤ full := full_nonneg
  exact (change_bound (le_inf h p) (clipped_sum h p a) inf_le_right).trans
    (clipped_le h p a (fun _ _ => (congrFun stationary _).le))

theorem stage_price (n : ℕ) : price (stage n) = increment n :=
  price_eq (stage_nonneg _) (stage_sum _) (stage_mono (Nat.le_succ n))

theorem infimum : IsGLB {r | ∃ F : ℕ → ℝ, 0 ≤ F ∧ Summable F ∧ price F = r} rate := by
  constructor
  · rintro r ⟨F,h,a,rfl⟩
    exact rate_le_price h a
  intro r hr
  apply ge_of_tendsto increment_limit
  exact Eventually.of_forall fun n => hr ⟨_,stage_nonneg n,stage_sum n,stage_price n⟩

end
end Flux
end ConjectureLab.Collatz
