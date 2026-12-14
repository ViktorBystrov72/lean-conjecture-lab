module

public import ConjectureLab.CollatzFluxIdentity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exact rate of increase of the total mass

Pass to the limit in the loss at each target. Conservation gives
a summable majorant, and hence the limit of both the increments
and their arithmetic means.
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

theorem rate_nonneg : 0 ≤ rate := tsum_nonneg remainder_nonneg

theorem loss_limit :
    Tendsto (fun n => ∑' y, loss (stage n) y) atTop (nhds (1-rate)) := by
  rw [← conservation.tsum_eq]
  apply tendsto_tsum_of_dominated_convergence conservation.summable
  · exact fun y => tendsto_const_nhds.congr' ((stable_loss y).mono fun _ e => e.symm)
  exact Eventually.of_forall fun n y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (loss_nonneg (stage_nonneg n) y)]
    exact loss_mono (stage_le n) y

theorem increment_limit : Tendsto increment atTop (nhds rate) := by
  have a := loss_limit.const_sub 1
  rw [sub_sub_cancel] at a
  exact a.congr' (Eventually.of_forall fun i => by rw [(accounting i).tsum_eq,sub_sub_cancel])

theorem increment_bound (n : ℕ) : rate ≤ increment n :=
  le_of_tendsto increment_limit ((eventually_ge_atTop n).mono fun _ l => increment_anti l)

@[simp] theorem total_zero : total 0 = 0 := by simp [total,stage]

theorem total_eq (n : ℕ) : total n = ∑ i ∈ range n, increment i := by
  simp only [increment,sum_range_sub,total_zero,sub_zero]

theorem average_limit : Tendsto (fun n : ℕ => total n / (n:ℝ)) atTop (nhds rate) :=
  increment_limit.cesaro.congr' (Eventually.of_forall fun n => by
    simp only [← total_eq,div_eq_inv_mul])

theorem total_lower (n : ℕ) : n*rate ≤ total n := by
  rw [total_eq]
  simpa using sum_le_sum (s := range n) (fun i _ => increment_bound i)

theorem ray_bound (h : Ray x) : survival x ^ 2 ≤ rate := by
  have a := remainder_sum.le_tsum x (fun y _ => remainder_nonneg y)
  rwa [remainder,ite_eq_left h] at a

theorem escape_bound (hx : 0 < x) (h : InjectiveOrbit x) : survival x ^ 2 ≤ rate := by
  obtain ⟨z,l,r⟩ := ray_exists hx h
  exact (pow_le_pow_left₀ (survival_bounds x).1
    (r.optimal.strongest x hx (linked_symm l)) _).trans (ray_bound r)

theorem rate_zero : rate = 0 ↔ NoEscape := by
  constructor
  · intro e x hx h
    exact (pow_pos ((survival_positive_iff hx).mpr h) 2).not_ge
      ((escape_bound hx h).trans_eq e)
  intro no
  have eq : remainder = 0 := by
    funext x
    have h : ¬Ray x := fun r => no x r.1 r.escape
    rw [remainder,ite_eq_right h]
    rfl
  simp [rate,eq]

theorem sublinear : NoEscape ↔ Tendsto (fun n : ℕ => total n / (n:ℝ)) atTop (nhds 0) :=
  ⟨fun h => (rate_zero.mpr h) ▸ average_limit,
    fun h => rate_zero.mp (tendsto_nhds_unique average_limit h)⟩

end
end Flux
end ConjectureLab.Collatz
