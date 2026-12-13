module

public import ConjectureLab.CollatzFluxMinimum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Convergence of the finite minima

The finite supports only need to contain each positive vertex
eventually. Nested supports additionally give monotonicity,
strict whenever a positive vertex is added.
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

theorem profile_loss {s : ℕ → Finset ℕ} (hs : ∀ x > 0, ∀ᶠ i in atTop, x ∈ s i)
    (y : ℕ) : ∀ᶠ i in atTop, loss (profile (s i)) y = loss full y := by
  filter_upwards [profile_limit hs (2*y),profile_limit hs (2*(y/3)+1)] with n a b
  simp only [loss,update,incoming,side,a,b]

theorem minimum_limit {s : ℕ → Finset ℕ} (hs : ∀ x > 0, ∀ᶠ i in atTop, x ∈ s i) :
    Tendsto (fun i => price (profile (s i))) atTop (nhds rate) := by
  have t : Tendsto (fun i => ∑' y, loss (profile (s i)) y)
      atTop (nhds (∑' y, loss full y)) := by
    apply tendsto_tsum_of_dominated_convergence conservation.summable
    · exact fun y => tendsto_const_nhds.congr' ((profile_loss hs y).mono fun _ e => e.symm)
    exact Eventually.of_forall fun i y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (loss_nonneg (profile_nonneg _) y)]
      exact loss_mono (profile_le _) y
  rw [conservation.tsum_eq] at t
  have q := t.const_sub 1
  rw [sub_sub_cancel] at q
  exact q.congr' (Eventually.of_forall fun i => by
    simp only [(loss_sum (profile_nonneg (s i)) (profile_sum _)).tsum_eq,sub_sub_cancel,
      profile_price])

def optimum (B : ℕ) := price (profile (Icc 1 B))

theorem optimum_limit : Tendsto optimum atTop (nhds rate) := by
  apply minimum_limit (s := fun n => Icc 1 n)
  exact fun x px => (eventually_ge_atTop x).mono fun _ h => mem_Icc.mpr ⟨px,h⟩

theorem optimum_strict : StrictAnti optimum := by
  apply strictAnti_nat_of_succ_lt
  intro n
  refine minimum_strict (Icc_subset_Icc_right (Nat.le_succ n)) (Nat.succ_pos n)
    (mem_Icc.mpr ⟨Nat.succ_pos n,le_rfl⟩) ?_
  exact fun l => (Nat.lt_succ_self n).not_ge (mem_Icc.mp l).2

theorem finite_glb :
    IsGLB {r | ∃ A : Finset ℕ, ∃ F : ℕ → ℝ, 0 ≤ F ∧ Supported A F ∧ price F = r} rate := by
  constructor
  · rintro r ⟨A,F,h,a,rfl⟩
    exact (minimum_lower A).le.trans (minimum h a)
  intro r hr
  apply ge_of_tendsto optimum_limit
  exact Eventually.of_forall fun n => hr ⟨Icc 1 n,_,profile_nonneg _,profile_support _,rfl⟩

theorem optimum_zero : NoEscape ↔ Tendsto optimum atTop (nhds 0) :=
  ⟨fun h => (rate_zero.mpr h) ▸ optimum_limit,
    fun h => rate_zero.mp (tendsto_nhds_unique optimum_limit h)⟩

end
end Flux
end ConjectureLab.Collatz
