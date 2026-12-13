module

public import ConjectureLab.CollatzPeakRays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An escaping orbit eventually follows the same maximizing source

Once two trajectories meet, their remaining steps coincide.
Every orbit in the component of a ray therefore has a fixed origin
and a clock increasing by one on its tail.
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

theorem Ray.chosen (a : Ray x) (i : ℕ) :
    root (orbit shortcut i x) = x ∧ clock (orbit shortcut i x) = i :=
  (winner_iff (shortcut_positive a.1 i)).mp (a.2 i)

theorem Ray.tail (a : Ray x) (e : Linked n x) :
    ∃ i j, ∀ k, root (orbit shortcut (i+k) n) = x ∧
      clock (orbit shortcut (i+k) n) = j+k := by
  obtain ⟨i,j,h⟩ := e
  refine ⟨i,j,fun k => ?_⟩
  rw [shortcut_orbit_add,h,← shortcut_orbit_add]
  exact a.chosen _

theorem along_chain (px : 0 < x) (h : Peak Set.univ (orbit shortcut i x) x i) :
    normalized (orbit shortcut i x) = (Partners.height i x)⁻¹ := by
  rw [normalized,top,value_eq (shortcut_positive px i) (Set.mem_univ _) h,
    slope,gain,Partners.height,inv_div]
  ring

theorem Ray.limit (a : Ray x) :
    Tendsto (fun i => normalized (orbit shortcut i x)) atTop (nhds (survival x)) :=
  (OddMass.height_limit a.1).congr' (Eventually.of_forall fun i =>
    (along_chain a.1 (a.2 i).toPeak).symm)

theorem Ray.strict (a : Ray x) (i : ℕ) :
    survival x < normalized (orbit shortcut i x) := by
  rw [normalized_eq (shortcut_positive a.1 i) (a.2 i).toPeak]
  exact OddMass.survival_lt a.1 _

theorem Ray.component_limit (a : Ray x) (e : Linked n x) :
    Tendsto (fun i => normalized (orbit shortcut i n)) atTop (nhds (survival x)) := by
  obtain ⟨i,j,h⟩ := e
  rw [← tendsto_add_atTop_iff_nat i]
  apply (a.limit.comp (tendsto_add_atTop_nat j)).congr'
  apply Eventually.of_forall
  intro k
  simp only [Function.comp_apply,add_comm k,shortcut_orbit_add,h]

theorem chain_ends (px : 0 < x) (h : ¬Ray x) :
    ∃ i, ∀ y, 0 < y → root y = x → clock y < i := by
  have b : ¬∀ i, Winner Set.univ (orbit shortcut i x) x i := fun r => h ⟨px,r⟩
  push Not at b
  obtain ⟨i,w⟩ := b
  refine ⟨i,fun y py e => ?_⟩
  by_contra! le
  have g := segment py le
  rw [e] at g
  exact w g

end
end Peaks
end ConjectureLab.Collatz
