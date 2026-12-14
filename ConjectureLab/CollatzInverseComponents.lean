module

public import ConjectureLab.CollatzInverseMoving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Evaluating the limit by the primitive classes

A complete forward and backward list has summable balance weights.
Each fixed summand in the moving frame eventually equals the weight
of the corresponding primitive class.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

variable {T Y X Z f g : ℕ → ℕ}

theorem Readings.front_limit (h : Readings n T Y) (unit : ¬3 ∣ n)
    (inj : InjectiveOrbit n) (c : ∀ i, Core n i (f i) (X i)) :
    Tendsto (fun d => ∑' i, front Y d i) atTop (nhds (∑' i, survival (X i))) := by
  have pos : 0 < n := by omega
  apply stable_sum ((separated_forward pos inj c).weights fun i => (c i).prim.pos)
  · intro d i
    unfold front
    split
    · exact share_nonneg _ _
    · exact le_rfl
  · intro d i
    unfold front
    split
    · rename_i le
      exact (h.left_bound unit (c i) le).2
    · exact (survival_bounds _).1
  · intro i
    apply (h.left_exact unit (c i)).mono
    exact fun d b => by rw [front,ite_eq_left b.1,b.2.2]

theorem Readings.back_limit (h : Readings n T Y) (unit : ¬3 ∣ n)
    (inj : InjectiveOrbit n) (a : Core n 0 r z)
    (c : ∀ i, Primitive (Z i) ∧ Core (Z i) i (g i) z) :
    Tendsto (fun d => ∑' i, back Y d i) atTop (nhds (∑' i, survival (Z (i+1)))) := by
  have sparse := separated_reverse (a.injective (by omega) inj) c
  have s := sparse.weights (fun i => (c i).1.pos)
  apply stable_sum ((summable_nat_add_iff 1).mpr s)
  · exact fun _ _ => share_nonneg _ _
  · exact fun d i => (h.right_bound unit a (c (i+1)).1 (c (i+1)).2 d).2
  · intro i
    exact (h.right_exact unit a (c (i+1)).1 (c (i+1)).2).mono fun _ e => e.2

/-- Every primitive class on the two-sided chain contributes its
balance weight once. The backward sum omits the common origin. -/
theorem component_formula (unit : ¬3 ∣ n) (inj : InjectiveOrbit n)
    (a : ∀ i, Core n i (f i) (X i))
    (b : ∀ i, Primitive (Z i) ∧ Core (Z i) i (g i) (X 0)) :
    limit n = (∑' i, survival (X i)) + ∑' i, survival (Z (i+1)) := by
  have pos : 0 < n := by omega
  obtain ⟨T,Y,h⟩ := readings pos
  have left := h.front_limit unit inj a
  have right := h.back_limit unit inj (a 0) b
  apply tendsto_nhds_unique ((mass_tends unit inj).comp (h.times pos))
  apply (left.add right).congr'
  refine Eventually.of_forall fun d => ?_
  dsimp only [Function.comp_apply]
  rw [(h.path pos d).1,split_mass Y d (h.unit unit d)]

theorem component_chains (unit : ¬3 ∣ n) (inj : InjectiveOrbit n) :
    ∃ X Z f g : ℕ → ℕ, (∀ i, Core n i (f i) (X i)) ∧
      (∀ i, Primitive (Z i) ∧ Core (Z i) i (g i) (X 0)) ∧
      limit n = (∑' i, survival (X i)) + ∑' i, survival (Z (i+1)) := by
  choose f X a using core_exists (by omega : 0 < n) inj
  choose Z g b using backwards (a 0).prim
  exact ⟨X,Z,f,g,a,b,component_formula unit inj a b⟩

end
end InverseMass
end ConjectureLab.Collatz
