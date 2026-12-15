module

public import ConjectureLab.CollatzMismatchSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded lengths are equivalent to escape and force a limit
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

open scoped Topology

theorem floor_residue (K : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k, 0 < k → k ≤ K → ε ≤ residue k := by
  obtain ⟨i,l,h⟩ := exists_min_image (Icc 1 (K+1)) residue
    (show (Icc 1 (K+1)).Nonempty from ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩)
  exact ⟨_,(Palindrome.residue_bounds (mem_Icc.mp l).1).1,
    fun k a b => h _ (mem_Icc.mpr ⟨a,by omega⟩)⟩

theorem lengths_large (a : 0 < x) (f : Summable (fun i => residue (symbol x i))) :
    Tendsto (symbol x) atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  obtain ⟨ε,g,h⟩ := floor_residue K
  filter_upwards [f.tendsto_atTop_zero.eventually (gt_mem_nhds g)] with i l
  exact le_of_not_gt fun b => not_lt_of_ge (h _ (symbol_pos a i) b.le) l

theorem lengths_bounded (a : 0 < x) (f : ¬InjectiveOrbit x) :
    ∃ K, ∀ i, symbol x i ≤ K := by
  obtain ⟨B,w⟩ := Choices.bounded_of_repeat f
  refine ⟨64*(span B)^15,fun i => ?_⟩
  have l : state x i ≤ B := w _
  have e : span (state x i) ≤ span B := by unfold span; omega
  have c := (jump a i).bounds.2.2
  exact ((le_max_right _ _).trans c.le).trans
    (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left e _))

theorem escape_lengths (a : 0 < x) :
    InjectiveOrbit x ↔ ∀ K, ∃ i, K < symbol x i := by
  constructor
  · intro h K
    obtain ⟨i,g⟩ := eventually_atTop.mp
      (tendsto_atTop.mp (lengths_large a (total a h).2.1) (K+1))
    exact ⟨i,g i le_rfl⟩
  intro g
  by_contra l
  obtain ⟨K,u⟩ := lengths_bounded a l
  obtain ⟨i,b⟩ := g K
  exact b.not_ge (u i)

theorem escape_limit (a : 0 < x) :
    InjectiveOrbit x ↔ Tendsto (symbol x) atTop atTop := by
  refine ⟨fun h => lengths_large a (total a h).2.1,fun h => (escape_lengths a).mpr ?_⟩
  intro K
  obtain ⟨i,g⟩ := eventually_atTop.mp (tendsto_atTop.mp h (K+1))
  exact ⟨i,g i le_rfl⟩

theorem exit_limit (a : 0 < x) (f : InjectiveOrbit x) :
    Tendsto (fun i => phaseOf (state x (i+1))) atTop (𝓝 0) :=
  (total a f).2.2.tendsto_atTop_zero

end
end ConjectureLab.Collatz.Mismatch
