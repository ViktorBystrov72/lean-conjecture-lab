module

public import ConjectureLab.CollatzOccupancyOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform interval bound on every individual orbit

No injectivity or convergence assumption on the start is
needed. Only the transient states near the first periodic
point can spoil injectivity at the chosen time.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

open Periods.Intervals

theorem image_inj (h : ↑S ⊆ states n) (g : ∀ x ∈ S, ¬ enters H x) :
    Set.InjOn (label H) ↑S := by
  intro x a y b e
  have z : orbit shortcut H x = orbit shortcut H y := congrArg Prod.fst e
  rcases orbit_compare (h a) (h b) with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact ordered_equal (g _ a) z
  exact (ordered_equal (g _ b) z.symm).symm

theorem orbit_count (h : ↑S ⊆ states n) (a : Inside B k S) (b : long k H) :
    S.card ≤ capacity k + H := by
  classical
  let s := S.filter fun x => ¬ enters H x
  have u : s ⊆ S := filter_subset _ _
  have f : Set.InjOn (label H) ↑s := image_inj
    (fun _ l => h (u l)) fun _ l => (mem_filter.mp l).2
  have g := capacity_bound b (a.subset u) f
  have l : (S.filter (enters H)).card ≤ H :=
    enters.count (n := n) (fun _ r => h (mem_filter.mp r).1) (fun _ r => (mem_filter.mp r).2)
  rw [← card_filter_add_card_filter_not (enters H),Nat.add_comm]
  exact Nat.add_le_add g l

def overhead (k : ℕ) := normal k * ((k:ℝ)*(k+3))

theorem overhead_nonneg (k : ℕ) : 0 ≤ overhead k :=
  mul_nonneg (normal_pos _).le (by positivity)

theorem orbit_block (n k : ℕ) :
    block (bill (states n)) k ≤ density k + overhead k := by
  have h := orbit_count (portion_sub (states n) k) (portion_inside (states n) k)
    (H := k*(k+3)) (by unfold long; omega)
  refine (bill_bound _ _).trans ?_
  have e := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr h) (normal_pos k).le
  push_cast at e
  rw [density,overhead,← mul_add]
  exact e

end
end Occupancy
end ConjectureLab.Collatz
