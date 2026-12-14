module

public import ConjectureLab.CollatzOccupancyCapacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Transporting distinct labels through a contracted prefix

A whole piece has a single early count. Equality of the later
labels after removing that prefix would give equality of the
original labels.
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

theorem labels_after (t : i ≤ H) (h : Set.InjOn (label H) ↑S)
    (a : ∀ x ∈ S, Band i j x) :
    Set.InjOn (orbit shortcut i) ↑S ∧
    Set.InjOn (label (H-i)) ↑(S.image (orbit shortcut i)) := by
  have unique (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S)
      (e : label (H-i) (orbit shortcut i x) = label (H-i) (orbit shortcut i y)) : x = y := by
    apply h hx hy
    rw [label,label,← Nat.add_sub_of_le t,shortcut_orbit_add,shortcut_orbit_add,
      oddSteps_add,oddSteps_add,(a x hx).same (a y hy)]
    exact congrArg (fun z : ℕ × ℕ => (z.1,oddSteps i y + z.2)) e
  constructor
  · exact fun x hx y hy e => unique x y hx hy (congrArg _ e)
  intro x hx y hy e
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  exact congrArg _ (unique r s hr hs e)

theorem contracted_size (t : long k H) (h : Set.InjOn (label H) ↑S)
    (a : Inside B k S) (l : 3 ≤ j) (i : ℕ) :
    (piece S k i j).card ≤ capacity (k-j) := by
  classical
  rcases (piece S k i j).eq_empty_or_nonempty with z|⟨x,hx⟩
  · simp [z]
  obtain ⟨_,e,b⟩ := mem_filter.mp hx
  have sub : piece S k i j ⊆ S := filter_subset _ _
  have g : ∀ y ∈ piece S k i j, Band i j y := fun _ hy => (mem_filter.mp hy).2.2
  have r := b.short
  obtain ⟨v,u⟩ := t.shrink l (by omega) e
  obtain ⟨p,f⟩ := labels_after v (h.mono (show (↑(piece S k i j) : Set ℕ) ⊆ ↑S from sub)) g
  rw [← card_image_of_injOn p]
  refine capacity_bound u (B := origin B i x) ?_ f
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  rw [b.other (g z hz)]
  exact (g z hz).place e (a z (sub hz)).1 (a z (sub hz)).2

theorem all_times (t : long k H) (h : Set.InjOn (label H) ↑S)
    (a : Inside B k S) (l : 3 ≤ j) :
    ∑ i ∈ times k j, ((piece S k i j).card:ℝ) ≤
      (3 * (3/2:ℝ)^j) * capacity (k-j) := by
  refine (sum_le_sum (fun i _ => (Nat.cast_le (α := ℝ)).mpr
    (contracted_size t h a l i))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (times_card _ _) (by positivity)

end
end Occupancy
end ConjectureLab.Collatz
