module

public import ConjectureLab.CollatzOccupancyRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Canonical sources at a finite odd depth

At every earlier clock a source is determined by its label,
even if the available depths vary with the sources. This
holds throughout an interval of arbitrary location.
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

open Periods.Intervals Partners

theorem leaders_inj (h : ∀ x ∈ S, OddMass.Leader H x) :
    Set.InjOn (label H) ↑S := by
  intro x hx y hy e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  have l := (h _ hx).earlier (oddSteps_le H x)
  rw [b] at l
  apply l.unique ((h _ hy).earlier (oddSteps_le H y))
  rw [restore,← a,← restore,b]

theorem leaders_bound (a : Inside B k S) (l : long k H)
    (h : ∀ x ∈ S, ∃ d ≥ H, OddMass.Leader d x) : normal k * S.card ≤ density k := by
  have b (x : ℕ) (u : x ∈ S) : OddMass.Leader H x := by
    obtain ⟨_,g,t⟩ := h x u
    exact t.earlier g
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (capacity_bound l a (leaders_inj b))) (normal_pos k).le

theorem heads_packed : Packed {x | OddMass.Head x} := by
  intro B k S u e
  have h : long k (k*(k+3)) := by unfold long; omega
  have r := leaders_bound e h fun x hx =>
    ⟨_,le_rfl,OddMass.Head.leader (u hx) _⟩
  exact r.trans (le_add_of_nonneg_right (overhead_nonneg k))

theorem active_bound (a : Inside (2^k) k S) (l : long k d)
    (h : ∀ x ∈ S, OddMass.Active d x) :
    scale k * ∑ x ∈ S, OddMass.term d x ≤ majorant k := by
  have g := leaders_bound a l (fun x hx => by
    obtain ⟨y,t⟩ := h x hx
    exact ⟨d,le_rfl,t.leader⟩)
  have b (x : ℕ) (hx : x ∈ S) : (2:ℝ)^k * OddMass.term d x ≤ 1 := by
    obtain ⟨_,t⟩ := h x hx
    have r := OddMass.weight_le t.leader.pos d
    rw [OddMass.term,ite_eq_left (h x hx)]
    refine (mul_le_mul_of_nonneg_left r (by positivity)).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_one (by exact_mod_cast t.leader.pos)]
    exact_mod_cast (a x hx).1
  have z := sum_le_sum b
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at z
  rw [scale_eq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left z (normal_pos k).le).trans
    (g.trans (le_add_of_nonneg_right (overhead_nonneg k)))

end
end Occupancy
end ConjectureLab.Collatz
