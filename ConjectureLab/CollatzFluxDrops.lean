module

public import ConjectureLab.CollatzFluxChains
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The drop at a vertex is the drop on its selected chain

Index each positive vertex by its origin and the time since
that origin. This identifies precisely the nonzero terms in
the double series of chain losses.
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

def drop (p : ℕ × ℕ) : ℝ := stock p.1 p.2 - stock p.1 (p.2+1)

def localDrop (y : ℕ) : ℝ := full y - sent y

theorem drop_nonneg : 0 ≤ drop := by
  rintro ⟨x,i⟩
  change 0 ≤ stock x i - stock x (i+1)
  by_cases h : 0 < x ∧ Winner Set.univ (orbit shortcut i x) x i
  · exact (sub_pos.mpr (stock_strict h.1 h.2)).le
  rw [(stock_off h).1,(stock_off h).2,sub_self]

theorem drop_sum (x : ℕ) :
    HasSum (fun i => drop (x,i)) (initial x - remainder x) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => drop_nonneg (x,i))]
  simp only [drop,sum_range_sub',stock_start]
  exact (stock_limit x).const_sub _

theorem stock_vertex (hy : 0 < y) : stock (root y) (clock y) = full y := by
  have h := chosen hy
  have a : Winner Set.univ (orbit shortcut (clock y) (root y)) (root y) (clock y) := by
    rw [read hy]
    exact h
  rw [stock,ite_eq_left ⟨root_pos hy,a⟩,full_origin hy]

theorem stock_next (hy : 0 < y) : stock (root y) (clock y+1) = sent y := by
  rw [stock,shortcut_orbit_add,read hy]
  by_cases h : Continues 1 y
  · rw [ite_eq_left ⟨root_pos hy,h⟩,sent_eq h]
    exact (full_eq (shortcut_positive hy 1) h.toPeak).symm
  rw [ite_eq_right (fun a => h a.2),no_send h]

theorem drop_vertex (hy : 0 < y) : drop (root y,clock y) = localDrop y := by
  simp only [drop,stock_vertex hy,stock_next hy,localDrop]

theorem local_zero : localDrop 0 = 0 := by simp [localDrop,sent,shortcut]

theorem local_pos (hy : 0 < y) : 0 < localDrop y := by
  have h := chosen hy
  rw [← drop_vertex hy,drop]
  apply sub_pos.mpr
  apply stock_strict (root_pos hy)
  rw [read hy]
  exact h

theorem local_nonneg (y : ℕ) : 0 ≤ localDrop y := by
  rcases eq_or_ne y 0 with rfl|n
  · exact local_zero.ge
  exact (local_pos (Nat.pos_of_ne_zero n)).le

theorem account_vertex : HasSum drop α ↔ HasSum localDrop α := by
  let u : Function.support localDrop → ℕ × ℕ := fun y => (root y,clock y)
  have p (y : Function.support localDrop) : 0 < y.val :=
    Nat.pos_of_ne_zero fun e => y.property (by rw [e,local_zero])
  refine hasSum_iff_hasSum_of_ne_zero_bij u ?_ ?_ (fun y => drop_vertex (p y))
  · intro x y e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact Subtype.ext ((read (p x)).symm.trans (by rw [a,b,read (p y)]))
  rintro ⟨x,i⟩ ne
  by_cases h : 0 < x ∧ Winner Set.univ (orbit shortcut i x) x i
  · let y := orbit shortcut i x
    have py : 0 < y := shortcut_positive h.1 i
    obtain ⟨r,t⟩ := (winner_iff py).mp h.2
    exact ⟨⟨y,(local_pos py).ne'⟩,Prod.ext r t⟩
  exact (ne (by simp only [drop,(stock_off h).1,(stock_off h).2,sub_self])).elim

end
end Flux
end ConjectureLab.Collatz
