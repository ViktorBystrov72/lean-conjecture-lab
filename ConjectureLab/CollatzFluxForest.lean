module

public import ConjectureLab.CollatzFluxExitSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An inverse forest for first exits

For each outgoing edge trace all paths back inside the box.
A vertex occurs at most once in this entire forest. For a
fixed last vertex the largest transported mass is attained.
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

/-- The path makes its first exit from x on the next step. -/
structure Exit (B x z t : ℕ) : Prop where
  last : x ∈ outward B
  path : Within (Icc 1 B) z t
  hit : orbit shortcut t z = x

theorem Exit.before (h : Exit B x z t) (l : i ≤ t) : orbit shortcut i z ≤ B :=
  (mem_Icc.mp (h.path.2 i l)).2

theorem Exit.above (h : Exit B x z t) : B < orbit shortcut (t+1) z := by
  rw [shortcut_orbit_add,h.hit]
  exact (mem_filter.mp h.last).2

theorem Exit.unique (h : Exit B x z t) (k : Exit B y z i) : x = y ∧ t = i := by
  rcases lt_trichotomy t i with p|p|p
  · exact (h.above.not_ge (k.before p)).elim
  · subst i
    exact ⟨h.hit.symm.trans k.hit,rfl⟩
  exact (k.above.not_ge (h.before p)).elim

theorem Exit.start (h : x ∈ outward B) : Exit B x x 0 := by
  obtain ⟨l,p,_⟩ := mem_outward.mp h
  have a : 0 < x := by omega
  refine ⟨h,⟨a,fun i b => ?_⟩,rfl⟩
  rw [show i = 0 by omega,orbit]
  exact mem_Icc.mpr ⟨a,l⟩

theorem Exit.parent (h : Exit B x z t) (e : shortcut w = z) (b : w ≤ B) :
    Exit B x w (t+1) := by
  have p := source_pos (t := 1) h.path.1 e
  refine ⟨h.last,⟨p,?_⟩,by rw [orbit,e,h.hit]⟩
  rintro (_|i) l
  · exact mem_Icc.mpr ⟨p,b⟩
  rw [orbit,e]
  exact h.path.2 _ (by omega)

theorem Exit.child (h : Exit B x z (t+1)) : Exit B x (shortcut z) t :=
  ⟨h.last,⟨shortcut_positive h.path.1 1,fun i l => h.path.2 (i+1) (by omega)⟩,h.hit⟩

theorem Exit.short (h : Exit B x z t) : t < B := by
  have a : First x t z := by
    refine ⟨h.hit,fun i l e => ?_⟩
    have k : Exit B x z i := ⟨h.last,h.path.prefix l.le,e⟩
    exact l.ne (k.unique h).2
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using first_short h.path a

theorem Exit.bound (h : Exit B x z t) :
    carried (t+1) z ≤ discount x * boxed B x := by
  rw [carried_next h.path.1,h.hit]
  exact mul_le_mul_of_nonneg_left (profile_all h.path h.hit) (discount_nonneg _)

theorem exit_max (a : x ∈ outward B) :
    ∃ z t, Exit B x z t ∧ discount x * boxed B x = carried (t+1) z := by
  have p := ((Exit.start a).path)
  have pos := (supply_pos p.1).trans_le (profile_supply (p.2 0 le_rfl))
  change 0 < profile (Icc 1 B) x at pos
  obtain ⟨z,t,h,_,e,r⟩ := confined_witness pos
  exact ⟨z,t,⟨a,h,e⟩,by rw [carried_next h.1,e,boxed,profile,r]⟩

end
end Flux
end ConjectureLab.Collatz
