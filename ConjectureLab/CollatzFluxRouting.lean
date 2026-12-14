module

public import ConjectureLab.CollatzFluxStationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Route the selected mass along one chain

A target either starts its own chain or takes its value from
one specific parent. With the prescribed tie rule, even two
maximizing parents cannot both send mass to the same child.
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

def initial (y : ℕ) : ℝ := if clock y = 0 then full y else 0

open Classical in
def sent (x : ℕ) : ℝ := if Continues 1 x then full (shortcut x) else 0

theorem sent_eq (h : Continues 1 x) : sent x = full (shortcut x) := by
  rw [sent,ite_eq_left h]

theorem no_send (h : ¬Continues 1 x) : sent x = 0 := by rw [sent,ite_eq_right h]

theorem positive_age (hy : 0 < y) (e : shortcut x = y) (h : Continues 1 x) :
    clock y = clock x + 1 := by
  change Winner Set.univ (shortcut x) _ _ at h
  rw [e] at h
  exact ((winner_iff hy).mp h).2

theorem comes_from (hy : 0 < y) (h : clock y ≠ 0) :
    ∃ x, shortcut x = y ∧ Continues 1 x := by
  obtain ⟨t,a⟩ := Nat.exists_eq_succ_of_ne_zero h
  have b := read hy
  rw [a,Nat.succ_eq_add_one,shortcut_orbit_add] at b
  let x := orbit shortcut t (root y)
  have hx : 0 < x := shortcut_positive (root_pos hy) t
  obtain ⟨e,k⟩ := (winner_iff hx).mp (segment hy (by omega : t ≤ clock y))
  exact ⟨x,b,continues_of_le hx hy e (by omega)⟩

theorem incoming_sent (hy : 0 < y) (a : shortcut x = y) (h : Continues 1 x) :
    incoming sent y = full y := by
  have hx := source_pos (t := 1) hy a
  have other (z : ℕ) (b : shortcut z = y) (ne : z ≠ x) : sent z = 0 := by
    apply no_send
    intro l
    exact ne (chain_inj (source_pos (t := 1) hy b) hx l h (b.trans a.symm))
  have s := sent_eq h
  rw [a] at s
  rcases parents a with rfl|⟨m,rfl⟩
  · rw [incoming,s,side]
    split
    · rw [other _ (from_side ‹_›) (by omega),add_zero]
    exact add_zero _
  rw [incoming,side,ite_eq_left m,s,other _ (even_rule _).1 (by omega),zero_add]

theorem partition (y : ℕ) : initial y + incoming sent y = full y := by
  rcases eq_or_ne y 0 with rfl|p
  · simp [initial,incoming,sent,side,shortcut]
  have hy := Nat.pos_of_ne_zero p
  by_cases l : clock y = 0
  · have no (x : ℕ) (a : shortcut x = y) : sent x = 0 := by
      apply no_send
      intro h
      have b := positive_age hy a h
      omega
    rw [initial,ite_eq_left l,incoming,no _ (even_rule y).1,zero_add,side]
    split
    · rw [no _ (from_side ‹_›),add_zero]
    exact add_zero _
  obtain ⟨x,e,h⟩ := comes_from hy l
  rw [initial,ite_eq_right l,zero_add,incoming_sent hy e h]

end
end Flux
end ConjectureLab.Collatz
