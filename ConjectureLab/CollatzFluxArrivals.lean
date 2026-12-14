module

public import ConjectureLab.CollatzFluxSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# All paths up to a fixed time

The maximum over times 0 through n is the value of the
iteration at stage n+1. For each target the all-time maximum
is reached at a finite stage.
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

@[simp] theorem stage_zero (n : ℕ) : stage n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ k => simp [stage,update,side,discount]

theorem allowed (hx : 0 < x) (l : t < n) (h : orbit shortcut t x = y) :
    carried t x ≤ stage n y := by
  induction t generalizing y n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      change x = y at h
      rw [carried_start,h]
      exact update_supply _ _
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [carried_next hx]
      rw [shortcut_orbit_add] at h
      exact (mul_le_mul_of_nonneg_left (ih (by omega : t < n) rfl)
        (discount_nonneg _)).trans (update_parent _ h)

theorem parent_attains (h : supply y < update F y) :
    ∃ z, shortcut z = y ∧ update F y = discount z * F z := by
  rw [update] at h ⊢
  rw [lt_max_iff] at h
  have p := h.resolve_left (lt_irrefl _)
  rw [max_eq_right p.le]
  rcases le_or_gt (side (fun x => discount x * F x) y) (discount (2*y)*F (2*y)) with b|b
  · exact ⟨_,(even_rule _).1,max_eq_left b⟩
  rw [max_eq_right b.le] at p ⊢
  unfold side at p ⊢
  split at p
  · rename_i m
    rw [ite_eq_left m]
    exact ⟨_,from_side m,rfl⟩
  exact (not_lt_of_ge (supply_nonneg _) p).elim

theorem witness (hy : 0 < y) (n : ℕ) :
    ∃ x t, 0 < x ∧ t ≤ n ∧ orbit shortcut t x = y ∧ stage (n+1) y = carried t x := by
  induction n generalizing y with
  | zero => exact ⟨y,0,hy,le_rfl,rfl,by rw [stage,stage,update_zero,carried_start]⟩
  | succ n ih =>
    by_cases e : stage (n+1+1) y ≤ supply y
    · exact ⟨y,0,hy,by omega,rfl,by
        rw [carried_start]
        exact e.antisymm (update_supply _ _)⟩
    have s : supply y < stage (n+1+1) y := lt_of_not_ge e
    obtain ⟨z,hz,r⟩ := parent_attains (F := stage (n+1)) s
    have pz := source_pos (t := 1) hy hz
    obtain ⟨x,t,px,l,g,d⟩ := ih pz
    exact ⟨x,t+1,px,by omega,by rw [shortcut_orbit_add,g]; exact hz,
      by rw [carried_next px,g,stage,r,d]⟩

theorem stage_le (n : ℕ) : stage n ≤ full := by
  intro y
  by_cases hy : 0 < y
  · cases n with
    | zero => exact full_nonneg _
    | succ n =>
      obtain ⟨x,t,_,_,a,e⟩ := witness hy n
      exact e.trans_le (upper hy a)
  simp [show y = 0 by omega]

theorem stage_at (hy : 0 < y) (l : clock y < n) : stage n y = full y := by
  apply (stage_le n y).antisymm
  rw [full_origin hy]
  exact allowed (root_pos hy) l (read hy)

end
end Flux
end ConjectureLab.Collatz
