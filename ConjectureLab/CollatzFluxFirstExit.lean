module

public import ConjectureLab.CollatzFluxPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Moving an arbitrary arrival back to its first exit

When the endpoint exceeds a cutoff, the first vertex above
that cutoff has at least the final mass, strictly more for a
genuine shortening. This also works for starts above the cutoff.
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

structure Crossing (B z t : ℕ) : Prop where
  pos : 0 < z
  high : B < orbit shortcut t z
  low : ∀ i < t, orbit shortcut i z ≤ B

theorem cross_by (p : 0 < z) (h : B < orbit shortcut t z) : ∃ i ≤ t, Crossing B z i := by
  have a : ∃ i, B < orbit shortcut i z := ⟨t,h⟩
  exact ⟨Nat.find a,Nat.find_min' a h,p,Nat.find_spec a,fun _ l => not_lt.mp (Nat.find_min a l)⟩

theorem Crossing.earlier (h : Crossing B z t) : First (orbit shortcut t z) t z := by
  exact ⟨rfl,fun _ l e => h.high.not_ge (e ▸ h.low _ l)⟩

theorem Crossing.last (h : Crossing B z (t+1)) : Exit B (orbit shortcut t z) z t := by
  have a := h.high
  rw [shortcut_orbit_add] at a
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h.low t (by omega))),a⟩,
    ⟨h.pos,fun i l => mem_Icc.mpr ⟨shortcut_positive h.pos i,h.low i (by omega)⟩⟩,rfl⟩

theorem Crossing.bound (h : Crossing B z t) :
    carried t z ≤ update (boxed B) (orbit shortcut t z) := by
  cases t with
  | zero => rw [carried_start]; exact update_supply _ _
  | succ t =>
    rw [shortcut_orbit_add,show orbit shortcut 1 (orbit shortcut t z) =
        shortcut (orbit shortcut t z) by rfl,exit_mass h.last.last]
    exact h.last.bound

theorem supply_anti (p : 0 < x) (l : x ≤ y) : supply y ≤ supply x := by
  apply one_div_le_one_div_of_le (by positivity : (0:ℝ) < x*(x+(1:ℝ)))
  have a : (x:ℝ) ≤ y := by exact_mod_cast l
  exact mul_le_mul a (by linarith only [a]) (by positivity) (by positivity)

theorem supply_full (y : ℕ) : supply y ≤ full y :=
  (update_supply _ _).trans_eq (congrFun stationary y)

theorem boxed_upper (B : ℕ) : update (boxed B) ≤ full :=
  (update_mono (profile_le _)).trans_eq stationary

end
end Flux
end ConjectureLab.Collatz
