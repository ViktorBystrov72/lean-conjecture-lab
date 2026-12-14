module

public import ConjectureLab.CollatzFluxCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Strict cost of a pointwise increase

An extra amount at a vertex can raise the maximum at its
successor by only a strict fraction. The total loss therefore
distinguishes ordered functions, including some nonsummable
inputs with summable losses.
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

theorem loss_strict (h : F ≤ G) (a : F x < G x) :
    loss F (shortcut x) < loss G (shortcut x) := by
  have e := le_incoming (sub_nonneg.mpr h) (show shortcut x = shortcut x from rfl)
  have p : 0 < incoming (G-F) (shortcut x) := (sub_pos.mpr a).trans_le e
  have b : update G (shortcut x) < update F (shortcut x) + incoming (G-F) (shortcut x) := by
    by_cases t : update G (shortcut x) ≤ supply (shortcut x)
    · exact (t.trans (update_supply F _)).trans_lt (lt_add_of_pos_right _ p)
    obtain ⟨z,g,v⟩ := parent_attains (lt_of_not_ge t)
    have c := le_incoming (sub_nonneg.mpr h) g
    rw [Pi.sub_apply] at c
    have d := (mul_le_mul_of_nonneg_left c (discount_nonneg z)).trans_lt
      (mul_lt_of_lt_one_left p (discount_lt z))
    linarith only [d,v,update_parent F g]
  rw [incoming_sub] at b
  unfold loss
  linarith only [b]

theorem loss_sum_strict (h : F ≤ G) (a : F x < G x)
    (hf : Summable (loss F)) (hg : Summable (loss G)) :
    ∑' y, loss F y < ∑' y, loss G y :=
  hf.tsum_lt_tsum (loss_mono h) (loss_strict h a) hg

def changeSum (F : ℕ → ℝ) := (∑' y, update F y) - ∑' y, F y

theorem loss_sum (h : 0 ≤ F) (a : Summable F) :
    HasSum (loss F) (1-changeSum F) := by
  have b := (supply_sum.add (incoming_sum a.hasSum)).sub (update_sum h a).hasSum
  rw [changeSum,show 1-((∑' y,update F y) - ∑' y,F y) =
    1+(∑' y,F y) - ∑' y,update F y by ring]
  exact b

theorem change_anti (h : 0 ≤ F) (a : Summable F) (g : Summable G) (m : F ≤ G) :
    changeSum G ≤ changeSum F := by
  have u := loss_sum h a
  have v := loss_sum (h.trans m) g
  have b := u.summable.tsum_le_tsum (loss_mono m) v.summable
  rwa [u.tsum_eq,v.tsum_eq,sub_le_sub_iff_left] at b

theorem change_strict (h : 0 ≤ F) (a : Summable F) (g : Summable G)
    (m : F ≤ G) (e : F x < G x) : changeSum G < changeSum F := by
  have u := loss_sum h a
  have v := loss_sum (h.trans m) g
  have b := loss_sum_strict m e u.summable v.summable
  rwa [u.tsum_eq,v.tsum_eq,sub_lt_sub_iff_left] at b

theorem change_bound (h : 0 ≤ F) (a : Summable F) (m : F ≤ full) : rate ≤ changeSum F := by
  have u := loss_sum h a
  have b := u.summable.tsum_le_tsum (loss_mono m) conservation.summable
  rwa [u.tsum_eq,conservation.tsum_eq,sub_le_sub_iff_left] at b

end
end Flux
end ConjectureLab.Collatz
