module

public import ConjectureLab.CollatzTiltCompression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting one extension that works for the entire finite set
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

def expense (J U W m a : ℕ) (ξ : ℝ) (P : Row) (z : ℕ) : ℝ :=
  let t := duration J U W
  fee m U (branch t z (reference a W ξ))
    (Inside (origin a t (spread J W)) (wider J W) (centre ξ t z)) (branch t z P)

namespace Ready

variable {J U : ℕ} {P : Row} {ξ : ℝ} {S : Finset Row} (h : Ready J U W)

theorem expense_lt (p : 0 ≤ ξ) (g : Inside a W ξ P) (c : m ≤ W^3) :
    digits h.bias (duration J U W) (reference a W ξ) (expense J U W m a ξ P) < 1 := by
  let R := reference a W ξ
  let t := duration J U W
  let M := digits h.bias t R
  let b := outside t (spread J W) (wider J W) a ξ P
  change M (fun z => U * risk t P R z + m * b z) < 1
  rw [Mass.plus,Mass.scale,Mass.scale]
  have x : (m:ℝ)*M b ≤ (W:ℝ)^3*M b :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast c) (M.nonneg (fun _ => mark_nonneg _))
  have y : 512*(W:ℝ)^3*M b ≤ 3 := h.band_risk g R
  have v : 16*U*M (risk t P R) ≤ 1 := h.survivors g p
  linarith only [x,y,v]

include h in
theorem reduce (g : Fits W S) (s : S.Nonempty) (c : S.card ≤ W^3) :
    ∃ z < 2^duration J U W, Fits (wider J W) (S.image (branch (duration J U W) z)) ∧
      U*((S.image (branch (duration J U W) z)).card-1) ≤ S.card-1 := by
  obtain ⟨a,ξ,p,q⟩ := g
  let M := digits h.bias (duration J U W) (reference a W ξ)
  have e : M (fun z => ∑ P ∈ S, expense J U W S.card a ξ P z) < (S.card:ℝ) := by
    rw [Mass.sum]
    exact (sum_lt_sum_of_nonempty (g := fun _ => (1:ℝ)) s
      (fun P m => h.expense_lt p (q P m) c)).trans_eq (by simp)
  obtain ⟨z,l,d⟩ := choose_digits _ _ _ e
  simp only [expense] at d
  exact ⟨z,l,⟨_,_,centre_nonneg p _ _,kept d⟩,Nat.le_sub_one_of_lt (fewer d)⟩

end Ready

end
end ConjectureLab.Collatz.Tilt
