module

public import ConjectureLab.CollatzIncrementVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The limit dominates every path from a source prime to three
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass

theorem ceiling_bounds (u : ¬3 ∣ z) : 0 ≤ ceiling z ∧ ceiling z ≤ z := by
  have h := correction_limit u
  exact ⟨ge_of_tendsto h ((eventually_gt_atTop 0).mono fun _ l => (correction_bounds l u).1),
    le_of_tendsto h ((eventually_gt_atTop 0).mono fun _ l => (correction_bounds l u).2.le)⟩

theorem score_gain (d t x z : ℕ) : score d t x z = z - gain t d * x := by
  rw [score,gain,div_mul_eq_mul_div]

theorem score_concat (i j x y t d z : ℕ) :
    score (i+d) (j+t) x z = score d t y z + gain t d * score i j x y := by
  simp only [score_gain,gain_add]
  ring

theorem append (l : 0 < i) (u : ¬3 ∣ y) (p : Path t d y z) :
    score d t y z + gain t d * correction i y ≤ correction (i+d) z := by
  obtain ⟨x,q⟩ := opt_at l u
  rw [correction_eq q,← score_concat]
  exact largest (by omega) (q.path.join p)

theorem propagate (u : ¬3 ∣ y) (p : Path t d y z) :
    score d t y z + gain t d * ceiling y ≤ ceiling z := by
  have v := p.1 ▸ unit_orbit u t
  have a := ((correction_limit u).const_mul (gain t d)).const_add (score d t y z)
  have b := (tendsto_add_atTop_iff_nat d).mpr (correction_limit v)
  exact le_of_tendsto_of_tendsto a b ((eventually_gt_atTop 0).mono fun _ l => append l u p)

theorem unit_score (u : ¬3 ∣ y) (p : Path t d y z) :
    score d t y z ≤ ceiling z :=
  (le_add_of_nonneg_right (mul_nonneg (gain_pos t d).le (ceiling_bounds u).1)).trans
    (propagate u p)

theorem unit_credit (u : ¬3 ∣ z) :
    ∃ y, ¬3 ∣ y ∧ Path 4 1 y z ∧ 1/16 ≤ score 1 4 y z := by
  obtain ⟨S,h,a⟩ := inverse_tree u (b:=0) (d:=1) (k:=4) (by decide) (by decide)
  obtain ⟨y,v⟩ := card_pos.mp (show 0 < S.card by rw [h]; decide)
  obtain ⟨b,p⟩ := a y v
  have e : 3*y+1 ≤ 16*z := by
    have f : 3*y+1 ≤ orbit grow 1 y := increases (by omega : 0 < y) 0
    rw [image_of_path p] at f
    exact f
  refine ⟨y,b,p,?_⟩
  have m : 3*(y:ℝ)+1 ≤ 16*z := by exact_mod_cast e
  norm_num [score]
  linarith only [m]

theorem lower (u : ¬3 ∣ z) : 1/16 ≤ ceiling z := by
  obtain ⟨_,v,p,l⟩ := unit_credit u
  exact l.trans (unit_score v p)

theorem strict_unit (u : ¬3 ∣ y) (p : Path t d y z) :
    score d t y z < ceiling z :=
  (lt_add_of_pos_right _ (mul_pos (gain_pos _ _) (lt_of_lt_of_le (by norm_num)
    (lower u)))).trans_le (propagate u p)

end
end ConjectureLab.Collatz.Increments
