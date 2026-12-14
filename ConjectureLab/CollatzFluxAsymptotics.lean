module

public import ConjectureLab.CollatzFluxCoefficients
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact transfer of the leading coefficient

For a positive real exponent and any nonnegative proposed
coefficient, allow an arbitrarily small positive increase.
The two eventual estimates are then equivalent.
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

theorem Outer.late {c : ℝ} (a : 0 < α) (p : 0 < c)
    (l : β < c) (h : Outer α β) : Late α c := by
  have g := (relative_limit (h.no_escape a.le) α).const_mul c
  rw [mul_one] at g
  obtain ⟨n,w⟩ := eventually_atTop.mp (h.and (g.eventually (lt_mem_nhds l)))
  have b := ((tendsto_rpow_atTop a).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop p
  filter_upwards [b.eventually (eventually_ge_atTop (n:ℝ)),eventually_gt_atTop 0] with x v px
  intro t
  let y := orbit shortcut t x
  change (y:ℝ) ≤ _
  rcases le_or_gt y n with sm|big
  · exact (show (y:ℝ) ≤ n by exact_mod_cast sm).trans v
  let B := y-1
  have e : B+1 = y := by unfold B; omega
  obtain ⟨u,r⟩ := w B (by omega)
  rw [← Nat.cast_add_one,e] at u
  have q : Above B x := ⟨px,t,show B < y by omega⟩
  have d : (least B:ℝ) ≤ x := by exact_mod_cast q.lower
  have k := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_right d (Real.sqrt_nonneg (crest B))) a.le) p.le
  rw [Real.mul_rpow (by positivity : 0 ≤ (x:ℝ)) (by positivity),← mul_assoc] at k
  exact le_of_mul_le_mul_right (u.trans (r.le.trans k))
    (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (crest_pos _)) α)

theorem coefficient_iff (a : 0 < α) (p : 0 ≤ β) :
    (∀ c > β, Late α c) ↔ (∀ c > β, Outer α c) := by
  refine ⟨fun h c l => (h c l).outer a.le (p.trans l.le),?_⟩
  intro h c l
  obtain ⟨v,i,j⟩ := exists_between l
  exact (h v i).late a (p.trans_lt l) j

theorem late_gt (q : 0 ≤ β) (h : Late α β) : exponent < α := by
  by_contra! a
  obtain ⟨n,l⟩ := eventually_atTop.mp h
  obtain ⟨x,hx,t,b⟩ := endpoint_fails n β
  have p : 0 < x := Nat.zero_lt_of_lt hx
  have e := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p : (1:ℝ) ≤ x) a
  exact b.not_ge ((l x hx.le t).trans (mul_le_mul_of_nonneg_left (e.trans
    (Real.rpow_le_rpow (by positivity) (by linarith) exponent_pos.le)) q))

theorem outer_gt (p : 0 < α) (q : 0 ≤ β) (h : Outer α β) : exponent < α :=
  late_gt (by positivity : 0 ≤ β+1) (h.late p (by positivity) (by linarith))

end
end Flux
end ConjectureLab.Collatz
