module

public import ConjectureLab.CollatzFluxMaximizers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The tail maximum tends to the largest squared balance weight

For a positive limiting weight, one of the primitive heads
attains it. For an upper estimate, apply the threshold theorem
to the normalized slope at a maximizing vertex.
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

theorem full_le_normalized (hy : 0 < y) : full y ≤ normalized y ^ 2 := by
  rw [full,normalized,div_pow,div_eq_mul_one_div (Peaks.top y ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [show (0:ℝ) < y by positivity])

theorem survival_below (p : 0 < x) (t : ℕ) : survival x ^ 2 < carried t x := by
  have u := le_of_tendsto (carried_limit p)
    ((eventually_ge_atTop (t+1)).mono fun _ l => (carried_strict p).antitone l)
  exact u.trans_lt (carried_strict p (Nat.lt_succ_self _))

theorem peak_lt_crest (B : ℕ) : OddMass.peakLimit ^ 2 < crest B := by
  have z := (survival_bounds 1).1.trans (OddMass.survival_le_peak (by decide))
  rcases eq_or_lt_of_le z with e|p
  · simpa [← e] using crest_pos B
  obtain ⟨x,h,a⟩ := OddMass.peak_attained p
  have q := h.prim.pos
  have i := (survival_positive_iff q).mp (a.symm ▸ p)
  obtain ⟨t,l⟩ := ((injectiveOrbit_iff_escape x).mp i) (B+1)
  have k : B < orbit shortcut t x := l _ le_rfl
  rw [← a]
  exact (survival_below q t).trans_le (path_le_crest q k)

theorem crest_limit : Tendsto crest atTop (nhds (OddMass.peakLimit ^ 2)) := by
  apply tendsto_order.2
  constructor
  · exact fun _ l => Eventually.of_forall fun n => l.trans (peak_lt_crest n)
  intro b l
  have p := (sq_nonneg _).trans_lt l
  have r := Real.sqrt_pos.mpr p
  obtain ⟨M,g⟩ := threshold_cut r
  filter_upwards [eventually_ge_atTop M] with B h
  obtain ⟨y,m,e⟩ := (exact_tail B).1
  have py := Nat.zero_lt_of_lt m
  have c : normalized y < Real.sqrt b := by
    by_contra! a
    have z := (g y (by omega) a).2.trans (OddMass.survival_le_peak (root_pos py))
    exact l.not_ge ((Real.sq_sqrt p.le).symm.trans_le (pow_le_pow_left₀ r.le z 2))
  rw [← e]
  exact (full_le_normalized py).trans_lt
    ((pow_lt_pow_left₀ c (normalized_pos py).le (by decide : 2 ≠ 0)).trans_eq (Real.sq_sqrt p.le))

theorem crest_zero : NoEscape ↔ Tendsto crest atTop (nhds 0) := by
  constructor
  · intro h
    simpa [OddMass.peak_zero_iff.mpr h] using crest_limit
  intro h
  have q := tendsto_nhds_unique crest_limit h
  exact OddMass.peak_zero_iff.mp (sq_eq_zero_iff.mp q)

end
end Flux
end ConjectureLab.Collatz
