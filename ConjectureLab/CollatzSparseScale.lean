module

public import ConjectureLab.CollatzSparseScaleGrowth
public import ConjectureLab.CollatzSparseScaleInteger
public import ConjectureLab.CollatzSparseScaleTrim

/-!
# Time and return bounds from a count of exceptional scales

The first family has the published rational interval theorem as
a premise. The second uses a different premise, a simultaneous
polynomial interval bound from a research manuscript. Both premises
are propositions with their full quantifiers in the imported modules.
The two finite searches have unconditional soundness.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open HeightIncrements ConjectureLab.Collatz.Sparse.HeightGrid.Positive
open Positive.Scale (onset coefficient)

noncomputable section

variable {m k t x d p r u y n : ℕ} {c : ℝ}

namespace RationalIntervalTheorem

theorem run_indices (ef : RationalIntervalTheorem) (pm : 0 < m) :
    ∃ E : Finset ℕ, E.card ≤ 2^90*357^m*m^16 ∧ Positive.Scale.Trigger m E := by
  obtain ⟨E,card,hit⟩ := ef.scale_cover m pm
  exact ⟨E,card.trans (Positive.Scale.count_cap pm),hit⟩

theorem run_direct (ef : RationalIntervalTheorem) (px : 0 < x) (few : runs x t ≤ k)
    (large : (2:ℝ)^n ≤ max (k:ℝ) (forward x t)) :
    (↑(n-(57+18*Nat.clog 2 n):ℕ):ℝ)*forward x t ≤ coefficient*k :=
  (ef.scale_cover.run_prefix px few).both (forward_nonneg _ _) large

theorem run_observed (ef : RationalIntervalTheorem) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x))
    (large : (2:ℝ)^n ≤ returning p) :
    (↑(n-(57+17*Nat.clog 2 n):ℕ):ℝ)*returning p ≤ coefficient*runs x t :=
  (ef.scale_cover.run_failed px pp len le_rfl fail).from_observation large

theorem odd_run_growth (ef : RationalIntervalTheorem) (px : 0 < x)
    (hc : c < 1/coefficient) (large : onset (h x) c ≤ t) :
    c*bits t*bits (bits t) ≤ runs x t :=
  (ef.scale_cover.run_prefix (t:=t) px le_rfl).forward_growth px hc large (Nat.le_succ _)

theorem first_run_growth (ef : RationalIntervalTheorem) (e : Delays.Clock x t d)
    (hc : c < 1/coefficient) (large : onset (h x) c ≤ t+d) :
    Delays.Arrival x (t+d) ∧ c*bits (↑(t+d):ℝ)*bits (bits (↑(t+d):ℝ)) ≤ PrefixRuns.count t x := by
  obtain ⟨hit,a⟩ := ef.scale_cover.run_clock e le_rfl
  exact ⟨hit,a.forward_growth e.pos hc large (Nat.le_succ _)⟩

theorem cyclic_run_growth (ef : RationalIntervalTheorem) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) (hc : c < 1/coefficient) (large : onset 21 c ≤ p) :
    c*bits p*bits (bits p) ≤ ABC.valleys p x :=
  (ef.scale_cover.loop px pp loop le_rfl).return_growth hc large (Nat.le_succ _)

theorem close_run_growth (ef : RationalIntervalTheorem) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x))
    (hc : c < 1/coefficient) (large : onset 21 c ≤ p) :
    c*bits p*bits (bits p) ≤ runs x t :=
  (ef.scale_cover.run_failed px pp len le_rfl fail).return_growth hc large (Nat.le_succ _)

theorem record_run_growth (ef : RationalIntervalTheorem)
    (a : Markers.Return p u x t r y) (b : Markers.Record p u)
    (hc : c < 1/coefficient) (large : onset 21 c ≤ p) :
    c*bits p*bits (bits p) ≤ runs x t :=
  (ef.scale_cover.run_record a b le_rfl).return_growth hc large (Nat.le_succ _)

theorem cycle_two_thirteenths (ef : RationalIntervalTheorem) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) (large : onset 21 (2/13) ≤ p) :
    (2/13)*bits p*bits (bits p) ≤ ABC.valleys p x :=
  ef.cyclic_run_growth px pp loop Positive.Scale.reciprocal large

theorem size_from_runs (ef : RationalIntervalTheorem) (px : 0 < x)
    (size : x < 2^n) (few : runs x t ≤ k) :
    let B := 2^(Positive.Scale.fixedExponent k)*n
    oddSteps t x+n ≤ B ∧ t+n < 2*B ∧ t+oddSteps t x+2*n < 3*B ∧
      ∀ s ≤ t, orbit shortcut s x < 2^B :=
  (Positive.Scale.fixed_bound ef k).runs px size few

end RationalIntervalTheorem

namespace PolynomialIntervalTheorem

theorem prefix_bound (pi : PolynomialIntervalTheorem) (px : 0 < x) (few : runs x t ≤ k) :
    max (forward x t-17) 0 ^ 9 ≤ 2^107*(1+(Nat.log 2 k:ℝ))*(k:ℝ)^8 :=
  (pi.cover.run_prefix px few).ninth

theorem first_bound (pi : PolynomialIntervalTheorem) (e : Delays.Clock x t d)
    (few : PrefixRuns.count t x ≤ k) :
    Delays.Arrival x (t+d) ∧ max (forward x (t+d)-17) 0 ^ 9 ≤
      2^107*(1+(Nat.log 2 k:ℝ))*(k:ℝ)^8 :=
  ⟨e.first.2,(pi.cover.run_clock e few).2.ninth⟩

theorem close_bound (pi : PolynomialIntervalTheorem) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (few : runs x t ≤ k)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    max (returning p-17) 0 ^ 9 ≤ 2^107*(1+(Nat.log 2 k:ℝ))*(k:ℝ)^8 :=
  (pi.cover.run_failed px pp len few fail).ninth

theorem cyclic_bound (pi : PolynomialIntervalTheorem) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) (few : ABC.valleys p x ≤ k) :
    max (returning p-17) 0 ^ 9 ≤ 2^107*(1+(Nat.log 2 k:ℝ))*(k:ℝ)^8 :=
  (pi.cover.loop px pp loop few).ninth

theorem prefix_growth (pi : PolynomialIntervalTheorem) (px : 0 < x) (pt : 0 < t)
    (large : 68 ≤ bits t) (later : 2*bits (h x) ≤ bits t) :
    bits t^9 ≤ 2^127*bits (bits t)*(runs x t:ℝ)^8 :=
  (pi.cover.run_prefix px le_rfl).transfer large (Positive.Scale.prefix_large px pt later)

theorem first_growth (pi : PolynomialIntervalTheorem) (e : Delays.Clock x t d)
    (pt : 0 < t+d) (large : 68 ≤ bits (↑(t+d):ℝ)) (later : 2*bits (h x) ≤ bits (↑(t+d):ℝ)) :
    Delays.Arrival x (t+d) ∧ bits (↑(t+d):ℝ)^9 ≤
      2^127*bits (bits (↑(t+d):ℝ))*(PrefixRuns.count t x:ℝ)^8 :=
  ⟨e.first.2,(pi.cover.run_clock e le_rfl).2.transfer large
    (Positive.Scale.prefix_large e.pos pt later)⟩

theorem cyclic_growth (pi : PolynomialIntervalTheorem) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) (large : 68 ≤ bits p) :
    bits p^9 ≤ 2^127*bits (bits p)*(ABC.valleys p x:ℝ)^8 :=
  (pi.cover.loop px pp loop le_rfl).transfer large (Positive.Scale.return_large_of_bits pp large)

theorem close_growth (pi : PolynomialIntervalTheorem) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x))
    (large : 68 ≤ bits p) :
    bits p^9 ≤ 2^127*bits (bits p)*(runs x t:ℝ)^8 :=
  (pi.cover.run_failed px pp len le_rfl fail).transfer large
    (Positive.Scale.return_large_of_bits pp large)

theorem record_growth (pi : PolynomialIntervalTheorem) (a : Markers.Return p u x t r y)
    (b : Markers.Record p u) (large : 68 ≤ bits p) :
    bits p^9 ≤ 2^127*bits (bits p)*(runs x t:ℝ)^8 :=
  (pi.cover.run_record a b le_rfl).transfer large
    (Positive.Scale.return_large_of_bits (record_pos a).2 large)

theorem size_from_runs (pi : PolynomialIntervalTheorem) (px : 0 < x)
    (size : x < 2^n) (few : runs x t ≤ k) :
    let B := 2^(Positive.Scale.adaptive k)*n
    oddSteps t x+n ≤ B ∧ t+n < 2*B ∧ t+oddSteps t x+2*n < 3*B ∧
      ∀ s ≤ t, orbit shortcut s x < 2^B :=
  (Positive.Scale.adaptive_bound pi k).runs px size few

end PolynomialIntervalTheorem

end
end ConjectureLab.Collatz.Sparse.HeightGrid
