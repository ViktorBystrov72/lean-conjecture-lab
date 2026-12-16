module

public import ConjectureLab.CollatzSparsePositiveSearch
public import ConjectureLab.CollatzSparsePositivePanel
import Mathlib.Tactic.Linarith

/-!
# Effective results for runs of ones in a Collatz parity word

The parameter ef is the rational three-place interval theorem.
No hypothesis on short returns is imposed. The correctness of
Positive.decode, Positive.firstTime and Positive.probe, and the
soundness of Positive.findCycle, hold without ef. Completeness of
the finite search and the improved size bounds use ef.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open HeightIncrements

noncomputable section

variable {m k x t n r p d i y j W D : ℕ} {c : ℝ}

namespace RationalIntervalTheorem

theorem run_scales (ef : RationalIntervalTheorem) (m : ℕ) :
    ∃ E : Finset ℕ, E.card ≤ Positive.scales m ∧ Positive.BadScales m E :=
  Positive.exceptional ef.intervals.input m

theorem run_time (ef : RationalIntervalTheorem) (pm : 0 < m) (px : 0 < x)
    (size : Positive.count x t ≤ k) :
    Positive.forward x t ≤ 12 + (groupCount k m:ℝ)*slope + Positive.cost m :=
  Positive.time ef.intervals.input pm px size

theorem run_near (ef : RationalIntervalTheorem) (pm : 0 < m)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p) (size : Positive.count x t ≤ k)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    Positive.returning p ≤ 15 + ((groupCount k m:ℝ)+1)*slope + Positive.cost m :=
  Positive.near ef.intervals.input pm px pp len size fail

theorem run_cyclic (ef : RationalIntervalTheorem) (pm : 0 < m)
    (px : 0 < x) (pp : 0 < p) (loop : orbit shortcut p x=x)
    (few : ABC.valleys p x ≤ k) :
    Positive.returning p ≤ 12 + (groupCount k m:ℝ)*slope + Positive.cost m :=
  Positive.cyclic ef.intervals.input px pp loop pm few

theorem run_rate (ef : RationalIntervalTheorem) (px : 0 < x)
    (start : (2:ℝ)^n ≤ max (Positive.count x t:ℝ) (Positive.forward x t)) :
    (↑(n - (57 + 20*Nat.clog 2 n) : ℕ):ℝ)*Positive.forward x t ≤
      Positive.leading * Positive.count x t :=
  (Positive.uncut ef.intervals.input px t).rate (Positive.forward_nonneg _ _) start

theorem run_inverse (ef : RationalIntervalTheorem) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x))
    (start : (2:ℝ)^n ≤ Positive.returning p) :
    (↑(n - (57 + 19*Nat.clog 2 n) : ℕ):ℝ)*Positive.returning p ≤
      Positive.leading * Positive.count x t :=
  (Positive.failed ef.intervals.input px pp len fail).inverse start

theorem run_cycle_growth (ef : RationalIntervalTheorem) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x)
    (hc : c < 1/Positive.leading) (le : Positive.threshold 21 c ≤ p) :
    c*bits p*bits (bits p) ≤ ABC.valleys p x := by
  have ep := (Positive.margin_spec hc).1
  obtain ⟨a,_⟩ := length_lower (C:=21) ep le
  have z := (large_bits ep (Positive.margin_spec hc).2.1 a).1
  have e := Positive.cyclic_bound ef.intervals.input px pp loop
  unfold Positive.returning at e
  exact e.actual hc le (by linarith only [z]) (by linarith only [z]) (Nat.le_succ _)

theorem run_record_growth (ef : RationalIntervalTheorem) {u : ℕ}
    (a : Markers.Return p u x t r y) (b : Markers.Record p u)
    (hc : c < 1/Positive.leading) (le : Positive.threshold 21 c ≤ p) :
    c*bits p*bits (bits p) ≤ Positive.runs x t :=
  (Positive.record ef.intervals.input a b).return_growth hc le

theorem run_prefix_growth (ef : RationalIntervalTheorem) (px : 0 < x)
    (hc : c < 1/Positive.leading) (le : Positive.threshold (h x) c ≤ t) :
    c*bits t*bits (bits t) ≤ Positive.runs x t :=
  (Positive.uncut ef.intervals.input px t).forward_growth px hc le

theorem run_first (ef : RationalIntervalTheorem) (pm : 0 < m) (clock : Delays.Clock x t d)
    (few : Positive.count x t ≤ k) :
    Delays.Arrival x (t+d) ∧
      Positive.forward x (t+d) ≤ 13 + (groupCount k m:ℝ)*slope + Positive.cost m :=
  ⟨clock.first.2,Positive.clock ef.intervals.input pm clock few⟩

theorem run_first_growth (ef : RationalIntervalTheorem) (clock : Delays.Clock x t d)
    (hc : c < 1/Positive.leading) (le : Positive.threshold (h x) c ≤ t+d) :
    c*bits (↑(t+d):ℝ)*bits (bits (↑(t+d):ℝ)) ≤ PrefixRuns.count t x := by
  rw [← Positive.clock_runs clock]
  exact (Positive.first ef.intervals.input clock).2.forward_growth clock.pos hc le

theorem run_budget (ef : RationalIntervalTheorem) (px : 0 < x)
    (size : x < 2^n) (few : Positive.count x t ≤ k) :
    oddSteps t x + n ≤ Positive.budget n k ∧ t + n < 2*Positive.budget n k ∧
      ∀ i ≤ t, orbit shortcut i x < 2^Positive.budget n k :=
  Positive.all_prefixes ef.intervals.input px size few

theorem run_sizes (ef : RationalIntervalTheorem) (px : 0 < x)
    (size : x < 2^n) (v : Positive.Visit (Positive.oddPart x) i y t d) (few : i ≤ k) :
    y < 2^Positive.budget n k ∧ d+n ≤ Positive.budget n k ∧
      Positive.trailing x+t < 2*Positive.budget n k ∧
      Positive.trailing x+t+d < 3*Positive.budget n k ∧
      (i<k → y≠1 → Positive.powerThree (Positive.trailing (y+1))*Positive.oddPart (y+1)
        ≤ 2^Positive.budget n k) :=
  Positive.call_sizes ef.intervals.input px size v few

theorem run_prefix_time (ef : RationalIntervalTheorem) {I : Finset ℕ} {R H : ℕ → ℕ}
    (panel : PrefixRuns.Panel I R H (2^j*W) (2^j*(W+1)) (Positive.cap n k) k)
    (cnt : I.card=2*k) (pos : 0 < k) (high : ∀ i ∈ I, H i ≤ 2*W)
    (lo : 2^j*W ≤ x) (hi : x < 2^j*(W+1)) (size : x < 2^n)
    (promise : Positive.Promised x k) :
    (∃ s a, PrefixRuns.Answer I R H (Positive.cap n k) k W j s a ∧ D=s+a) ↔
      Delays.Arrival x D :=
  Positive.exact_time ef.intervals.input panel cnt pos high lo hi size promise

theorem run_period (ef : RationalIntervalTheorem) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) (few : ABC.valleys p x ≤ k) :
    p < Positive.periodLimit k ∧ ∃ i < p, orbit shortcut i x < Positive.minimumLimit k :=
  Positive.period ef.intervals.input px pp loop few

theorem run_candidates (ef : RationalIntervalTheorem) (k : ℕ) :
    Positive.Nontrivial k ↔ ∃ z < Positive.minimumLimit k, Positive.probe k z = true :=
  Positive.nontrivial_iff ef.intervals.input

theorem run_exclusion (ef : RationalIntervalTheorem) (k : ℕ) :
    Positive.findCycle k = none ↔ ¬Positive.Nontrivial k :=
  Positive.findCycle_none ef.intervals.input

end RationalIntervalTheorem
end
end ConjectureLab.Collatz.Sparse.HeightGrid
