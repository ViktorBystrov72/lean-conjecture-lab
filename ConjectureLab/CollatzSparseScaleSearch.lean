module

public import ConjectureLab.CollatzSparseScalePower
public import ConjectureLab.CollatzSparseValleyCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Arithmetic budgets and the finite search for closed walks

All definitions of exponents and search procedures are integer
computations. The simultaneous interval bound is used to establish
completeness and size estimates. Acceptance remains elementary.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open Finset HeightIncrements

noncomputable section

variable {x n k d t p i j W y z D b s a : ℕ} {I : Finset ℕ} {R H : ℕ → ℕ}

theorem Scale.run_bound (pi : PolynomialIntervalTheorem) (k : ℕ) :
    RunBound k (Scale.exponent k) := by
  apply RunBound.better
  · intro x i d t n e px size few
    exact (e.elementary px size).trans
      (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) few))
  intro x i d t n e px size few
  have h := (pi.cover.segment px e few).charged
  exact clock_budget px size (by push_cast; exact h) (oddSteps_le _ _)

/-- The elementary alternative keeps the smaller exponent at low budgets. -/
def Scale.adaptive (k : ℕ) := min (elementaryExponent k) (Scale.exponent k)

theorem Scale.adaptive_bound (pi : PolynomialIntervalTheorem) (k : ℕ) :
    RunBound k (Scale.adaptive k) :=
  (elementary_run_bound k).better (Scale.run_bound pi k)

theorem Scale.adaptive_ninth (k : ℕ) :
    (Scale.adaptive k - 17)^9 ≤ 2^107 * (1+Nat.log 2 k) * k^8 :=
  (Nat.pow_le_pow_left (Nat.sub_le_sub_right (min_le_right (elementaryExponent k)
    (Scale.exponent k)) _) _).trans (Scale.exponent_ninth k)

def Scale.search (k : ℕ) := fastSearch k (Scale.adaptive k)

theorem Scale.hit (h : Scale.search k = some z) : 1 < z ∧ Rejoins k z z := (fast_hit h).2

theorem Scale.exclusion (pi : PolynomialIntervalTheorem) (k : ℕ) :
    Scale.search k = none ↔ ¬Nontrivial k := (Scale.adaptive_bound pi k).fast_exclusion

theorem Scale.period (pi : PolynomialIntervalTheorem) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) (few : ABC.valleys p x ≤ k) :
    p < runLimit (Scale.adaptive k) ∧ ∃ i < p, Minimum (orbit shortcut i x) p ∧
      orbit shortcut i x < fastLimit k (Scale.adaptive k) := by
  obtain ⟨i,ip,e,h⟩ := rotated px pp loop
  have f := Scale.adaptive_bound pi k
  exact ⟨e.run_limit f (h.le.trans few),i,ip,e,e.fast f (h.le.trans few)⟩

theorem Scale.elementary_small (le : k < 2^97) :
    Scale.adaptive k = elementaryExponent k := by
  have small : k < Scale.scaleUnit k := le.trans_le
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+Nat.log 2 k))
  rw [Scale.adaptive,Scale.exponent,Scale.charge_small small,min_eq_left (by omega : k ≤ 17+k)]
  exact min_eq_left (min_le_left _ _)

theorem Scale.exclusion_small (le : k < 2^97) :
    Scale.search k = none ↔ ¬Nontrivial k := by
  rw [Scale.search,Scale.elementary_small le]
  exact fast_elementary k

theorem RunBound.calls (f : RunBound k b) (px : 0 < x) (size : x < 2^n)
    (v : Visit (oddPart x) i y t d) (few : i ≤ k) :
    y < 2^(2^b*n) ∧ d+n ≤ 2^b*n ∧ trailing x+t < 2*(2^b*n) ∧
      trailing x+t+d < 3*(2^b*n) ∧
      (i<k → y≠1 → powerThree (trailing (y+1))*oddPart (y+1) ≤ 2^(2^b*n)) := by
  obtain ⟨sx,o,le⟩ := initial px size
  obtain ⟨value,dd,tt,q⟩ := f.visits v o sx few
  exact ⟨value,dd,by omega,by omega,q⟩

def oddLimit (n b : ℕ) := 2^b*n-n

theorem RunBound.panel (f : RunBound k b)
    (panel : PrefixRuns.Panel I R H (2^j*W) (2^j*(W+1)) (oddLimit n b) k)
    (cnt : I.card=2*k) (pos : 0 < k) (high : ∀ i ∈ I, H i ≤ 2*W)
    (lo : 2^j*W ≤ x) (hi : x < 2^j*(W+1)) (size : x < 2^n)
    (c : Delays.Clock x t d) (few : PrefixRuns.count t x ≤ k) :
    PrefixRuns.Answer I R H (oddLimit n b) k W j s a ↔ s=t ∧ a=d := by
  have bd : d ≤ oddLimit n b := Nat.le_sub_of_add_le (f.clock c size few).1
  obtain ⟨u,y,ys,v,rfl,rfl,h,le⟩ := PrefixRuns.count_iff.mp ⟨c,few⟩
  exact panel.decode cnt pos high h le lo hi bd

theorem RunBound.panel_time (f : RunBound k b)
    (panel : PrefixRuns.Panel I R H (2^j*W) (2^j*(W+1)) (oddLimit n b) k)
    (cnt : I.card=2*k) (pos : 0 < k) (high : ∀ i ∈ I, H i ≤ 2*W)
    (lo : 2^j*W ≤ x) (hi : x < 2^j*(W+1)) (size : x < 2^n)
    (promise : Promised x k) :
    (∃ s a, PrefixRuns.Answer I R H (oddLimit n b) k W j s a ∧ D=s+a) ↔
      Delays.Arrival x D := by
  obtain ⟨t,d,c,few⟩ := promise
  constructor
  · rintro ⟨s,a,h,rfl⟩
    obtain ⟨rfl,rfl⟩ := (f.panel panel cnt pos high lo hi size c few).mp h
    exact c.first.2
  intro arrival
  obtain ⟨s,a,h,rfl⟩ := (Delays.first_iff c.pos).mp arrival
  exact ⟨s,a,(f.panel panel cnt pos high lo hi size c few).mpr (h.unique c),rfl⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
