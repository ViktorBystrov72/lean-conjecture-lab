module

public import ConjectureLab.CollatzMinimumConcentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fixing a target on an unbounded subsequence

Any positive upper frequency, even with varying targets, implies
positive upper frequency for some single target. The rates can differ.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def Bursts := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ D ≥ n, c*D ≤ log (normalized D)

def Fixed (r y : ℕ) := ∀ n : ℕ, ∃ D ≥ n, D ≤ r * (visits 0 D y).card

theorem Fixed.frequent (h : Fixed r y) : Frequent r := by
  intro n
  obtain ⟨D,l,w⟩ := h n
  exact ⟨D,l,y,w⟩

theorem fix_bounded (e : ∀ n : ℕ, ∃ D ≥ n, ∃ y < L, D ≤ r * (visits 0 D y).card) :
    ∃ y < L, Fixed r y := by
  by_contra! h
  unfold Fixed at h
  push Not at h
  have g (y : ℕ) : ∃ n : ℕ, y < L → ∀ D ≥ n, r * (visits 0 D y).card < D := by
    by_cases a : y < L
    · obtain ⟨n,b⟩ := h y a
      exact ⟨n,fun _ => b⟩
    exact ⟨0,fun l => (a l).elim⟩
  choose n hn using g
  obtain ⟨D,b,y,l,w⟩ := e ((range L).sup n)
  exact (hn y l D ((le_sup (f := n) (mem_range.mpr l)).trans b)).not_ge w

theorem Bursts.fixed (h : Bursts) : ∃ L : ℕ, 0 < L ∧ ∃ y < L, Fixed (L^2) y := by
  obtain ⟨c,p,q⟩ := h
  obtain ⟨L,t,f⟩ := cutoff p
  refine ⟨L,t,fix_bounded ?_⟩
  intro n
  obtain ⟨D,w,v⟩ := q n
  refine ⟨D,w,?_⟩
  simpa only [Nat.sub_zero] using f (Nat.zero_le D)
    (by simpa only [gainOn,Nat.sub_zero,normalized_zero,log_one,sub_zero] using v)

theorem frequent_iff : (∃ r, Frequent r) ↔ Bursts := by
  refine ⟨fun ⟨_,f⟩ => frequent_prefix f,fun h => ?_⟩
  obtain ⟨_,_,_,_,v⟩ := h.fixed
  exact ⟨_,v.frequent⟩

theorem fixed_iff : (∃ r y, Fixed r y) ↔ Bursts := by
  refine ⟨fun ⟨_,_,f⟩ => frequent_prefix f.frequent,fun h => ?_⟩
  obtain ⟨_,_,_,_,v⟩ := h.fixed
  exact ⟨_,_,v⟩

def Exponential := ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℕ in atTop, c*D ≤ log (normalized D)

theorem exponential_iff : Exponential ↔ ∃ r : ℕ, 0 < r ∧ ∀ᶠ D : ℕ in atTop, Many r 0 D := by
  constructor
  · rintro ⟨_,p,q⟩
    obtain ⟨L,t,f⟩ := cutoff p
    refine ⟨L^2,by positivity,q.mono ?_⟩
    intro D v
    obtain ⟨y,_,l⟩ := f (Nat.zero_le D)
      (by simpa only [gainOn,Nat.sub_zero,normalized_zero,log_one,sub_zero] using v)
    exact ⟨y,l⟩
  rintro ⟨r,p,q⟩
  obtain ⟨c,t,f⟩ := frequent_gain p
  refine ⟨c,t,?_⟩
  filter_upwards [q,eventually_ge_atTop (4*r)] with D v l
  simpa only [gainOn,Nat.sub_zero,normalized_zero,log_one,sub_zero] using
    f (by omega : 4*r ≤ D-0) v

end
end Minima
end ConjectureLab.Collatz
