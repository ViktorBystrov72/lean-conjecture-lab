module

public import ConjectureLab.CollatzContactSplice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# First failure of a linear lower bound

A bound just at the dyadic depths would suffice. Taking the first
failure over all depths gives strict comparisons with every shorter
prefix, including those not at dyadic depths.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- All normalized minima stay on or above the line of slope one. -/
def Line : Prop := ∀ d : ℕ, (d:ℝ) ≤ normalized d + 64

structure Breach (D : ℕ) : Prop where
  below : normalized D + 64 < D
  past : ∀ i < D, (i:ℝ) ≤ normalized i + 64

theorem breach_exists (h : ¬Line) : ∃ D, Breach D := by
  classical
  unfold Line at h
  push Not at h
  exact ⟨Nat.find h,Nat.find_spec h,fun i hi => le_of_not_gt (Nat.find_min h hi)⟩

theorem line_sufficient (l : Line) : CollatzConjecture := by
  apply LinearScan.strip_sufficient
  intro j hj x hx a b r
  let d := 2^j
  have big : 16384 ≤ d := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have p : 0 < x := by omega
  have low := (l d).trans (add_le_add_left (normalized_le p d) 64)
  have bnd : (16384:ℝ) ≤ d := by exact_mod_cast big
  have h : 1000*(d:ℝ) ≤ 1039*level d x := by linarith only [low,bnd]
  rw [level,← mul_div_assoc,le_div_iff₀ (by positivity)] at h
  have v : 1000 * (3:ℝ)^d * d ≤ 1039*orbit grow d x := by linarith only [h]
  exact_mod_cast v

theorem Breach.long (f : Breach D) : 64 < D := by
  have g : (64:ℝ) < D := by linarith only [normalized_pos D,f.below]
  exact_mod_cast g

theorem Breach.room (f : Breach D) (h : Source D x) : x + 64 < D := by
  have a : (x:ℝ) + 64 < D := by linarith only [f.below,h.bound]
  exact_mod_cast a

theorem Breach.backward (f : Breach (j+r)) (e : i < j) :
    normalized (j+r) < normalized (i+r) + ((j-i:ℕ):ℝ) := by
  have c := f.past (i+r) (by omega)
  have b := f.below
  rw [Nat.cast_sub e.le]
  push_cast at c b
  linarith only [c,b]

theorem Breach.comparison (f : Breach (j+r)) (h : Source (j+r) x)
    (p : Path t j x y) (q : Path s i z y) (e : i < j) :
    (gain s i - gain t j) * normalized (j+r) < gain s i * ((j-i:ℕ):ℝ) := by
  have b := mul_lt_mul_of_pos_left (f.backward e) (gain_pos s i)
  linarith only [b,h.compare p q]

theorem Breach.loss (f : Breach (j+r)) (h : Source (j+r) x)
    (p : Path t j x y) (q : Path s i z y) (e : i < j)
    (pc : 0 ≤ c) (b : c ≤ normalized (j+r)) :
    (c - ((j-i:ℕ):ℝ)) * gain s i < c * gain t j := by
  rcases lt_or_ge (gain t j) (gain s i) with a|a
  · have u := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr a.le)
    linarith only [u,f.comparison h p q e]
  have k : (0:ℝ) < ((j-i:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt e
  linarith only [mul_pos k (gain_pos s i),mul_le_mul_of_nonneg_left a pc]

end
end Contacts
end ConjectureLab.Collatz
