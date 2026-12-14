module

public import ConjectureLab.CollatzDelayChain
public import ConjectureLab.CollatzInverseSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Tracking all intermediate first visits on short inverse paths
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Routing

/-- The inequality measures the detour needed by the odd steps.
It applies to every seed, including those chosen without optimizing time. -/
theorem detour (f : Band b y) (c : Clock y (b+h) (i+1)) :
    84*(i+2) ≤ 53*h := by
  have a := grow_lower y (i+1)
  rw [c.hit,pow_add 2 b] at a
  have u := (Nat.mul_le_mul_left (3^(i+1)) f.1).trans a
  rw [← mul_assoc,← pow_succ,mul_comm (2^b)] at u
  have z := Nat.le_of_mul_le_mul_right u (Nat.two_pow_pos b)
  have l := (Nat.pow_le_pow_left (by decide : 2^84 ≤ 3^53) (i+2)).trans
    (show (3^53)^(i+2) ≤ (2^h)^53 by
      rw [← pow_mul,mul_comm,pow_mul]
      exact Nat.pow_le_pow_left z _)
  rw [← pow_mul,← pow_mul,mul_comm h] at l
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp l

def Series (k s i h : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, f 0 = 4 ∧ f i = h ∧
    (∀ j < i, f j + 1 ≤ f (j+1) ∧ f (j+1) ≤ f j + 2) ∧
    ∀ j ≤ i, Fits k s j (f j) ∧ 84*(j+2) ≤ 53*f j

theorem Series.more (r : Series k s i h) (p : Fits k s (i+1) v)
    (u : 84*(i+1+2) ≤ 53*v) (a : h+1 ≤ v) (b : v ≤ h+2) :
    Series k s (i+1) v := by
  obtain ⟨f,e,z,g,q⟩ := r
  refine ⟨fun j => if j ≤ i then f j else v, by simp [e], by simp,?_,?_⟩
  · intro j l
    rcases lt_or_eq_of_le (show j ≤ i by omega) with t|rfl
    · simpa only [ite_eq_left t.le, ite_eq_left (show j+1 ≤ i from t)] using g j t
    simp [z,a,b]
  intro j l
  rcases lt_or_eq_of_le l with t|rfl
  · have m : j ≤ i := by omega
    simpa only [ite_eq_left m] using q j m
  simpa using And.intro p u

structure Route (k s i y b h : ℕ) : Prop where
  pos : 5 ≤ y
  odd : y%2=1
  unit : ¬3 ∣ y
  band : Band b y
  first : Clock y (b+h) (i+1)
  history : Series k s i h

theorem start (l : s+4 ≤ k) : Route k s 0 5 0 4 := by
  refine ⟨by decide,by decide,by decide,⟨by decide,by decide⟩,five,
    fun _ => 4,rfl,rfl,fun j u => by omega,?_⟩
  intro j u
  obtain rfl : j=0 := by omega
  exact ⟨fit initial (by omega),by decide⟩

end
end Delays
end ConjectureLab.Collatz
