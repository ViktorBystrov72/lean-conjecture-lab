module

public import ConjectureLab.CollatzContactEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The cost of changing a path at a smaller odd count

An improvement that uses k fewer odd inputs must save time. Its
gain is trapped in an explicit interval. This concerns all paths
with a common endpoint, including arrivals after a repetition.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem saving_time (a : i < j) (e : gain t j < gain s i) : s < t := by
  by_contra! h
  rw [gain,gain,div_lt_div_iff₀ (by positivity) (by positivity)] at e
  exact e.not_ge (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) a.le)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) (by positivity) (by positivity))

theorem ratio (a : i ≤ j) (e : s ≤ t) :
    gain t j = gain s i * gain (t-s) (j-i) := by
  rw [← gain_add,Nat.add_sub_of_le e,Nat.add_sub_of_le a]

theorem Restricted.cost (h : Restricted x) (l : j ≤ x + 64)
    (p : Path t j x y) (q : Path s i z y) (a : gain t j < gain s i) :
    3^(j-i) < 2^(t-s) ∧ x * Markers.gap (t-s) (j-i) < (j-i)*2^(t-s) := by
  have b := h.longer l p q a
  have e := saving_time b a
  have u := h.shorter l p q b
  rw [ratio b.le e.le] at a u
  have lt : 3^(j-i) < 2^(t-s) := by
    have g := (mul_lt_iff_lt_one_right (gain_pos s i)).mp a
    rw [gain,div_lt_one (by positivity)] at g
    exact_mod_cast g
  refine ⟨lt,?_⟩
  rw [mul_left_comm (x:ℝ),mul_comm _ (gain s i),mul_lt_mul_iff_right₀ (gain_pos _ _),
    gain,← mul_div_assoc,lt_div_iff₀ (by positivity)] at u
  have f : (x:ℝ)*Markers.gap (t-s) (j-i) < ((j-i:ℕ):ℝ)*2^(t-s) := by
    rw [Markers.gap,Nat.cast_sub lt.le]
    push_cast only [Nat.cast_pow,Nat.cast_ofNat]
    linarith only [u]
  exact_mod_cast f

/-- For up to j odd inputs, every positive logarithmic gap buys
a loss of at least k/x in the multiplicative slope. -/
def Separated (x j : ℕ) : Prop :=
  ∀ k, 0 < k → k ≤ j → ∀ b, 3^k < 2^b → k*2^b ≤ x*Markers.gap b k

theorem Restricted.winner (h : Restricted x) (l : j ≤ x + 64)
    (p : Path t j x y) (sep : Separated x j) : Peaks.Winner Set.univ y x t := by
  refine ⟨⟨Set.mem_univ _,p.1,?_⟩,?_⟩
  · intro z s _ b
    unfold Peaks.slope
    rw [p.2]
    by_contra! a
    have q : Path s (oddSteps s z) z y := ⟨b,rfl⟩
    have c := h.cost l p q a
    exact c.2.not_ge (sep _ (Nat.sub_pos_of_lt (h.longer l p q a)) (Nat.sub_le _ _) _ c.1)
  intro z s _ b a
  unfold Peaks.slope at a
  rw [p.2] at a
  exact h.tie l p (show Path s (oddSteps s z) z y from ⟨b,rfl⟩) a

end
end Contacts
end ConjectureLab.Collatz
