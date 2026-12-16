module

public import ConjectureLab.CollatzDigitDrift
public import ConjectureLab.CollatzDigitBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing residue tests under an arbitrary lower-set restriction
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real Synchronization LogTwoThree
open scoped Classical
noncomputable section

variable {N n H m h : ℕ} {L S R : Test}

def Lower (L : Test) : Prop := ∀ t d p q, L (t+p) (d+q) → L t d

def select (L S : Test) (m r u : ℕ) : Test :=
  fun t d => L t d ∧ S ((t+r)%m) ((d+u)%m)

def allowance (m n H h : ℕ) : ℝ := (m:ℝ)/n + 10*m*H*rate h

theorem freq_mono (f : ∀ t d, S t d → R t d) (N : ℕ) : freq S N ≤ freq R N := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  apply mark_mono
  rintro ⟨t,d,l,g⟩
  exact ⟨t,d,l,f t d g⟩

theorem difference (hm : 0 < m) (r i : ℕ) : ∃ a : ℕ, a+r ≡ i [MOD m] := by
  refine ⟨i+(m-1)*r,?_⟩
  rw [add_assoc,← Nat.succ_mul,show (m-1).succ=m by omega]
  exact Nat.add_mul_mod_self_left _ _ _

private theorem transport (h₀ : 2^h ≤ N) (hn : 0 < n) (b : Accuracy n H)
    (hm : 0 < m) (down : Lower L) (S : Test) (r u i j : ℕ) :
    freq (select L S m r u) N - freq (select L S m i j) N ≤ allowance m n H h := by
  obtain ⟨v,x⟩ := difference hm r i
  obtain ⟨w,y⟩ := difference hm u j
  obtain ⟨p,q,pr,qu,f,g⟩ := translation hn b hm v w
  have z : freq (shift (select L S m r u) p q) N ≤ freq (select L S m i j) N := by
    apply freq_mono
    rintro t d ⟨l,s⟩
    have k : (t+p+r)%m = (t+i)%m := by
      rw [Nat.add_assoc]
      exact (((pr.add_right _).trans x).add_left t)
    have o : (d+q+u)%m = (d+j)%m := by
      rw [Nat.add_assoc]
      exact (((qu.add_right _).trans y).add_left d)
    exact ⟨down _ _ _ _ l,by rwa [k,o] at s⟩
  have a := (abs_le.mp (drift (select L S m r u) h₀ p q)).1
  have u₀ : (p:ℝ)+4*q ≤ 10*m*H := by exact_mod_cast g
  unfold allowance
  unfold LogTwoThree.diff at f
  linarith only [z,a,f,mul_le_mul_of_nonneg_right u₀ (rate_pos h).le]

/-- Nonnegative representatives of every shift allow the lower set to
be retained without a separate error for its boundary. -/
theorem compare (h₀ : 2^h ≤ N) (hn : 0 < n) (b : Accuracy n H)
    (hm : 0 < m) (down : Lower L) (S : Test) (r u i j : ℕ) :
    |freq (select L S m r u) N - freq (select L S m i j) N| ≤ allowance m n H h := by
  exact abs_sub_le_iff.mpr
    ⟨transport h₀ hn b hm down S r u i j,transport h₀ hn b hm down S i j r u⟩

end
end ConjectureLab.Collatz.ClockLaw
