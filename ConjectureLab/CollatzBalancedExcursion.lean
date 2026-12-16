module

public import ConjectureLab.CollatzBalancedCuts
public import ConjectureLab.CollatzSparseCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Rounding at the end of a downward passage

If the excess of odd over even inputs is high compared with the
accumulated additive correction, its next return to zero is an exact cut.
No constraint on the length or shape of the intervening walk is needed.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Balanced

open Partners Diagonal Sparse

variable {x i k j t b h : ℕ}

/-- At a balanced time the only obstruction to the ceiling is an offset
of at least one. -/
theorem exactCut_iff (p : 0 < x) :
    ExactCut x k ↔ oddSteps (2*k) x = k ∧ off x (2*k) < 1 := by
  unfold ExactCut Partners.Path read
  rw [and_comm]
  refine and_congr_right fun e => ?_
  rw [eq_comm,upper_iff (by decide : 0 < 3) (by decide : 0 < 4) p]
  have lo := (shortcut_envelope (2*k) x).1
  rw [e,pow_mul,show (2:ℕ)^2 = 4 by decide] at lo
  rw [and_iff_right lo,off,mainTerm,e,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  let y := orbit shortcut (2*k) x
  have g : (y : ℝ) - 3^k*x / 4^k < 1 ↔
      (4:ℝ)^k * y < 3^k*x + 4^k := by
    rw [sub_lt_comm,lt_div_iff₀ (by positivity : 0 < (4:ℝ)^k)]
    constructor <;> intro a <;> linarith only [a]
  rw [g]
  exact_mod_cast Iff.rfl

/-- The current integer level is h above the desired discrepancy.
The bound is strict so that reaching level zero gives an exact ceiling. -/
def Ready (x i h : ℕ) : Prop := 1 + off x i < 2 * (3/2:ℝ)^h

theorem Ready.odd (r : Ready x i h) (o : orbit shortcut i x % 2 ≠ 0) :
    Ready x (i+1) (h+1) := by
  unfold Ready at *
  rw [(next_odd o).2,pow_succ]
  linarith only [r]

theorem Ready.even (r : Ready x i (h+1)) (e : orbit shortcut i x % 2 = 0) :
    Ready x (i+1) h := by
  have l : (1:ℝ) ≤ (3/2:ℝ)^h := one_le_pow₀ (by norm_num)
  unfold Ready at *
  rw [(next_even e).2,pow_succ] at r
  linarith only [r,l]

/-- First return to a prescribed level, in coordinates relative to the
starting time. The displacement counts odd inputs twice. -/
theorem Ready.passage (r : Ready x i h)
    (endpt : h + 2 * oddSteps (i+b) x ≤ 2 * oddSteps i x + b) :
    ∃ l ≤ b, h + 2 * oddSteps (i+l) x = 2 * oddSteps i x + l ∧
      off x (i+l) < 1 ∧
      ∀ a < l, 2 * oddSteps i x + a < h + 2 * oddSteps (i+a) x := by
  induction b generalizing i h with
  | zero =>
    simp only [Nat.add_zero] at endpt
    obtain rfl : h = 0 := by omega
    unfold Ready at r
    simp only [pow_zero,mul_one] at r
    exact ⟨0,le_rfl,by simp,by rw [Nat.add_zero]; linarith only [r],by simp⟩
  | succ b ih =>
    cases h with
    | zero =>
      unfold Ready at r
      simp only [pow_zero,mul_one] at r
      exact ⟨0,by omega,by simp,by rw [Nat.add_zero]; linarith only [r],by simp⟩
    | succ h =>
      obtain ⟨k,rk,step⟩ : ∃ k, Ready x (i+1) k ∧
          k + 2 * oddSteps i x + 1 = h+1 + 2 * oddSteps (i+1) x := by
        by_cases e : orbit shortcut i x % 2 = 0
        · exact ⟨h,r.even e,by rw [(next_even e).1]; omega⟩
        · exact ⟨h+2,r.odd e,by rw [(next_odd e).1]; omega⟩
      rw [show i+b.succ = i+1+b by omega] at endpt
      obtain ⟨l,hl,g,z,first⟩ := ih rk (by omega)
      refine ⟨l+1,by omega,?_,?_,?_⟩
      · rw [show i+(l+1) = i+1+l by omega]
        omega
      · rwa [show i+(l+1) = i+1+l by omega]
      · rintro (_ | a) ha
        · simp only [Nat.add_zero]; omega
        · have f := first a (by omega)
          rw [show i+a.succ = i+1+a by omega]
          omega

/-- Positive excess followed by a nonpositive excess forces an exact cut
when the correction at the start satisfies the displayed bound. -/
theorem cut_between (p : 0 < x) (le : i ≤ j) (hi : i+h = 2 * oddSteps i x)
    (r : Ready x i h) (lo : 2 * oddSteps j x ≤ j) :
    ∃ k, i ≤ 2*k ∧ 2*k ≤ j ∧ ExactCut x k ∧
      ∀ a, i ≤ a → a < 2*k → a < 2 * oddSteps a x := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨l,hl,g,z,first⟩ := r.passage (b := b) (by omega)
  let k := oddSteps (i+l) x
  have eq : 2*k = i+l := by unfold k; omega
  refine ⟨k,by omega,by omega,(exactCut_iff p).mpr ?_,?_⟩
  · rw [eq]
    exact ⟨rfl,z⟩
  · intro a ha e
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ha
    have f := first s (by omega)
    omega

/-- Every open interval of nonzero discrepancy is a lower bound on
the largest allowed piece, measured in pairs of shortcuts. -/
theorem Cuts.excursion_le {L d : ℕ} (cuts : Cuts x L d) (p : 0 < x) (le : j ≤ d)
    (nz : ∀ k, i < k → k < j → oddSteps (2*k) x ≠ k) : j ≤ i+L := by
  exact cuts.gap_le p le fun k l r e => nz k l r e.2

end ConjectureLab.Collatz.Balanced
