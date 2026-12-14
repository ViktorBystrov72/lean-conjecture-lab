module

public import ConjectureLab.CollatzRoundShadow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A vanishing charge forces a quantitative drop
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

variable {x y k m : ℕ}

/-- A lower bound along the interval gives an upper bound on the pulled offset. -/
theorem offset_drop (p : 2 ≤ m) (l : ∀ i ≤ k, m ≤ orbit shortcut i y) :
    m * offset k y ≤ 2*(y:ℝ) := by
  have b : (2:ℝ) ≤ m := by exact_mod_cast p
  induction k generalizing y with
  | zero =>
    have a : (m:ℝ) ≤ y := by exact_mod_cast (show m ≤ y from l 0 le_rfl)
    rw [offset]
    linarith
  | succ k ih =>
    have g := ih (y:=shortcut y) (fun i h => l (i+1) (by omega))
    rw [offset,pull]
    split
    · rename_i e
      have a : 2*(shortcut y:ℝ)=y := by
        exact_mod_cast (show 2*shortcut y=y by rw [shortcut,ite_eq_left e]; omega)
      linarith only [a,g]
    rename_i e
    have a : 2*(shortcut y:ℝ)=3*y+1 := by
      exact_mod_cast (show 2*shortcut y=3*y+1 by rw [shortcut,ite_eq_right e]; omega)
    have u : (m:ℝ) ≤ y := by exact_mod_cast (show m ≤ y from l 0 (by omega))
    rw [back,mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
    apply max_le <;> linarith only [a,g,b,u]

/-- Hits a prescribed lower scale whenever the auxiliary motion returns. -/
theorem forced_drop (p : 2 < x) (h : fee k x = 0) :
    ∃ i ≤ k+1, 7*orbit shortcut i x ≤ 6*x+2 := by
  by_cases e : x%2=0
  · refine ⟨1,by omega,?_⟩
    change 7*shortcut x ≤ 6*x+2
    rw [shortcut,ite_eq_left e]
    omega
  let z := (6*x+2)/7+1
  by_contra! bad
  have g := offset_drop (k:=k) (m:=z) (y:=shortcut x) (by unfold z; omega) (by
    intro i l
    have u : 6*x+2 < 7*orbit shortcut i (shortcut x) := bad (i+1) (by omega)
    unfold z
    omega)
  rw [fee,lost,ite_eq_right e,charge,max_eq_left_iff] at h
  have w : (7:ℝ) ≤ 2*offset k (shortcut x) := by linarith only [h]
  have a : 2*(shortcut x:ℝ)=3*x+1 := by
    exact_mod_cast (show 2*shortcut x=3*x+1 by rw [shortcut,ite_eq_right e]; omega)
  have c : 6*(x:ℝ)+2 < 7*z := by
    exact_mod_cast (show 6*x+2 < 7*z by unfold z; omega)
  linarith only [g,a,c,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) z)]

theorem finite_drop (p : 2 < x) (l : x < 3145728) :
    ∃ i ≤ 257, 7*orbit shortcut i x ≤ 6*x+2 :=
  forced_drop p (vanishing l le_rfl)

end
end ConjectureLab.Collatz.Rounding
