module

public import ConjectureLab.CollatzGapSubspace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eliminating all summands below a binary gap
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

variable {k A t n : ℕ}

theorem remove (c : Fin (k+2) → ℚ) {a : Fin (k+2) → ℚ} (z : a ≠ 0)
    (ih : ∀ b : Fin (k+1) → ℚ, ∀ᶠ n : ℕ in atTop, Vanishes A n b) :
    ∀ᶠ n : ℕ in atTop, ∀ t v, Box A n t v → High t (form c v) →
      form a v = 0 → form c v = 0 := by
  obtain ⟨j,b⟩ := Function.ne_iff.mp z
  filter_upwards [ih (eliminate c a j)] with n w t v g f h
  rw [substitute h j b c] at f ⊢
  exact w _ _ (g.erase _) f

/-- Fix a rational linear form and a height exponent. A linear combination
with a gap of at least 2n between the binary powers in the terms and
the power dividing the answer must vanish for all large n. -/
theorem vanish (R : RationalCase) (p : 0 < A) (c : Fin (k+1) → ℚ) :
    ∀ᶠ n : ℕ in atTop, Vanishes A n c := by
  induction k with
  | zero =>
    filter_upwards [eventually_ge_atTop (c 0).num.natAbs] with n l t v g h
    simp [form] at h
    simpa [form] using (g.1 0).single (c 0) (l.trans_lt Nat.lt_two_pow_self) h
  | succ k ih =>
    by_cases z : c 0 = 0
    · exact (ih (fun i => c i.succ)).mono (fun _ e => drop_zero z e)
    obtain ⟨W,ne,cov⟩ := planes R p (Nat.succ_pos _) c z
    have l : ∀ᶠ n : ℕ in atTop, ∀ a ∈ W, ∀ t v, Box A n t v → High t (form c v) →
        form a v = 0 → form c v = 0 :=
      W.eventually_all.mpr fun a w => remove c (ne a w) ih
    filter_upwards [l,cov] with n f e t v g h
    obtain ⟨a,w,b⟩ := e t v g h
    exact f a w t v g h b

theorem vanish_all (R : RationalCase) (p : 0 < A) (W : Finset (Fin (k+1) → ℚ)) :
    ∀ᶠ n : ℕ in atTop, ∀ c ∈ W, Vanishes A n c :=
  W.eventually_all.mpr fun c _ => vanish R p c

end
end ConjectureLab.Collatz.SparseGap
