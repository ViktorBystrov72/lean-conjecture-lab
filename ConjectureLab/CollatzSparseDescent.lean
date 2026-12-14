module

public import ConjectureLab.CollatzSparseElimination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Excluding all exceptional subspaces by descent

The finite set at each stage depends on the coefficients. After
substitution these coefficients are still fixed rationals, so a
single threshold suffices for all the resulting lower dimensions.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}

def Excludes (h D : ℕ) (c : Fin k → ℚ) : Prop :=
  ∀ x u t, Saving h x u t → ∀ v : Fin k → ℕ, Terms D (3^u*x) v →
    ¬Divides c (3^u*x) t v

theorem descend (c : Fin (k+1) → ℚ) (a : Fin (k+2) → ℚ) (nz : a ≠ 0)
    (ih : ∀ b : Fin k → ℚ, ∀ᶠ D : ℕ in atTop, Excludes h D b) :
    ∀ᶠ D : ℕ in atTop, ∀ x u t, Saving h x u t → ∀ v : Fin (k+1) → ℕ,
      Terms D (3^u*x) v → Divides c (3^u*x) t v →
        form a (point (3^u*x) v) ≠ 0 := by
  by_cases z : a 0 = 0
  · obtain ⟨j,pj⟩ := pivot a nz z
    let b : Fin (k+1) → ℚ := fun i => a i.succ
    filter_upwards [ih (eliminate c b j)] with D e
    intro x u t low v ok dv eq
    rw [form_point,z,zero_mul,zero_add] at eq
    apply e x u t low (v ∘ j.succAbove) (fun i => ok _)
    obtain ⟨w,l⟩ := dv
    exact ⟨w,by rw [← substitute (b:=b) eq j pj c]; exact l⟩
  · filter_upwards [off_hyperplane a z] with D e
    exact fun x u t low v ok _ => e _ v (Nat.zero_lt_of_lt low.large) ok

theorem Input.exclude (s : Input) (ph : 0 < h) (c : Fin k → ℚ) :
    ∀ᶠ D : ℕ in atTop, Excludes h D c := by
  induction k with
  | zero => exact Eventually.of_forall fun _ _ _ _ low v _ => low.nonempty c v
  | succ k ih =>
    obtain ⟨L,nz,cover⟩ := s (k+1) (Nat.succ_pos _) c h ph
    have a : ∀ᶠ D : ℕ in atTop, ∀ b ∈ L, ∀ x u t, Saving h x u t →
        ∀ v : Fin (k+1) → ℕ, Terms D (3^u*x) v → Divides c (3^u*x) t v →
          form b (point (3^u*x) v) ≠ 0 :=
      L.eventually_all.mpr fun b mb => descend c b (nz b mb) ih
    filter_upwards [a,eventually_gt_atTop 0] with D out pd
    intro x u t low v ok dv
    obtain ⟨b,mb,e⟩ := cover x u t low v (ok.small pd) dv
    exact out b mb x u t low v ok dv e

theorem Input.uniform (s : Input) (ph : 0 < h) (L : Finset (Fin k → ℚ)) :
    ∀ᶠ D : ℕ in atTop, ∀ c ∈ L, Excludes h D c :=
  L.eventually_all.mpr fun c _ => s.exclude ph c

end
end Sparse
end ConjectureLab.Collatz
