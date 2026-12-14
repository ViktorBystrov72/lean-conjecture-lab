module

public import ConjectureLab.CollatzGapProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A high binary valuation forces a fixed linear relation
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

variable {k A t n : ℕ} {v : Fin (k+1) → ℕ} {c : Fin (k+1) → ℚ}

theorem integer_eq (v : Fin (k+1) → ℕ) :
    (fun i => (integerPoint (v 0) (fun j => v j.succ) i : ℚ)) =
      (fun i => (v i:ℚ)) := by
  funext i
  cases i using Fin.cases <;> simp [integerPoint]

theorem planes (R : RationalCase) (p : 0 < A) (l : 0 < k)
    (c : Fin (k+1) → ℚ) (z : c 0 ≠ 0) :
    ∃ W : Finset (Fin (k+1) → ℚ), (∀ a ∈ W, a ≠ 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ t v, Box A n t v → High t (form c v) →
        ∃ a ∈ W, form a v = 0 := by
  classical
  obtain ⟨U,f,g⟩ := R k l (tail c) (A:ℝ)⁻¹ (by positivity)
  have each (V : U) := hyperplane V.val (f _ V.property)
  choose a ne e using each
  refine ⟨univ.image a,?_,?_⟩
  · intro b w
    obtain ⟨V,_,rfl⟩ := mem_image.mp w
    exact ne V
  filter_upwards [price_bound c] with n b t v m h
  obtain ⟨V,i,j⟩ := g _ (nonzero m) ((product_small m z h b).trans (inv_height m p))
  rw [integer_eq] at j
  exact ⟨_,mem_image_of_mem _ (mem_univ (⟨V,i⟩ : U)),e ⟨V,i⟩ _ j⟩

def Vanishes (A n : ℕ) (c : Fin (k+1) → ℚ) :=
  ∀ t v, Box A n t v → High t (form c v) → form c v = 0

theorem drop_zero {c : Fin (k+2) → ℚ} (z : c 0 = 0)
    (e : Vanishes A n (fun i : Fin (k+1) => c i.succ)) : Vanishes A n c := by
  intro t v b h
  have f : form c v = form (fun i : Fin (k+1) => c i.succ) (v ∘ (0 : Fin (k+2)).succAbove) := by
    rw [form,Fin.sum_univ_succ,z,zero_mul,zero_add]
    simp [form]
  rw [f] at h ⊢
  exact e _ _ (b.erase _) h

end
end ConjectureLab.Collatz.SparseGap
