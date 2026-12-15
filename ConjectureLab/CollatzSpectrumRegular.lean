module

public import ConjectureLab.CollatzSpectrumCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A coefficient-free inequality between two finite counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


/-- The inner count omits the base point itself. -/
def regular (n B k : ℕ) : Prop := count n B k ≤ (k+1)*(count n n k+1)

theorem lower_rows (pn : 0 < n) (B : ℕ) :
    ∀ᶠ k in atTop, 4*(∑ j ∈ range (degree n+1), ∑ w ∈ row n B j, Census.size k j w)
      ≤ (k+1)*(count n n k+1) := by
  let S := targets n B (degree n)
  let C := S.card*(3*degree n+1)^degree n
  filter_upwards [local_lower pn,eventually_ge_atTop (4*C*cost (degree n))] with k l h
  have u := sum_le_card_nsmul S (fun v => Census.size k v.1 v.2)
    ((3*degree n+1)^degree n*(k+1)^degree n) (by
    rintro ⟨j,w⟩ a
    obtain ⟨e,f⟩ := mem_targets.mp a
    exact fibre_upper f e _)
  rw [smul_eq_mul,← mul_assoc] at u
  change _ ≤ C*(k+1)^degree n at u
  unfold S targets at u
  rw [sum_sigma] at u
  calc
    _ ≤ _ := Nat.mul_le_mul_left 4 u
    _ ≤ 4*(C*(cost (degree n)*(count n n k+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l)
    _ = 4*C*cost (degree n)*(count n n k+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem upper_row (pn : 0 < n) (r : ReachesOne step n) (l : 5*B ≤ 6*n) :
    ∀ᶠ k in atTop, 4*(∑ w ∈ row n B (degree n+1), Census.size k (degree n+1) w)
      ≤ 3*(k+1)*(count n n k+1) := by
  by_cases a : (row n B (degree n+1)).Nonempty
  · obtain ⟨w,v⟩ := a
    obtain ⟨d,s,e⟩ := (reaches_iff_grow pn).mp r
    have h := (degree_iff pn e).mp (local_bound pn).order
    have b : row n B (degree n+1) = {w} := by
      apply eq_singleton_iff_unique_mem.mpr
      exact ⟨v,fun z c => (singleton_top e pn h l c).trans (singleton_top e pn h l v).symm⟩
    simp only [b,sum_singleton]
    exact adjacent_local pn ((mem_row.mp v).2.2 (by omega))
  simp [not_nonempty_iff_eq_empty.mp a]

theorem regular_of_visit (pn : 0 < n) (r : ReachesOne step n) (l : 5*B ≤ 6*n) :
    ∀ᶠ k in atTop, regular n B k := by
  have b := order_iff.mp (reaches_upper pn r (B := B) (by omega))
  filter_upwards [lower_rows pn B,upper_row pn r l] with k u v
  unfold regular
  refine (card_le_card (checked_sub n B k k)).trans ?_
  rw [b.census,sum_range_succ]
  linarith only [u,v]

end
end ConjectureLab.Collatz.Spectrum
