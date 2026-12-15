module

public import ConjectureLab.CollatzLinearRouteMiddle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total discounted code weight seen through the kernel
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
theorem by_cost (p : 128 ≤ m) (l : b ≤ m) (a : w.length=m) (d : ℕ) :
    (∑ x ∈ active b (2*m) with used m x w=d, fourier.path (2*m) x w) ≤ ((2:ℝ)^168)^d := by
  let f := fun e : List ℤ => e.take (m/2)
  let S := {x ∈ active b (2*m) | used m x w=d}
  have h (x : ℕ) (hx : x ∈ S) : label m x w ∈ (codes d).image f := by
    obtain ⟨r,t⟩ := mem_filter.mp hx
    obtain ⟨u,hc,g⟩ := (encode_lower (w:=w) (by rw [a]; exact full_slice p l) r).2
    change u ∈ codes (used m x w) at hc
    rw [t] at hc
    exact mem_image.mpr ⟨u,hc,g⟩
  rw [← sum_fiberwise_of_maps_to h (fun x => fourier.path (2*m) x w)]
  calc
    _ ≤ ∑ _ ∈ (codes d).image f, (1:ℝ) := by
      apply sum_le_sum
      intro e _
      apply le_trans _ (label_mass p l a e)
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (filter_subset _ _)) (fun x _ _ => (fourier.bounds _ _ _).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (card_image_le.trans (code_bound d) : #((codes d).image f) ≤ _)

theorem code_sum (p : 128 ≤ m) (l : b ≤ m) (a : w.length=m) :
    (∑ x ∈ active b (2*m), fourier.path (2*m) x w * price^used m x w) ≤ 1 := by
  let index (x : ℕ) := used m x w - 1
  have inc (x : ℕ) : index x + 1 = used m x w := Nat.sub_add_cancel (used_pos p _ _)
  have h (x : ℕ) (hx : x ∈ active b (2*m)) : index x ∈ range m := by
    have s := (encode_lower (w:=w) (by rw [a]; exact full_slice p l) hx).1
    exact mem_range.mpr ((inc x).le.trans (s.trans_eq a))
  rw [← sum_fiberwise_of_maps_to h (fun x => fourier.path (2*m) x w * price^used m x w)]
  apply le_trans _ (half_sum m)
  apply sum_le_sum
  intro i _
  have e : {x ∈ active b (2*m) | index x = i} =
      {x ∈ active b (2*m) | used m x w = i+1} := by
    ext x
    simp only [mem_filter,← inc x,Nat.succ.injEq]
  rw [e]
  calc
    _ = (∑ x ∈ active b (2*m) with used m x w=i+1, fourier.path (2*m) x w) * price^(i+1) := by
      rw [sum_mul]
      exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
    _ ≤ ((2:ℝ)^168)^(i+1)*price^(i+1) :=
      mul_le_mul_of_nonneg_right (by_cost p l a _) (pow_nonneg price_pos.le _)
    _ = _ := by rw [← mul_pow,show (2:ℝ)^168 * price = 1/2 by norm_num [price]]

end
end ConjectureLab.Collatz.LinearRoute
