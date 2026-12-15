module

public import ConjectureLab.CollatzDyadicMinCriterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite dyadic drop at every nontrivial odd input would suffice
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


def Drop (d n : ℕ) : Prop := low d n < 2^(3*d)*n

theorem drop_iff (pn : 0 < n) :
    Drop d n ↔ ∃ k y, y < 2^k*n ∧ orbit grow d y = 2^k*orbit grow d n := by
  refine ⟨fun l => ⟨_,_,l,low_image d n⟩,?_⟩
  rintro ⟨k,y,l,e⟩
  apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
  exact (low_le pn e).trans_lt
    ((Nat.mul_lt_mul_of_pos_left l (by positivity : 0 < 2^(3*d))).trans_eq (by ring))

theorem Drop.later (pn : 0 < n) (h : Drop d n) (l : d ≤ i) : Drop i n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨k,y,b,e⟩ := (drop_iff pn).mp h
  exact (drop_iff pn).mpr ⟨k,y,b,by rw [grow_add,grow_add,e,grow_scale]⟩

theorem bottom_no_drop : Bottom n ↔ ∀ d, ¬Drop d n := by
  rw [bottom_iff]
  refine forall_congr' fun d => ?_
  exact ⟨fun e => not_lt_of_ge e.ge,fun a => le_antisymm
    (left_self _ _) (le_of_not_gt a)⟩

theorem reduction :
    CollatzConjecture ↔ ∀ x, 1 < x → ¬2 ∣ x → ∃ d, Drop d x := by
  constructor
  · intro c x l o
    by_contra! g
    have := odd_bottom o (bottom_no_drop.mpr g) (c x (by omega))
    omega
  intro f n p
  by_contra h
  obtain ⟨x,l,o,b,_⟩ := miss_to_bottom p h
  obtain ⟨d,e⟩ := f x l o
  exact bottom_no_drop.mp b d e

theorem single_test (o : ¬2 ∣ x) (h : ¬Drop d x) :
    ∀ i ≤ d, ¬2^(4*i+1) ∣ orbit grow i x := by
  intro i l
  have px : 0 < x := by omega
  have g : Guard i x := by
    intro y _ e
    by_contra! lt
    apply h
    refine Drop.later px ((drop_iff px).mpr ⟨0,2*y,by simpa,?_⟩) l
    rw [pow_zero,one_mul,e]
    simpa only [pow_one] using grow_scale i 1 y
  exact (guarded o g).1

end
end ConjectureLab.Collatz.DyadicMin
