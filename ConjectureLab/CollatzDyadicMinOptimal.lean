module

public import ConjectureLab.CollatzDyadicMinDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimizing the normalized input over every inverse time
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


/-- An odd initial digit and the smallest normalized input among paths
to this target, allowing any shortcut time but fixing the odd count. -/
structure Optimal (d t x z : ℕ) : Prop where
  odd : ¬2 ∣ x
  path : Path t d x z
  least : ∀ ⦃s y⦄, Path s d y z → 2^s*x ≤ 2^t*y

theorem optimal_iff (o : ¬2 ∣ x) (r : Read d x t z) :
    Optimal d t x z ↔ ¬Drop d x := by
  have p : 0 < x := by omega
  constructor
  · intro a h
    obtain ⟨k,y,l,e⟩ := (drop_iff p).mp h
    have py : 0 < y := by
      by_contra! b
      rw [show y = 0 by omega,zero_image] at e
      exact (Nat.mul_pos (Nat.two_pow_pos _) (Savings.positive p d)).ne e
    rw [r.1,← mul_assoc,← pow_add] at e
    have f := a.least (path_to_odd py e r.2)
    rw [add_comm,pow_add,mul_assoc] at f
    exact l.not_ge (Nat.le_of_mul_le_mul_left f (by positivity))
  intro h
  refine ⟨o,path_to_odd p r.1 r.2,?_⟩
  intro s y q
  by_contra! l
  apply h
  exact (drop_iff p).mpr ⟨s,2^t*y,l,by rw [grow_scale,image_of_path q,r.1,mul_left_comm]⟩

theorem odd_pow_unique (a : ¬2 ∣ x) (b : ¬2 ∣ y) (e : 2^s*x = 2^t*y) :
    s = t ∧ x = y := by
  have h : Read 0 (2^s*x) s x := ⟨rfl,a⟩
  have k : Read 0 (2^s*x) t y := ⟨e,b⟩
  have l := h.div_iff.mp (k.div_iff.mpr le_rfl)
  have r := k.div_iff.mp (h.div_iff.mpr le_rfl)
  obtain rfl := le_antisymm r l
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) e⟩

theorem Optimal.unique (a : Optimal d t x z) (b : Optimal d s y z) :
    t=s ∧ x=y := by
  obtain ⟨u,v⟩ := odd_pow_unique a.odd b.odd (le_antisymm (a.least b.path) (b.least a.path))
  exact ⟨u.symm,v⟩

end
end ConjectureLab.Collatz.DyadicMin
