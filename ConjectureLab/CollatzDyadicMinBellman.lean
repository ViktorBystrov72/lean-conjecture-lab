module

public import ConjectureLab.CollatzDyadicMinExamples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite last-gap rule for the normalized optimum
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


/-- One may optimize the prefix before comparing possible last gaps.
The bound is independent of the numerical size of the target. -/
structure OptionAt (d y t x : ℕ) : Prop where
  witness : ∃ k z s, 0 < k ∧ k ≤ 3*d+4 ∧ 3*z+1 = 2^k*y ∧
    Optimal d s x z ∧ t = s+k

theorem OptionAt.path (a : OptionAt d y t x) : Path t (d+1) x y := by
  obtain ⟨k,z,s,p,_,e,b,rfl⟩ := a.witness
  exact b.path.join (gap_path p e)

theorem OptionAt.odd (a : OptionAt d y t x) : ¬2 ∣ x := by
  obtain ⟨_,_,_,_,_,_,b,_⟩ := a.witness
  exact b.odd

theorem option_of_optimal (o : ¬2 ∣ y) (a : Optimal (d+1) t x y) :
    OptionAt d y t x := by
  obtain ⟨s,z,k,b,e⟩ := split_optimal a o
  have g : Allowed d (z%3^d) k := ⟨_,_,_,_,b,rfl⟩
  exact ⟨k,z,s,b.pos,g.length.2,b.step,b.prefixOpt,e⟩

theorem bellman (o : ¬2 ∣ y) (u : ¬3 ∣ y) :
    Optimal (d+1) t x y ↔ OptionAt d y t x ∧
      ∀ ⦃s w⦄, OptionAt d y s w → 2^s*x ≤ 2^t*w := by
  refine ⟨fun a => ⟨option_of_optimal o a,fun _ _ b => a.least b.path⟩,?_⟩
  rintro ⟨a,b⟩
  obtain ⟨s,w,e⟩ := exists_odd u o (d+1)
  obtain ⟨rfl,rfl⟩ := odd_pow_unique a.odd e.odd
    (le_antisymm (b (option_of_optimal o e)) (e.least a.path))
  exact e

theorem base (o : ¬2 ∣ z) : Optimal 0 0 z z := by
  refine ⟨o,⟨rfl,rfl⟩,?_⟩
  intro s x p
  have e : x = 2^s*z := image_of_path p
  rw [pow_zero,one_mul,e]

end
end ConjectureLab.Collatz.DyadicMin
