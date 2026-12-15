module

public import ConjectureLab.CollatzSpectrumDecompose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform depth for the finite synchronization test
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem lift (p : Path k j y w) (e : orbit grow l (orbit grow j n) = orbit grow l w)
    (h : j+l ≤ D) : orbit grow D (2^k*n) = orbit grow D y := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [grow_add (j+l),grow_add (j+l),grow_add j,grow_add j,grow_scale,
    image_of_path p,grow_scale l,grow_scale l,e]

theorem row_fibre (a : w ∈ row n B j) :
    ∀ᶠ D in atTop, ∀ k, Census.fibre k j w ⊆ checked n B k D := by
  obtain ⟨l,e⟩ := (mem_row.mp a).2.1
  filter_upwards [eventually_ge_atTop (j+l)] with D h k y b
  have p := Census.mem.mp b
  exact mem_checked.mpr ⟨(mem_pool.mp ((cut_iff p).mpr a)).1,lift p e h⟩

theorem Bound.stable (h : Bound n B D) :
    ∀ᶠ l in atTop, ∀ k, checked n B k l = pool n B k := by
  have s : ∀ᶠ l in atTop, ∀ a ∈ targets n B D, ∀ k,
      Census.fibre k a.1 a.2 ⊆ checked n B k l := by
    apply (eventually_all_finset _).mpr
    rintro ⟨j,w⟩ b
    exact row_fibre (mem_targets.mp b).2
  filter_upwards [s] with l a k
  refine Subset.antisymm (checked_sub _ _ _ _) (fun y b => ?_)
  have r := at_cut b
  exact a ⟨_,_⟩ (mem_targets.mpr ⟨h r,r⟩) k (Census.mem.mpr ⟨rfl,rfl⟩)

theorem Bound.exact_count (h : Bound n B D) :
    ∀ᶠ k in atTop, count n B k = (pool n B k).card := by
  filter_upwards [h.stable] with k a
  rw [count,a]

end
end ConjectureLab.Collatz.Spectrum
