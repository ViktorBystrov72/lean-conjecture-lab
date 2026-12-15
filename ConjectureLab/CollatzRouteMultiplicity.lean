module

public import ConjectureLab.CollatzRouteSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The multiplicity of the three frequency shifts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

open Mixing
open scoped ComplexConjugate

theorem permute_sum (n p : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range (27^n), f (x*2^p%27^n)) = ∑ y ∈ range (27^n), f y := by
  let s := range (27^n)
  let g := fun x : ℕ => x*2^p%27^n
  have inj : Set.InjOn g ↑s := by
    intro x hx y hy h
    have q : x*2^p ≡ y*2^p [MOD 27^n] := h
    exact (Nat.ModEq.cancel_right_of_coprime (cop n p) q).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have eq : s.image g = s := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    rw [card_image_of_injOn inj]
  exact (sum_image inj).symm.trans (congrArg (fun t => ∑ x ∈ t, f x) eq)

theorem repeated (n p k : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range (27^n*k), f (x*2^p%27^n)) = k * ∑ y ∈ range (27^n), f y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    simp only [add_mul,mul_assoc,Nat.mul_add_mod]
    exact permute_sum _ _ _

theorem stretch (n p : ℕ) (l : 0 < k) (f : ℕ → ℝ) (h : ∀ x, 0 ≤ f x) :
    (∑ x ∈ range (27^n), f ((x*k)*2^p%27^n)) ≤ k * ∑ y ∈ range (27^n), f y := by
  let s := (range (27^n)).image (fun x => x*k)
  have a : s ⊆ range (27^n*k) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_right (mem_range.mp hy) l)
  rw [← repeated n p k f]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg a (fun _ _ _ => h _))
  rw [show s = _ by rfl,sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right l e)]

def portion (b n k p : ℕ) (w : List Bool) (x : ℕ) :=
  cube b n (at_level n (x*(k*2^p)) w) w

theorem portion_sum (b n p : ℕ) (l : 0 < k) (w : List Bool) :
    (∑ x ∈ range (27^n), portion b n k p w x) ≤
      k * ∑ y ∈ range (27^n), cube b n y w := by
  simp only [portion,at_level,← mul_assoc, mul_assoc (_*k) (2^p),← pow_add]
  exact stretch n (p+rise w) l (fun x => cube b n x w) (fun _ => cube_nonneg _ _ _ _)

end
end ConjectureLab.Collatz.Route
