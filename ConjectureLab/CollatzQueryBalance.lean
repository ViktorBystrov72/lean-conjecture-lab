module

public import ConjectureLab.CollatzQueryBinomial
public import ConjectureLab.CollatzUnitPeriods
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Balance of the weighted odd branch on a complete doubling orbit

Use zero values at multiples of three. In a full period the map from
odd parents back to their targets gives every lower residue once.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

open Finset Frontier

variable {i j n x y : ℕ} {f : ℕ → ℝ}

/-- The constant function on the units, extended by zero. -/
def baseRow (y : ℕ) : ℝ := if 3 ∣ y then 0 else 1

def oddRow (f : ℕ → ℝ) (y : ℕ) : ℝ := if y%3 = 2 then 3*f (parent y) else 0

structure Row (n : ℕ) (f : ℕ → ℝ) : Prop where
  zero : ∀ y, 3 ∣ y → f y = 0
  congr : ∀ {x y}, x ≡ y [MOD 3^n] → f x = f y

theorem base_row : Row 1 baseRow := by
  refine ⟨fun y a => by simp [baseRow,a],?_⟩
  intro x y e
  change x%3 = y%3 at e
  simp only [baseRow,Nat.dvd_iff_mod_eq_zero,e]

theorem Row.lift (h : Row n f) : Row (n+1) f :=
  ⟨h.zero,fun e => h.congr (Nat.ModEq.of_dvd (pow_dvd_pow 3 (Nat.le_succ n)) e)⟩

theorem Row.odd (h : Row n f) : Row (n+1) (oddRow f) := by
  refine ⟨fun y a => by simp [oddRow,show y%3 ≠ 2 by omega],?_⟩
  intro x y e
  have r : x%3 = y%3 := e.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero _))
  rw [oddRow,oddRow,r]
  split
  · congr 1
    apply h.congr
    have g := e.mul_left 2
    rw [show 2*x = 3*parent x+1 by unfold parent; omega,
      show 2*y = 3*parent y+1 by unfold parent; omega,pow_succ'] at g
    exact Nat.ModEq.mul_left_cancel' (by decide)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) g)
  rfl

theorem Row.error (h : Row n f) : Row (n+1) (fun y => oddRow f y - f y) :=
  ⟨fun y a => by rw [h.odd.zero y a,h.zero y a,sub_zero],
    fun e => congrArg₂ (· - ·) (h.odd.congr e) (h.lift.congr e)⟩

theorem Row.triple (h : Row n f) :
    ∑ y ∈ range (3^(n+1)), f y = 3 * ∑ y ∈ range (3^n), f y := by
  have a (y) : f (3^n+y) = f y := h.congr (Nat.add_mod_left _ _)
  have b (y) : f (3^n+3^n+y) = f y := by rw [add_assoc,a,a]
  rw [pow_succ',show 3*3^n = (3^n+3^n)+3^n by omega,sum_range_add,sum_range_add]
  simp only [a,b]
  ring

theorem odd_sum (f : ℕ → ℝ) (q : ℕ) :
    ∑ y ∈ range (3*q), oddRow f y = 3 * ∑ i ∈ range q, f (2*i+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have a : oddRow f (3*q) = 0 := by simp [oddRow]
    have b : oddRow f (3*q+1) = 0 := by simp [oddRow]
    have c : oddRow f (3*q+2) = 3*f (2*q+1) := by
      rw [oddRow,ite_eq_left (by omega),parent,show (3*q+2)/3=q by omega]
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
      ih,a,b,c]
    ring

theorem Row.permute (h : Row n f) :
    ∑ i ∈ range (3^n), f (2*i+1) = ∑ i ∈ range (3^n), f i := by
  let P := fun i : ℕ => (2*i+1)%3^n
  let S := range (3^n)
  have inj : Set.InjOn P S := by
    intro i hi j hj e
    have a : 2*i+1 ≡ 2*j+1 [MOD 3^n] := e
    exact (Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow_left n)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) a)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  have surj : S.image P = S := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    rw [card_image_of_injOn inj]
  calc
    _ = ∑ z ∈ S.image P, f z := by
      rw [sum_image inj]
      exact sum_congr rfl fun i _ => h.congr (Nat.mod_mod _ _).symm
    _ = _ := by rw [surj]

theorem Row.balanced (h : Row n f) :
    ∑ y ∈ range (3^(n+1)), (oddRow f y - f y) = 0 := by
  rw [sum_sub_distrib,h.triple,pow_succ',odd_sum,h.permute,sub_self]

end
end ConjectureLab.Collatz.Census
