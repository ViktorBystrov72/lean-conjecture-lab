module

public import ConjectureLab.CollatzLinearRouteGrowth
public import ConjectureLab.CollatzLinearSyncIntervals
public import ConjectureLab.CollatzRouteTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous first arrivals at a linear odd count
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
variable {Z H A B D : ℕ}

theorem threshold_bound :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ H, H ≤ C*n ∧ Threshold n H := by
  obtain ⟨C,g⟩ := budgets
  obtain ⟨K,h⟩ := Route.threshold
  refine ⟨K+(2+C)*LinearSync.constant,?_⟩
  intro n p
  obtain ⟨l,b,f⟩ := LinearSync.seed p
  obtain ⟨d,t,c,r⟩ := g _ b
  refine ⟨_,?_,h l f r⟩
  rw [add_mul,mul_assoc,add_mul]
  have := Nat.le_mul_of_pos_right K p
  omega

theorem allocate (B k D : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n d : ℕ, 1 ≤ n → C*n ≤ d → D ≤ d ∧
      ∃ H, Threshold n H ∧ H+B*(H+reserve k+B) ≤ d := by
  obtain ⟨C,f⟩ := threshold_bound
  refine ⟨(1+B)*C+B*(reserve k+B)+D+1,by omega,?_⟩
  intro n d p l
  obtain ⟨H,h,q⟩ := f n p
  have w := Nat.le_mul_of_pos_right (B*(reserve k+B)) p
  have v := Nat.le_mul_of_pos_right D p
  have u := Nat.mul_le_mul_left (1+B) h
  rw [add_mul,add_mul,add_mul,one_mul,mul_assoc] at l
  have a : D ≤ d := by omega
  exact ⟨a,H,q,by linarith only [l,w,u,Nat.zero_le (D*n),Nat.zero_le n]⟩

theorem windows :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n d t : ℕ, 1 ≤ n → C*n ≤ d → early d ≤ t →
      ∀ z, ¬3 ∣ z → ∀ r < 2^n, Windows n d t z r := by
  obtain ⟨B,k,b⟩ := Route.block_exists
  obtain ⟨D,h⟩ := Filter.eventually_atTop.mp Route.margin
  obtain ⟨C,c,f⟩ := allocate B k D
  refine ⟨C,c,?_⟩
  intro n d t p l a z u r v
  obtain ⟨g,H,q,e⟩ := f n d p l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  refine Route.locate (h d g) u ?_
  obtain ⟨m,c,w,i⟩ := b.allocate e (le_refl (early d))
  have y := q (D := d-B*m) (T := early d-(k*m+reserve k)) (by omega) (by omega)
  exact Route.pack y (b.tree (Frontier.scale_unit u j) m) (by omega) (by omega) c v

end
end ConjectureLab.Collatz.LinearRoute
