module

public import ConjectureLab.CollatzLinearSyncAppend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A polylogarithmic overhead for simultaneous first arrivals
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

open Route (readout readout_min Block reserve early Windows Threshold)

theorem allocation (B k D : ℕ) :
    ∃ C J : ℕ, ∀ n d : ℕ, 1 ≤ n → C*n*readout n^J ≤ d → D ≤ d ∧
      ∃ H, Threshold n H ∧ H+B*(H+reserve k+B) ≤ d := by
  obtain ⟨C,J,f⟩ := overhead (1+B)
  refine ⟨C+B*(reserve k+B)+D,J,?_⟩
  intro n d p l
  obtain ⟨H,h,q⟩ := f n p
  have g : 0 < readout n^J := Nat.pow_pos (by have := readout_min n; omega)
  have u (a : ℕ) : a ≤ a*n*readout n^J :=
    (Nat.le_mul_of_pos_right a p).trans (Nat.le_mul_of_pos_right _ g)
  have w := u (B*(reserve k+B))
  have v := u D
  constructor
  · exact v.trans (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n
      (Nat.le_add_left D (C+B*(reserve k+B))))) l)
  exact ⟨H,q,by linarith only [l,h,w,v,Nat.zero_le D]⟩

theorem windows :
    ∃ C J : ℕ, ∀ n d t : ℕ, 1 ≤ n → C*n*readout n^J ≤ d → early d ≤ t →
      ∀ z, ¬3 ∣ z → ∀ r < 2^n, Windows n d t z r := by
  obtain ⟨B,k,b⟩ := Route.block_exists
  obtain ⟨D,h⟩ := Filter.eventually_atTop.mp Route.margin
  obtain ⟨C,J,f⟩ := allocation B k D
  refine ⟨C,J,?_⟩
  intro n d t p l a z u r v
  obtain ⟨g,H,q,e⟩ := f n d p l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  refine Route.locate (h d g) u ?_
  obtain ⟨m,c,w,i⟩ := b.allocate e (le_refl (early d))
  have y := q (D := d-B*m) (T := early d-(k*m+reserve k)) (by omega) (by omega)
  exact Route.pack y (b.tree (Frontier.scale_unit u j) m) (by omega) (by omega) c v

end
end ConjectureLab.Collatz.LinearSync
