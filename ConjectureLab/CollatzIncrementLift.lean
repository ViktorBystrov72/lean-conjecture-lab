module

public import ConjectureLab.CollatzIncrementCheck
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common inverse scale for all odd representatives
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

/-- An inverse up to synchronization. At a multiple of three the first
image differs from 16y, but the second one agrees with 16 F(y). -/
def back (y : ℕ) : ℕ :=
  if y%3=0 then 16*(y/3)+1
  else if y%3=1 then 4*(4*(y/3)+1) else 8*(2*(y/3)+1)

theorem back_bound (y : ℕ) :
    3*back y ≤ 16*y+3 ∧ (¬3 ∣ y → 3*back y < 16*y) := by
  unfold back
  split_ifs <;> omega

theorem back_step (o : ¬2 ∣ y) :
    orbit grow 2 (back y) = 2^4*grow y := by
  have four (z : ℕ) : grow (4*z) = 4*grow z := grow_scale 1 2 z
  have eight (z : ℕ) : grow (8*z) = 8*grow z := grow_scale 1 3 z
  have wide (z : ℕ) : grow (16*z) = 16*grow z := grow_scale 1 4 z
  change grow (grow (back y)) = 16*grow y
  unfold back
  split
  · rw [grow_odd (n:=16*(y/3)+1) (by omega), show 3*(16*(y/3)+1)+1 = 4*(4*y+1) by omega,
      four,grow_odd (by omega),grow_odd (by omega)]
    omega
  split
  · rw [four,grow_odd (n:=4*(y/3)+1) (by omega),
      show 4*(3*(4*(y/3)+1)+1) = 16*y by omega,wide]
  rw [eight,grow_odd (n:=2*(y/3)+1) (by omega),
    show 8*(3*(2*(y/3)+1)+1) = 16*y by omega,wide]

theorem back_image (o : ¬2 ∣ y) (h : 0 < d) :
    orbit grow (d+1) (back y) = 2^4 * orbit grow d y := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [show i+1+1=2+i by omega,grow_add,back_step o,grow_scale]
  rfl

theorem short_first (h : Live d x) : ¬8 ∣ grow x := by
  have o := h.2.1
  rw [grow_odd (by omega)]
  intro e
  have g : orbit grow 1 (2^2*(2*(x/8)+1)) = 2^0 * orbit grow 1 x := by
    rw [grow_scale]
    change 4 * grow (2*(x/8)+1) = 1 * grow x
    rw [grow_odd (by omega),grow_odd (by omega)]
    omega
  exact h.2.2 (((drop_iff h.pos).mpr ⟨_,_,by norm_num; omega,g⟩).later h.pos (by omega))

end
end ConjectureLab.Collatz.Increments
