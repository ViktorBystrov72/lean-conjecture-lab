module

public import ConjectureLab.CollatzSpectrumNonpower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit synchronization budget from a known visit
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem force (pn : 0 < n) (e : orbit grow a n = 2^s) (f : Same (orbit grow j n) w)
    (cap : 10^(l+1)*(4^a*w) < 12^(l+1)*2^(s+2*j)) :
    Power (orbit grow l w) := by
  by_contra h
  have g := f.iterate (l+1)
  rw [← grow_add] at g
  have b := power_floor pn e g
  rw [show s+2*(j+(l+1)) = (s+2*j)+2*(l+1) by omega,pow_add,pow_mul,
    show (2:ℕ)^2=4 by rfl] at b
  have m := nonpower (f.pos (positive pn _)) h
  rw [show (12:ℕ)=3*4 by rfl,mul_pow] at cap
  linarith only [cap,Nat.mul_le_mul_left (3^(l+1)) b,Nat.mul_le_mul_left (4^a) m]

def Budget (a s B l : ℕ) : Prop :=
  a ≤ l ∧ 10^(l+1)*(4^a*B) ≤ 12^(l+1)*2^s

theorem Budget.finish (b : Budget a s B l) (pn : 0 < n) (e : orbit grow a n = 2^s)
    (f : Same (orbit grow j n) w) (lt : w < B*3^j) :
    orbit grow l (orbit grow j n) = orbit grow l w := by
  have h : Power (orbit grow l (orbit grow j n)) := by
    obtain ⟨r,g⟩ := Nat.exists_eq_add_of_le b.1
    rw [g,grow_add,power_at e]
    exact Power.later ⟨_,rfl⟩ _
  refine h.same (force pn e f ?_) (f.iterate _)
  rw [pow_add 2,pow_mul 2,show (2:ℕ)^2=4 by rfl]
  calc
    _ < 10^(l+1)*(4^a*(B*3^j)) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left lt (by positivity)) (by positivity)
    _ = 10^(l+1)*(4^a*B)*3^j := by ring
    _ ≤ 12^(l+1)*2^s*4^j := Nat.mul_le_mul b.2 (Nat.pow_le_pow_left (by decide) _)
    _ = _ := mul_assoc _ _ _

theorem Budget.row_iff (b : Budget a s B l) (pn : 0 < n) (e : orbit grow a n = 2^s) :
    w ∈ row n B j ↔ w < B*3^j ∧
      orbit grow l (orbit grow j n) = orbit grow l w ∧ (0 < j → ¬3 ∣ w) := by
  rw [mem_row]
  exact ⟨fun ⟨lt,f,u⟩ => ⟨lt,b.finish pn e f lt,u⟩,
    fun ⟨lt,f,u⟩ => ⟨lt,⟨l,f⟩,u⟩⟩

end
end ConjectureLab.Collatz.Spectrum
