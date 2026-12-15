module

public import ConjectureLab.CollatzSyncFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-step transport of a congruence during a wait at a positive level
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

open Fusion (delay aligned order_two mismatch)

def matched (P : Node) (h : ℕ) : Prop := 3^P.gap*P.x ≡ P.y [MOD 2^h]

def credit (P : Node) := Nat.findGreatest (matched P) (delay P.gap)

theorem credit_le (P : Node) : credit P ≤ delay P.gap := Nat.findGreatest_le _

theorem credit_ok (P : Node) : matched P (credit P) :=
  Nat.findGreatest_spec (Nat.zero_le _) (show matched P 0 by simp [matched,Nat.ModEq]; omega)

theorem credit_ge {P : Node} (l : n ≤ delay P.gap) (b : matched P n) :
    n ≤ credit P := Nat.le_findGreatest l b

theorem mod_delay (p : 0 < j) (l : n ≤ delay j) : 3^j ≡ 1 [MOD 2^n] := by
  obtain ⟨u,_,h⟩ := order_two p
  apply Nat.ModEq.of_dvd (pow_dvd_pow 2 l)
  rw [h,add_comm]
  exact Nat.ModEq.modulus_mul_add

theorem double (x : ℕ) : 2*shortcut x = 3^tick x*x + tick x := by
  rcases (show tick x = 0 ∨ tick x = 1 by unfold tick; omega) with e|e <;>
    rw [e] <;> norm_num [shortcut] <;> unfold tick at e <;> split <;> omega

theorem reverse_wait (g : tick x = tick y) (m : 3^j*shortcut x ≡ shortcut y [MOD 2^n])
    (d : 3^j*tick y ≡ tick y [MOD 2^(n+1)]) :
    3^j*x ≡ y [MOD 2^(n+1)] := by
  have l := m.mul_left' 2
  rw [← pow_succ',mul_left_comm 2,double,double,g,mul_add,mul_left_comm (3^j) (3^tick y)] at l
  exact (Nat.ModEq.add_right_cancel d l).cancel_left_of_coprime (Routing.pow32 _ _).symm

theorem match_back (g : tick x = tick y) (p : 0 < j) (l : n < delay j)
    (e : 3^j*shortcut x ≡ shortcut y [MOD 2^n]) :
    3^j*x ≡ y [MOD 2^(n+1)] :=
  reverse_wait g e (by simpa only [one_mul] using (mod_delay p l).mul_right (tick y))

theorem even_back (g : tick x = tick y) (h : tick x = 0)
    (e : 3^j*shortcut x ≡ shortcut y [MOD 2^n]) :
    3^j*x ≡ y [MOD 2^(n+1)] :=
  reverse_wait g e (by rw [← g,h,mul_zero])

end
end ConjectureLab.Collatz.Synchronization
