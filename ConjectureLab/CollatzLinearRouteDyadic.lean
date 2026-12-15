module

public import ConjectureLab.CollatzLinearRouteLocation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many synchronized intervals at every sufficiently large scale
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
variable {X Z C : ℕ}

theorem Inside.deadline (s : Inside X Z d t) (u : d ≤ 12*k+1)
    (v : X < 2^(5*k+8)*Z) : t+d ≤ 37*k+11 := by
  have h : 3^d ≤ 2^(20*k+2) := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 3) u).trans
    rw [pow_succ,pow_add,pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) k) (by decide)
  have q : 2^t*Z < 2^(25*k+11)*Z := by
    apply s.2.trans_le
    rw [show 25*k+11 = (20*k+2+(5*k+8))+1 by omega,pow_succ',pow_add,mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h v.le)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right q)
  omega

def Placed (X Z k n d t : ℕ) :=
  ∀ r < 2^n, ∃ S : Finset ℕ, 2^(k/14) ≤ S.card ∧ Census.Apart (2^n-1) S ∧
    ∀ x ∈ S, x%2^n=r ∧ ∀ i < 2^n, X < x+i ∧ x+i < 2*X ∧ Fusion.First t d (x+i) Z

theorem dyadic :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n k X Z : ℕ, 1 ≤ n → C*n ≤ k → ¬3 ∣ Z →
      2^(5*k+3)*Z ≤ X → X < 2^(5*k+8)*Z →
      ∃ d t, 12*k ≤ d ∧ d ≤ 12*k+1 ∧ t+d ≤ 37*k+11 ∧ Placed X Z k n d t := by
  obtain ⟨C,p,h⟩ := windows
  refine ⟨C,p,?_⟩
  intro n k X Z a b u l v
  have z : 0 < Z := by omega
  have g : Z ≤ X := (Nat.le_mul_of_pos_left _ (by positivity)).trans l
  obtain ⟨d,t,f,e,s⟩ := center z g (12*k)
  have m := space f e l
  refine ⟨d,t,f,e,s.deadline e v,?_⟩
  intro r hr
  obtain ⟨S,c,w,q⟩ := h n d t a (by omega) (s.enough z m) Z u r hr
  refine ⟨S,(Nat.pow_le_pow_right (by decide) (by omega : k/14 ≤ d/165)).trans c,w,?_⟩
  intro x hx
  obtain ⟨g,y⟩ := q x hx
  refine ⟨g,fun i hi => ?_⟩
  have o := s.location z m (y i hi).1
  exact ⟨o.1,o.2,(y i hi).2⟩

end
end ConjectureLab.Collatz.LinearRoute
