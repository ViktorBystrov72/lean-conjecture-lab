module

public import ConjectureLab.CollatzTernaryLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two movable positions and their first two moments

After fixing the linear term, moving the two arguments by +6j and
−9j preserves that term. The change in the quadratic term, divided
by nine, is a permutation of the ternary residues if the initial
arguments are distinct modulo three.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

variable {M c h u v i j y : ℕ}

def first (u v : ℕ) := 3*u+2*v
def second (u v : ℕ) := 3*u^2+2*v^2

/-- Choose unequal residues modulo three without losing control of
the linear term. -/
theorem seed (h z : ℕ) :
    ∃ u v, v < 3^(h+1) ∧ v ≤ u ∧ u ≤ 3^(h+1)+1 ∧ ¬3 ∣ u-v ∧
      2*first u v ≡ z [MOD 3^(h+1)] := by
  let M := 3^(h+1)
  let u := if 3 ∣ z then M+1 else M
  have b : M ≤ u ∧ u ≤ M+1 := by unfold u; split <;> omega
  obtain ⟨v,p,e⟩ := Routing.mod_solve (h+1) 4 (6*u) (Routing.pow32 _ 2) z
  have d : 3 ∣ M := dvd_pow_self _ (by omega)
  have q := e.dvd_iff d
  change v < M at p
  refine ⟨u,v,p,by omega,b.2,?_,?_⟩
  · by_cases bad : 3 ∣ z
    · have := q.mpr bad
      have hu : u = M+1 := ite_eq_left bad
      omega
    · have := mt q.mp bad
      have hu : u = M := ite_eq_right bad
      omega
  · rw [show 2*first u v = 6*u+4*v by unfold first; ring]
    exact e

/-- The small index i controls the first two digits, while j fills
all the remaining digits by a quadratic permutation. -/
theorem fill (h X Y a b : ℕ) (pa : ¬3 ∣ a) (pb : 3 ∣ b) :
    ∃ i < 9, ∃ j < 3^h, X+4*(18+i)+9*(a*j+b*j^2) ≡ Y [MOD 3^h] := by
  obtain ⟨i,l,e⟩ := Routing.mod_solve 2 4 (X+4*18) (Routing.pow32 2 2) Y
  obtain ⟨t,_,q⟩ := shift e h
  obtain ⟨j,r,g⟩ := quadratic h pa pb t
  refine ⟨i,l,j,r,?_⟩
  rw [mul_add,← add_assoc]
  exact ((g.mul_left 9).add_left _).trans (Nat.ModEq.of_mul_left 9 q)

/-- The simultaneous shifts increase the linear term by a known
multiple of the modulus. -/
theorem first_shift (e : y+9*j = v+M*(18+i)) (u : ℕ) :
    first (u+6*j) y = first u v + M*(2*(18+i)) := by
  unfold first
  linarith only [e]

theorem second_shift (e : y+9*j = v+M*(18+i)) (le : v ≤ u) :
    second (u+6*j) y ≡ second u v+36*(u-v)*j+270*j^2 [MOD M] := by
  have eq : y+9*j ≡ v [MOD M] := by
    rw [e]
    exact Nat.add_mul_mod_self_left _ _ _
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (36*v*j))
  calc
    _ ≡ second (u+6*j) y + 36*(y+9*j)*j [MOD M] :=
      ((eq.symm.mul_left 36).mul_right j).add_left _
    _ = second u (y+9*j)+36*u*j+270*j^2 := by unfold second; ring
    _ ≡ second u v+36*u*j+270*j^2 [MOD M] :=
      (((((eq.pow 2).mul_left 2).add_left _).add_right _).add_right _)
    _ = _ := by
      conv_lhs => rw [show 36*u*j=36*(u-v+v)*j by rw [Nat.sub_add_cancel le]]
      ring


/-- The shifts can be made with nonnegative, ordered arguments, both
strictly below 27 times the modulus. -/
theorem move (hc : ¬3 ∣ c) (u0 : u ≤ 3^h+1) (v0 : v < 3^h)
    (le : v ≤ u) (p : ¬3 ∣ u-v) (t : ℕ) :
    ∃ x y m, x ≤ y ∧ y < 27*3^h ∧
      first x y = first u v+3^h*m ∧
      2*m+c*second x y ≡ t [MOD 3^h] := by
  have a : ¬3 ∣ 4*c*(u-v) := by
    intro g
    rcases Nat.prime_three.dvd_mul.mp g with l | l
    · omega
    exact p l
  obtain ⟨i,lt,j,lo,b⟩ := fill h (c*second u v) t _ (30*c) a (by omega)
  have low := Nat.mul_le_mul_left (3^h) (show 18 ≤ 18+i by omega)
  have hi := Nat.mul_le_mul_left (3^h) (show 18+i ≤ 26 by omega)
  obtain ⟨y,e⟩ : ∃ y, y+9*j=v+3^h*(18+i) :=
    ⟨v+3^h*(18+i)-9*j,by omega⟩
  refine ⟨u+6*j,y,2*(18+i),by omega,by omega,first_shift e u,?_⟩
  apply (((second_shift e le).mul_left c).add_left (2*(2*(18+i)))).trans
  convert b using 1
  ring

end
end Positions
end ConjectureLab.Collatz
