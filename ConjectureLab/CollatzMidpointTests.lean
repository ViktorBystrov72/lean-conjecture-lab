module

public import ConjectureLab.CollatzMidpointBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite rows and an unbounded family at one fixed depth

Each row can be checked by two bounded existential tests.
For a repeating orbit the shortest odd count can be fixed
simultaneously for every multiple of a lap.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

theorem image_lower (x d : ℕ) : x ≤ orbit grow d x :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^d)).trans (grow_lower x d)

theorem row_bounded : Row n d t u ↔
    (∃ a ≤ orbit grow (u+d) n, orbit grow (u+d) n = 2^t*orbit grow d a) ∧
    (∃ b ≤ 2^t*orbit grow (u+d) n, orbit grow (u+(u+d)) b = 2^t*orbit grow (u+d) n) := by
  constructor
  · rintro ⟨⟨a,l⟩,⟨b,h⟩⟩
    refine ⟨⟨a,?_,l⟩,b,?_,h⟩
    · rw [l]
      exact (image_lower _ _).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    rw [← h]
    exact image_lower _ _
  rintro ⟨⟨a,_,l⟩,⟨b,_,h⟩⟩
  exact ⟨⟨a,l⟩,b,h⟩

theorem repeat_image (h : orbit grow (u+d) n = 2^t*orbit grow d n) (j : ℕ) :
    orbit grow (j*u+d) n = 2^(j*t)*orbit grow d n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,Nat.succ_mul,add_assoc,add_comm (j*u),grow_add,h,grow_scale,
      ← grow_add,add_comm d,ih,add_comm (j*t),pow_add,mul_assoc]

theorem repeat_row (h : orbit grow (u+d) n = 2^t*orbit grow d n) (j : ℕ) :
    Row n d (j*t) (j*u) := by
  have c := repeat_image h j
  refine ⟨⟨n,c⟩,n,?_⟩
  rw [add_comm (j*u) (j*u+d),grow_add,c,grow_scale,← grow_add,add_comm d,c]

theorem fixed_depth_iff (pn : 0 < n) :
    ¬InjectiveOrbit n ↔ ∃ d p q, 0 < p ∧ 0 < q ∧ ∀ j, Row n d (j*p) (j*q) := by
  constructor
  · intro r
    obtain ⟨p,q,a,b,d,e⟩ := (repetition pn).mp r
    rw [← grow_add,grow_scale] at e
    exact ⟨d,p,q,a,b,repeat_row e⟩
  rintro ⟨d,p,q,_,l,h⟩ inj
  obtain ⟨B,f⟩ := (escape_iff_bounded pn).mp inj
  have a := f _ _ (h (B+1)).matching
  have b := Nat.mul_le_mul_left (B+1) l
  omega

end
end Midpoints
end ConjectureLab.Collatz
