module

public import ConjectureLab.CollatzMidpointRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Read three integer equalities as simultaneous shortcut paths

End the paths at the same odd target by taking the first odd
state after the prescribed number of odd inputs. Even endpoints
can also be used to certify a row in the reverse direction.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

theorem pos_of_image (h : 0 < orbit grow d n) : 0 < n := by
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,zero_image] at h
  exact h.false

theorem left_pos (pn : 0 < n) (eq : orbit grow (u+d) n = 2^t*orbit grow d a) :
    0 < a :=
  pos_of_image (Nat.pos_of_mul_pos_left
    (eq ▸ positive pn (u+d) : 0 < 2^t*orbit grow d a))

theorem right_pos (pn : 0 < n) (eq : orbit grow (u+d) b = 2^t*orbit grow d n) :
    0 < b :=
  pos_of_image (eq.symm ▸ Nat.mul_pos (Nat.two_pow_pos t) (positive pn d) :
    0 < orbit grow (u+d) b)

theorem Row.paths (h : Row n d t u) (pn : 0 < n) :
    ∃ a b i y, 0 < a ∧ 0 < b ∧ ¬2 ∣ y ∧
      Path i d a y ∧ Path (t+i) (u+d) n y ∧ Path (t+(t+i)) (u+(u+d)) b y := by
  obtain ⟨⟨a,l⟩,⟨b,r⟩⟩ := h
  have pa := left_pos pn l
  have pb := right_pos pn r
  obtain ⟨i,y,e,odd⟩ := read_exists pa d
  rw [e,← mul_assoc,← pow_add] at l
  rw [l,← mul_assoc,← pow_add] at r
  exact ⟨a,b,i,y,pa,pb,odd,path_to_odd pa e odd,path_to_odd pn l odd,path_to_odd pb r odd⟩

theorem of_paths (l : Path i d a y) (c : Path (t+i) (u+d) n y)
    (r : Path (t+(t+i)) (u+(u+d)) b y) : Row n d t u := by
  refine ⟨⟨a,?_⟩,b,?_⟩
  · rw [image_of_path l,image_of_path c,pow_add,mul_assoc]
  rw [image_of_path r,image_of_path c,pow_add 2 t,mul_assoc]

theorem Match.paths (h : Match n t u) (pn : 0 < n) :
    ∃ a b d i y, 0 < a ∧ 0 < b ∧ ¬2 ∣ y ∧
      Path i d a y ∧ Path (t+i) (u+d) n y ∧ Path (t+(t+i)) (u+(u+d)) b y := by
  obtain ⟨d,f⟩ := match_iff.mp h
  obtain ⟨a,b,i,y,g⟩ := f.paths pn
  exact ⟨a,b,d,i,y,g⟩

end
end Midpoints
end ConjectureLab.Collatz
