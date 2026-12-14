module

public import ConjectureLab.CollatzLeftWrap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Order of the left endpoints

Left endpoints of different boundary cells cannot agree at any
ternary scales. Order is preserved when the left rule is applied
to both cells. This also compares cycles of different lengths.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

theorem start_separated (l : Leaf A x) (r : Leaf A z) (h : Region A)
    (eq : 3^i*x=3^j*z) : i=j ∧ x=z := by
  have one {x z i j : ℕ} (l : Leaf A x) (r : Leaf A z)
      (eq : 3^i*x=3^j*z) (lt : j < i) : False := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [pow_add,mul_assoc] at eq
    have e := Nat.mul_left_cancel (by positivity) eq
    apply r.excludes h (show 0 < d by omega)
    rw [← e,mul_comm,Nat.mul_div_cancel _ (by positivity)]
    exact l.1
  have e := le_antisymm (le_of_not_gt (one l r eq)) (le_of_not_gt (one r l eq.symm))
  subst j
  exact ⟨rfl,Nat.mul_left_cancel (by positivity) eq⟩

theorem starts_order (h : Region A) (l : Leaf A x) (r : Leaf A z)
    (lt : 3^i*x < 3^j*(z+1)) : 3^i*x ≤ 3^j*z := by
  by_contra! gt
  have eq := le_antisymm (r.round h l.1 lt)
    (l.round h r.1 (gt.trans_le (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  obtain ⟨rfl,rfl⟩ := l.separated r h eq
  exact lt_irrefl _ gt

theorem left_step (h : Region A) (f : Lower A x a y) (g : Lower A z b w)
    (le : 3^i*x ≤ 3^j*z) : 3^(i+b)*y ≤ 3^(j+a)*w := by
  apply starts_order h f.dst g.dst
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  calc
    _ = 3^(i+b)*(2*y) := by ring
    _ ≤ 3^(i+b)*(3^a*x) := Nat.mul_le_mul_left _ f.bounds.1
    _ = 3^(a+b)*(3^i*x) := by rw [pow_add,pow_add]; ring
    _ ≤ 3^(a+b)*(3^j*z) := Nat.mul_le_mul_left _ le
    _ = 3^(j+a)*(3^b*z) := by rw [pow_add,pow_add]; ring
    _ < 3^(j+a)*(2*(w+1)) := Nat.mul_lt_mul_of_pos_left g.bounds.2 (by positivity)
    _ = _ := by ring

def origin (Z : ℕ → ℕ) (q x : ℕ) := height Z q (x-1)

theorem LowerCycle.advance (c : LowerCycle A Z B q) (h : Region A)
    (f : Lower A x a y) :
    origin Z q y + levels B q ≤ origin Z q x + q*a := by
  have one (i : ℕ) (hi : i ∈ range q) :
      rankAt (offset Z q) (y-1) (Z (i+1)) + B i ≤ rankAt (offset Z q) (x-1) (Z i) + a := by
    have e := (rank_le (H := offset Z q) (x := x-1) (c.positive h i)).mp le_rfl
    rw [rank_add_le (c.positive h _) (c.next_below (mem_range.mp hi)),
      Nat.sub_add_cancel (h.positive f.dst.1)]
    rw [Nat.sub_add_cancel (h.positive f.src.1)] at e
    exact left_step h f (c.edge i) e
  have eq := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,
    c.sum_next (fun w => rankAt (offset Z q) (y-1) w)] at eq
  exact eq

theorem LowerCycle.along (c : LowerCycle A Z B q) (h : Region A)
    (walk : ∀ i, Lower A (X i) (F i) (X (i+1))) (t : ℕ) :
    origin Z q (X t) + t*levels B q ≤ origin Z q (X 0) + q*levels F t := by
  induction t with
  | zero => simp [levels]
  | succ t ih =>
    have e := c.advance h (walk t)
    rw [levels_next,Nat.succ_mul,Nat.mul_add]
    omega

theorem LowerCycle.common (c : LowerCycle A Z B q) (h : Region A) (r : LowerCycle A X F p) :
    p*levels B q = q*levels F p := by
  have f := c.along h r.edge p
  have g := r.along h c.edge q
  rw [r.loop] at f
  rw [c.loop] at g
  omega

end
end CutPairs
end ConjectureLab.Collatz
