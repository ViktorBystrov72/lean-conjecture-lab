module

public import ConjectureLab.CollatzSparseCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Allow one suffix of binary deletions at closure

Start at a minimum on the true segment. Follow the final true steps,
delete low digits to return to the original input and then follow
the initial true steps. The number of deleted digits is bounded by
the size of the minimum and the length of the final true steps.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}
variable {K W g i j : ℕ}

theorem GroupBound.two_arcs (f : GroupBound l (2*d) W) (pd : 0 < d)
    (px : 0 < x) (py : 0 < y) (hi : y ≤ 2^m)
    (close : 2^r*x ≤ orbit shortcut s y)
    (a : Blocks l i x t) (b : Blocks l j y s)
    (no₁ : ¬Short l x t) (no₂ : ¬Short l y s) :
    (t+s+r)^d ≤ 2^(i+j) * (18*(m+W))^d := by
  have top : 2^r*x ≤ 2^(s+m) := by
    rw [pow_add]
    exact (close.trans (increase y s)).trans (Nat.mul_le_mul_left _ hi)
  have lt : r ≤ s+m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ px).trans top)
  have size := (Nat.le_mul_of_pos_left x (Nat.two_pow_pos r)).trans top
  have first := f.power_plus pd py hi b no₂
  have second := f.power_plus pd px size a no₁
  have e : t+s+r ≤ 2*(t+(s+m+W)) := by omega
  rw [add_assoc s m W, mul_pow 3] at second
  calc
    _ ≤ (2*(t+(s+m+W)))^d := Nat.pow_le_pow_left e d
    _ = 2^d*(t+(s+(m+W)))^d := by rw [mul_pow,add_assoc s]
    _ ≤ 2^d*(2^i*(3^d*(2^j*(3*(m+W))^d))) :=
      Nat.mul_le_mul_left _ (second.trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ first)))
    _ = _ := by rw [pow_add,mul_pow 3,mul_pow 18,show 18=2*3*3 by rfl,mul_pow,mul_pow]; ring

theorem GroupBound.closed (f : GroupBound l (2*d) W) (pd : 0 < d)
    (px : 0 < x) (le : s ≤ t) (low : orbit shortcut s x ≤ 2^m)
    (close : 2^r*x ≤ orbit shortcut t x)
    (e : Blocks l k x t) (av : ¬Short l x t) :
    (t+r)^d ≤ 2^(k+3) * (18*(m+W))^d := by
  obtain ⟨i,j,c,a,b⟩ := e.cut le
  have z : 2^r*x ≤ orbit shortcut (t-s) (orbit shortcut s x) := by
    rw [← shortcut_orbit_add,Nat.add_sub_of_le le]
    exact close
  have no₂ : ¬Short l (orbit shortcut s x) (t-s) := by
    intro h
    have p := h.prepend
    rw [Nat.add_sub_of_le le] at p
    exact av p
  have h := f.two_arcs pd px (shortcut_positive px s) low z a b
    (fun y => av (y.extend le)) no₂
  rw [Nat.add_sub_of_le le] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) c))

end
end Sparse
end ConjectureLab.Collatz
