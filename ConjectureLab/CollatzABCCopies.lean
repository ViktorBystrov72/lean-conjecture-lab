module

public import ConjectureLab.CollatzABCScale
public import ConjectureLab.CollatzStripAdjacent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An explicit bound on consecutive copies of a ternary prefix

Both shapes of a path of consecutive copies have a single unit
difference. Use the same radical estimate even for a path ending
before the first failure of the prefix test.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

open PrefixForest

theorem code_split {k : Code} (h : k.At z x) :
    ∃ w : ℕ, 0 < w ∧ 2^k.b*w = x+1 ∧ 3^k.count*w = 2^k.a*z+1 := by
  obtain ⟨w,e⟩ := h.divides
  have r := h
  unfold Code.At at r
  rw [e,mul_left_comm (2^k.b)] at r
  have b := Nat.eq_of_mul_eq_mul_left (show 0 < 3^k.count by positivity) r
  exact ⟨w,by by_contra! l; rw [Nat.eq_zero_of_le_zero l,mul_zero] at e; omega,b.symm,e.symm⟩

theorem RadicalBound.code (S : RadicalBound m L) {k : Code} (h : k.At z x)
    (pz : 0 < z) (e : k.e ≤ 1) :
    (2^k.time)^m ≤ (6*(x+1))^m * max (4*(x+1)^2) (L^m) := by
  obtain ⟨w,pw,init,eq⟩ := code_split h
  unfold Code.count at eq
  have a := S.spaced pw pz (show 0 < 1 by decide) init.le (Nat.le_refl k.b)
    (by omega : 2^k.a*z ≤ 3^(k.b+k.e)*w+1) eq.le
  have c : 3^k.e*(x+1)^2+1 ≤ 4*(x+1)^2 := by
    have g := Nat.mul_le_mul_right ((x+1)^2) (Nat.pow_le_pow_right (by decide : 0 < 3) e)
    rw [pow_one] at g
    have pos : 0 < (x+1)^2 := by positivity
    omega
  rw [mul_one] at a
  exact a.trans (Nat.mul_le_mul_left _ (max_le_max c le_rfl))

theorem RadicalBound.copies (S : RadicalBound m L) (px : 0 < x)
    (f : Copies p x t) :
    (2^t)^m ≤ (6*(x+1))^m * max (4*(x+1)^2) (L^m) := by
  obtain ⟨u,h,_⟩ := (prefix_iff px).mp (f 0 (Nat.zero_le _))
  have g := f.trail h
  obtain ⟨k,v,a,rfl⟩ := g.encode
  exact S.code a g.last.pos v.1

theorem LogInput.copies (S : LogInput) (pd : 0 < d) (px : 0 < x)
    (f : Copies p x t) (hi : threshold (3*d) (cutoff (3*d)) 6 4 ≤ x+1) :
    (2^t)^d ≤ (x+1)^(d+1) :=
  absorb ((S.bound (by omega : 3 ≤ 3*d)).copies px f) (Nat.succ_pos _) hi

end
end ABC
end ConjectureLab.Collatz
