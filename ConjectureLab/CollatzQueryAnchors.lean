module

public import ConjectureLab.CollatzQueryEncoding

/-!
# A separate interval for every positive input

A ternary digit encodes the branch of the injection. The shared low
bits of the interval protect that digit, even when comparing an
interior point of one interval with an interior point of another.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Partners Frontier

variable {s a k L x y z w i j : ℕ}

def Anchor (s a k x z : ℕ) := z ∈ cylinder s 1 a (code x) k 1 (target x)

theorem anchor_exists (l : a < 2^s) (p : 0 < x) :
    ∃ z, Anchor s a (period (oddSteps s a+1)) x z := by
  have h := unique_at_period l (target_spec p).2.2.1 1 (code x)
  exact card_pos.mp (h.symm ▸ Nat.one_pos)

theorem anchor_code (l : a < 2^s) (r : Fusion.Run s a L)
    (f : Anchor s a k x z) (h : i ≤ L) : (z+i)/2^s%3 = code x := by
  obtain ⟨e,t,_⟩ := (cylinder_mem l).mp f
  have u : z ≡ a [MOD 2^s] := e.trans (Nat.mod_eq_of_lt l).symm
  rw [(r.congr u).quotient h le_rfl]
  exact t.trans (Nat.mod_eq_of_lt (code_lt _))

theorem anchor_apart (l : a < 2^s) (r : Fusion.Run s a L)
    (f : Anchor s a k x z) (g : Anchor s a k y w)
    (hi : i ≤ L) (hj : j ≤ L) (e : z+i = w+j) : x=y := by
  apply decode
  · rw [← (cylinder_run l r f hi).1,e,(cylinder_run l r g hj).1]
  rw [← anchor_code l r f hi,e,anchor_code l r g hj]

theorem anchor_lower (l : a < 2^s) (p : 0 < x)
    (f : Anchor s a k x z) (v : 3^oddSteps s a ≤ 2^k) : 2^s*x ≤ z := by
  by_contra! h
  have u := shortcut_block_lt h
  obtain ⟨e,_,t⟩ := (cylinder_mem l).mp f
  have eq : z = 2^s*(z/2^s)+a := by rw [← e,Nat.div_add_mod]
  conv at u =>
    lhs
    rw [eq,orbit_shortcut_affine]
  have b : oddSteps s z = oddSteps s a := by
    conv_lhs => rw [eq,oddSteps_affine]
  rw [b] at u
  have g := shortcut_block_lt (u.trans_le (Nat.mul_le_mul_right x v))
  rw [t.1,t.2,pow_one] at g
  have := (target_spec p).1
  omega

theorem anchor_copy (l : a < 2^s) (r : Fusion.Run s a L) (p : 0 < x)
    (f : Anchor s a k x z) (h : i ≤ L) :
    z+i ≤ 2^(s+k)*5*x ∧ Translation x (z+i) (s+k+2) (oddSteps s a+1) := by
  obtain ⟨u,v,_,c⟩ := target_spec p
  have g := cylinder_run l r f h
  refine ⟨(Savings.time_bound g).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ v),?_⟩
  have e := c.trans (path_translation (by omega) g)
  rwa [add_comm 2,zero_add] at e

theorem anchor_room (p : ℕ) : 3^p ≤ 2^period (p+1) := by
  have e : p ≤ 3^(p+1) := (Nat.lt_two_pow_self (n:=p+1)).le.trans'
    (Nat.le_succ p) |>.trans (Nat.pow_le_pow_left (by decide) _)
  calc
    3^p ≤ (2^2)^p := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*p) := (pow_mul _ _ _).symm
    _ ≤ 2^period (p+1) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 e)

end ConjectureLab.Collatz.Census
