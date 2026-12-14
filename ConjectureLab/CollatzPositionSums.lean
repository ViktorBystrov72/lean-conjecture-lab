module

public import ConjectureLab.CollatzTwoPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Ordered positions and positive integer paths

Append the last odd position k by multiplying the previous sum by
three and adding 2^k. A residue test on this sum is necessary and
sufficient for a path from a prescribed ternary class, even when
the endpoint is small.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

variable {t d a y v w k s b : ℕ}

/-- The affine offset arising from d distinct odd positions below t. -/
inductive Pattern : ℕ → ℕ → ℕ → Prop where
  | nil (t : ℕ) : Pattern t 0 0
  | snoc {k t d w : ℕ} (p : Pattern k d w) (l : k < t) :
      Pattern t (d+1) (3*w+2^k)

theorem Pattern.two {i j : ℕ} (l : i < j) (r : j < t) :
    Pattern t 2 (3*2^i+2^j) := by
  simpa only [mul_zero,zero_add] using (((Pattern.nil i).snoc l).snoc r)

theorem of_path (p : Path t d y v) :
    ∃ w, Pattern t d w ∧ 3^d*y+w = 2^t*v := by
  induction d generalizing t v with
  | zero =>
    have e := image_of_path p
    exact ⟨0,.nil _,by simpa [orbit] using e⟩
  | succ d ih =>
    obtain ⟨r,l,h,od⟩ := final_odd p.2
    obtain ⟨w,q,e⟩ := ih (t := r) (v := orbit shortcut r y) ⟨rfl,h⟩
    have a := image_of_path p
    have f := restore r y
    rw [h] at f
    rw [grow_add,f,grow_scale] at a
    change 2^r*grow _ = _ at a
    rw [grow_odd od] at a
    exact ⟨_,q.snoc l,by rw [pow_succ]; linarith only [e,a]⟩

/-- Remove the last odd input. No lower bound on v is required. -/
theorem peel (eq : 3*b+2^k ≡ 2^(k+(s+1))*v [MOD 3^(a+1)]) :
    ∃ z, Path (s+1) 1 z v ∧ b ≡ 2^k*z [MOD 3^a] ∧ 3*z+1 = 2^(s+1)*v := by
  rw [pow_add 2,mul_assoc] at eq
  have g := Nat.ModEq.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero a)) eq
  have h : 2^k*1 ≡ 2^k*(2^(s+1)*v) [MOD 3] := by
    rw [mul_one]
    exact (show 2^k ≡ 3*b+2^k [MOD 3] from (Nat.mul_add_mod _ _ _).symm).trans g
  have q := Nat.ModEq.cancel_left_of_coprime (Routing.pow32 1 k) h
  change 1 = (2^(s+1)*v)%3 at q
  let z := 2^(s+1)*v/3
  have r : 3*z+1 = 2^(s+1)*v := by unfold z; omega
  refine ⟨z,?_,?_,r⟩
  · rw [pow_succ',mul_assoc] at r
    have odd : z%2=1 := by omega
    have p : Path 1 1 z (2^s*v) := by simp [Path,orbit,shortcut,oddSteps,odd,r]
    simpa only [Nat.one_add,add_zero] using p.join (halves s v)
  · rw [← r,mul_add,mul_one,mul_left_comm (2^k) 3,pow_succ' 3] at eq
    exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (2^k)) eq)

theorem Pattern.realize (p : Pattern t d w)
    (e : 3^d*b+w ≡ 2^t*v [MOD 3^(a+d)]) :
    ∃ y, Path t d y v ∧ y ≡ b [MOD 3^a] ∧ 3^d*y+w = 2^t*v := by
  induction p generalizing v with
  | nil t =>
    simp only [pow_zero,one_mul,add_zero] at e
    exact ⟨_,halves t v,e.symm,by simp⟩
  | @snoc k t d w q l ih =>
    obtain ⟨s,rfl⟩ : ∃ s, t = k+(s+1) := ⟨t-k-1,by omega⟩
    rw [pow_succ' 3 d, mul_assoc,← add_assoc a,← add_assoc (3*_ ),← mul_add] at e
    obtain ⟨x,r,m,e₁⟩ := peel e
    obtain ⟨y,g,u,f⟩ := ih m
    refine ⟨y,g.join r,u,?_⟩
    rw [pow_succ,pow_add 2,mul_assoc _ _ v,← e₁]
    linarith only [f]


theorem path_iff :
    (∃ y, Path t d y v ∧ y ≡ b [MOD 3^a]) ↔
      ∃ w, Pattern t d w ∧ 3^d*b+w ≡ 2^t*v [MOD 3^(a+d)] := by
  constructor
  · rintro ⟨y,p,e⟩
    obtain ⟨w,q,f⟩ := of_path p
    refine ⟨w,q,?_⟩
    rw [← f,add_comm a,pow_add]
    exact (e.symm.mul_left' _).add_right _
  · rintro ⟨w,p,e⟩
    obtain ⟨y,q,f,_⟩ := p.realize e
    exact ⟨_,q,f⟩

end
end Positions
end ConjectureLab.Collatz
