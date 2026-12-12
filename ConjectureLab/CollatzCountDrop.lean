module

public import ConjectureLab.CollatzCountHalvings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lowering the count gap even when the affine branches agree

When the scaled intercepts agree for too many binary digits,
start both branches on odd inputs. The difference of the two
added constants is 3^(g+1)-1. This breaks the agreement at a
digit determined by the count gap alone.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Fusion
open Finset

noncomputable section

open Partners Savings

variable {a g x y R h z : ℕ}

private theorem twice (o : x%2=1) : 2*shortcut x=3*x+1 := by
  simp [shortcut,o]
  omega

theorem Close.room (b : Close (g+1) x y R) (big : 5*3^g ≤ R) :
    Room g x y R := by
  obtain ⟨l,r⟩ := b
  unfold Room
  omega

theorem Close.odd (b : Close (g+1) x y R) (big : 5*3^g ≤ R)
    (p : x%2=1) (q : y%2=1) : Room g (shortcut x) (shortcut y) R := by
  have l := congrArg (fun i => 3^(g+1)*i) (twice p)
  have f : 1 ≤ 3^g := Nat.pow_pos (by decide)
  have h : 3^(g+1)=3*3^g := pow_succ' _ _
  unfold Room
  constructor <;> linarith only [b.1,b.2,big,l,twice q,h,f]

theorem break_match (p : x%2=1) (q : y%2=1)
    (m : 3^(g+1)*x ≡ y [MOD 2^(delay (g+1)+1)]) :
    ¬3^(g+1)*shortcut x ≡ shortcut y [MOD 2^delay (g+1)] := by
  intro e
  have f := e.mul_left' 2
  rw [← pow_succ',mul_left_comm 2 (3^(g+1)),twice p,twice q,
    mul_add,mul_one,mul_left_comm (3^(g+1)) 3] at f
  exact mismatch (Nat.succ_pos g) (Nat.ModEq.add_left_cancel (m.mul_left 3) f)

/-- One more odd input on the branch with fewer accumulated odds,
at most one on the other. The same difference bound survives. -/
theorem drop_one (a : ℕ) (b : Close (g+1) x y R) (big : 5*3^g ≤ R) :
    ∃ z t i u v, t ≤ delay (g+1)+1 ∧ i ≤ 1 ∧
      Path t (i+1) (3^a*z+x) u ∧ Path t i (3^(a+(g+1))*z+y) v ∧ Close g u v R := by
  by_cases diff : 3^(g+1)*x ≡ y [MOD 2^(delay (g+1)+1)]
  · obtain ⟨z,p⟩ := select a x 1 1
    let X := 3^a*z+x
    let Y := 3^(a+(g+1))*z+y
    change X%2=1 at p
    have eq : 3^(g+1)*X ≡ Y [MOD 2^(delay (g+1)+1)] :=
      (aligned _ _ _ _ _ _).mpr diff
    have q : Y%2=1 := by
      have f := eq.dvd_iff (dvd_pow_self 2 (by omega))
      have o : ¬2 ∣ 3^(g+1)*X := by
        intro h
        rcases Nat.prime_two.dvd_mul.mp h with u | u
        · have := Nat.prime_two.dvd_of_dvd_pow u
          omega
        · omega
      omega
    have s := (b.shift a z).odd big p q
    obtain ⟨m,t,u,v,l,f,h,c⟩ := cut (a+1) s (break_match p q eq)
    have X₁ : Path 1 1 (3^a*z+x) (shortcut X) := by
      change Path 1 1 X _
      simp [Path,orbit,oddSteps,p]
    have Y₁ : Path 1 1 (3^(a+(g+1))*z+y) (shortcut Y) := by
      change Path 1 1 Y _
      simp [Path,orbit,oddSteps,q]
    rw [show a+1+(g+1)=a+(g+1)+1 by omega] at h
    exact ⟨2^1*m+z,1+t,1,u,v,by omega,le_rfl,
      (shift X₁ m).join f,(shift Y₁ m).join h,c⟩
  · obtain ⟨z,t,u,v,l,f,h,c⟩ := cut a (b.room big) diff
    exact ⟨_,_,0,_,_,l,by decide,f,h,c⟩

/-- The time bound depends on the count gap and the size of the
scaled intercept difference. The common factor 3^a is unrestricted. -/
theorem fuse {L : ℕ} (a : ℕ) (b : Close g x y R)
    (big : 2*3^g ≤ R) (small : R < 2^L) :
    Fuse a (a+g) x y (cost g+3*L) := by
  induction g generalizing a x y with
  | zero =>
    simp only [Close,pow_zero,one_mul] at b
    simpa only [add_zero,cost,zero_add] using equal_count a b.1 b.2 small
  | succ g ih =>
    rw [pow_succ] at big
    obtain ⟨z,t,i,u,v,lt,_,f,h,c⟩ := drop_one a b (by omega)
    have b' := ih (a+(i+1)) c (by omega)
    rw [show a+(i+1)+g=a+(g+1)+i by omega] at b'
    exact (Fuse.pull f h b').later (by rw [cost]; omega)

end
end Fusion
end ConjectureLab.Collatz
