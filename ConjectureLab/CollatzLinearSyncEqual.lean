module

public import ConjectureLab.CollatzLinearSyncSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Merging two rows whose odd counts agree
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {S : Finset Row} {P Q R : Row} {ξ : ℝ}

theorem fuse_word (f : Fusion.Fuse a a x y t) :
    ∃ z < 2^t, branch t z (a,x)=branch t z (a,y) := by
  obtain ⟨z,s,l,h,k⟩ := f
  have g : Meet s (3^a*z+x) (3^a*z+y) := ⟨h,Nat.add_left_cancel k⟩
  have v := g.advance (t-s)
  rw [Nat.add_sub_of_le l] at v
  have e (i : ℕ) : 3^a*z+i=2^t*(3^a*(z/2^t))+(3^a*(z%2^t)+i) := by
    calc _ = 3^a*(2^t*(z/2^t)+z%2^t)+i := by rw [Nat.div_add_mod]
         _ = _ := by ring
  rw [e x,e y,Fusion.lift_meet] at v
  exact ⟨z%2^t,Nat.mod_lt z (Nat.two_pow_pos _),by simp only [branch,label,v.1,v.2]⟩

theorem fuse_tie (f : Valid S ξ) (h : total S ξ ≤ (n:ℝ)^2) (e : n < 2^J)
    (p : P ∈ S) (q : Q ∈ S) (l : P.1 = Q.1) :
    ∃ z < 2^(12*J), branch (12*J) z P = branch (12*J) z Q := by
  have a := nearby f h p q l
  have b := nearby f h q p l.symm
  have r : n^4 < 2^(4*J) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_lt_pow_left e (by decide)
  have d := fuse_word (Fusion.equal_count P.1 a b r)
  rw [show 3*(4*J)=12*J by omega] at d
  rw [show (P.1,Q.2) = Q from Prod.ext l rfl] at d
  exact d

theorem tie (h : Top S R) (e : ¬Unique S R) : ∃ P ∈ S.erase R, P.1=R.1 := by
  unfold Unique at e
  push Not at e
  obtain ⟨P,p,k⟩ := e
  exact ⟨P,p,(h.2 P (mem_of_mem_erase p)).antisymm k⟩

theorem omit_top (p : P ∈ S.erase R) (e : branch t z P = branch t z R) :
    act S t z ⊆ act (S.erase R) t z := by
  intro A h
  obtain ⟨Q,q,rfl⟩ := mem_image.mp h
  rcases eq_or_ne Q R with rfl|k
  · rw [← e]
    exact act_mem p _ _
  exact act_mem (mem_erase.mpr ⟨k,q⟩) _ _

end
end ConjectureLab.Collatz.LinearSync
