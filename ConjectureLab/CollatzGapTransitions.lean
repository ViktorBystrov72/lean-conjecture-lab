module

public import ConjectureLab.CollatzGapRealize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three feasible transitions of the difference with unequal odd counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

variable {t a h g b z : ℕ}

theorem parity (h w : ℕ) : 3^h*w%2 = w%2 := by
  rw [Nat.mul_mod,Nat.pow_mod]
  simp

theorem step_even (r : z%2=0) :
    Path 1 0 z (z/2) ∧ 2*(z/2)=z := by
  exact ⟨by simp [Partners.Path,orbit,oddSteps,shortcut,r],by omega⟩

theorem step_odd (r : z%2=1) :
    Path 1 1 z ((3*z+1)/2) ∧ 2*((3*z+1)/2)=3*z+1 := by
  exact ⟨by simp [Partners.Path,orbit,oddSteps,shortcut,r],by omega⟩

theorem even_scale {w : ℕ} (r : w%2=0) (h : ℕ) :
    2*(3^h*(w/2))=3^h*w := by
  rw [mul_left_comm,(step_even r).2]

theorem odd_scale {w : ℕ} (r : w%2=1) (h : ℕ) :
    2*(3^h*((3*w+1)/2))=3*(3^h*w)+3^h := by
  rw [mul_left_comm,(step_odd r).2]
  ring

theorem Pair.halve (p : Pair t a h (2*g)) : Pair (t+1) a h g := by
  obtain ⟨x,z,w,q,l,f,k,e,r⟩ := p.choose 1 0
  have j := parity h w
  have u : w%2=0 := by omega
  obtain ⟨s,b⟩ := step_even (by omega : z%2=0)
  have := even_scale u h
  exact ⟨x,_,_,l,f.join s,k.join (step_even u).1,by omega⟩

theorem Pair.lead (p : Pair t a h g) (v : 3*g=2*b+1) :
    Pair (t+1) a (h+1) b := by
  obtain ⟨x,z,w,q,l,f,k,e,r⟩ := p.choose 1 1
  have j := parity h w
  have u : w%2=0 := by omega
  obtain ⟨s,c⟩ := step_odd (by omega : z%2=1)
  have := even_scale u h
  refine ⟨x,_,_,l,f.join s,k.join (step_even u).1,?_⟩
  rw [pow_succ',mul_assoc]
  omega

theorem Pair.both (p : Pair t a h g) (v : 2*b+1=3*g+3^h) :
    Pair (t+1) (a+1) h b := by
  obtain ⟨x,z,w,q,l,f,k,e,r⟩ := p.choose 1 1
  have j := parity h w
  have i := parity h 1
  rw [mul_one] at i
  have u : w%2=1 := by omega
  obtain ⟨s,c⟩ := step_odd (by omega : z%2=1)
  have := odd_scale u h
  refine ⟨x,(3*z+1)/2,_,l,?_,k.join (step_odd u).1,by omega⟩
  rw [show a+1+h = a+h+1 by omega]
  exact f.join s

theorem Pair.halves (r : ℕ) (p : Pair t a h (2^r*g)) : Pair (t+r) a h g := by
  induction r generalizing t with
  | zero => simpa using p
  | succ r ih =>
    rw [pow_succ',mul_assoc] at p
    rw [show t+(r+1)=t+1+r by omega]
    exact ih p.halve

end
end ConjectureLab.Collatz.LongGap
