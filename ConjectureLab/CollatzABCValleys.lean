module

public import ConjectureLab.CollatzABCHills
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Enter odd runs on a genuine shortcut segment

Count the even-to-odd edges, including the edge ending at the last
vertex. Each new odd run then costs one edge, except possibly the
first. Both initial halvings and partial final runs are allowed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

def valleys : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => valleys t (shortcut x) +
      if x%2 = 0 ∧ shortcut x%2 ≠ 0 then 1 else 0

theorem valleys_add (s t x : ℕ) :
    valleys (s+t) x = valleys s x+valleys t (orbit shortcut s x) := by
  induction s generalizing x with
  | zero => simp [valleys,orbit]
  | succ s ih =>
    rw [Nat.succ_add,valleys,valleys,orbit,ih]
    omega

theorem Runs.odd (f : Runs (shortcut x) a b 0 y) (o : x%2 ≠ 0) :
    Runs x (a+1) b 0 y := by
  refine ⟨by omega,?_,f.peak,f.last⟩
  apply ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
  have eq : 3*(x+1) = 2*(shortcut x+1) := by simp only [shortcut,ite_eq_right o]; omega
  rw [eq,pow_succ']
  exact Nat.mul_dvd_mul_left _ f.first

theorem Runs.even (f : Runs (shortcut x) 0 b 0 y) (e : x%2 = 0) (px : 0 < x) :
    Runs x 0 (b+1) 0 y := by
  refine ⟨px,by simp,?_,f.last⟩
  have eq : x = 2*shortcut x := by simp only [shortcut,ite_eq_left e]; omega
  rw [orbit,pow_succ',mul_assoc,← f.peak]
  exact eq

theorem empty (px : 0 < x) : Runs x 0 0 0 x :=
  ⟨px,by simp,by simp [orbit],by simp⟩

theorem cover (px : 0 < x) (t : ℕ) :
    ∃ a b y k u, Runs x a b 0 y ∧ Hills k y u ∧ oddSteps t x = a+u ∧
      k ≤ valleys t x ∧ (x%2 = 0 → a = 0) := by
  induction t generalizing x with
  | zero => exact ⟨0,0,x,0,0,empty px,Hills.nil _,rfl,le_rfl,fun _ => rfl⟩
  | succ t ih =>
    have pos : 0 < shortcut x := shortcut_positive px 1
    obtain ⟨a,b,y,k,u,h,tail,count,le,start⟩ := ih pos
    rw [valleys,oddSteps,count]
    by_cases e : x%2 = 0
    · rw [ite_eq_left e]
      by_cases g : shortcut x%2 = 0
      · have := start g
        subst a
        exact ⟨0,b+1,y,k,u,h.even e px,tail,by omega,by omega,fun _ => rfl⟩
      rw [ite_eq_left ⟨e,g⟩]
      exact ⟨0,1,shortcut x,k+1,a+u,(empty pos).even e px,Hills.step h tail,
        by omega,by omega,fun _ => rfl⟩
    rw [ite_eq_right e]
    exact ⟨a+1,b,y,k,u,h.odd e,tail,by omega,by omega,by omega⟩

theorem RadicalBound.segment (S : RadicalBound 900 L) (r : Rate n q)
    (ok : Ready L h) (px : 0 < x) (hi : x+1 ≤ 2^h) (t : ℕ) :
    (200*h+117*oddSteps t x)^q ≤ 2^(n*(valleys t x+2))*(200*h)^q := by
  obtain ⟨_,_,_,_,_,f,g,e,le,_⟩ := cover px t
  rw [e]
  exact ((Hills.step f g).bound S r ok hi).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))))

end
end ABC
end ConjectureLab.Collatz
