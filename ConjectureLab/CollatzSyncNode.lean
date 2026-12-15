module

public import ConjectureLab.CollatzSyncSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Following two affine branches with the same free binary digits
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

/-- A shortcut endpoint with its cumulative odd count in the first slot. -/
def label (t a x : ℕ) := (a+oddSteps t x,orbit shortcut t x)

def branch (t z : ℕ) (p : ℕ × ℕ) := label t p.1 (3^p.1*z+p.2)

theorem label_add (t s a x : ℕ) :
    label (t+s) a x = label s (a+oddSteps t x) (orbit shortcut t x) := by
  rw [label,oddSteps_add,shortcut_orbit_add,← add_assoc,label]

theorem branch_add (t s z r : ℕ) (p : ℕ × ℕ) :
    branch (t+s) (2^t*z+r) p = branch s z (branch t r p) := by
  rcases p with ⟨a,x⟩
  simp only [branch]
  rw [label_add]
  simp only [label]
  rw [show 3^a*(2^t*z+r)+x=2^t*(3^a*z)+(3^a*r+x) by ring,oddSteps_affine,
    orbit_shortcut_affine,pow_add,← mul_assoc,mul_comm (3^a) (3^oddSteps _ _)]

structure Node where
  a : ℕ
  gap : ℕ
  x : ℕ
  y : ℕ

def sorted (p q : ℕ × ℕ) : Node :=
  if p.1 ≤ q.1 then ⟨p.1,q.1-p.1,p.2,q.2⟩ else ⟨q.1,p.1-q.1,q.2,p.2⟩

def Node.left (P : Node) := (P.a,P.x)
def Node.right (P : Node) := (P.a+P.gap,P.y)

def Node.child (P : Node) (i : ℕ) :=
  sorted (branch 1 i P.left) (branch 1 i P.right)

def Node.mixed (P : Node) : Prop := P.x%2 ≠ P.y%2

def tick (x : ℕ) := x%2

theorem one_label (x a : ℕ) : label 1 a x = (a+tick x,shortcut x) := by
  simp only [label,oddSteps,orbit,tick]
  split <;> congr 1 <;> omega

theorem child_eq (P : Node) (i : ℕ) :
    P.child i = sorted (label 1 P.a (3^P.a*i+P.x))
      (label 1 (P.a+P.gap) (3^(P.a+P.gap)*i+P.y)) := rfl

theorem tick_zero (x a : ℕ) : tick (3^a*0+x) = tick x := by simp

theorem tick_one (x a : ℕ) : tick (3^a*1+x) + tick x = 1 := by
  have h : 3^a%2=1 := by rw [Nat.pow_mod]; simp
  unfold tick
  omega

theorem child_gap (P : Node) (i : ℕ) :
    (P.child i).gap = (P.gap+tick (3^(P.a+P.gap)*i+P.y)-tick (3^P.a*i+P.x)) +
      (tick (3^P.a*i+P.x)-(P.gap+tick (3^(P.a+P.gap)*i+P.y))) := by
  rw [child_eq,one_label,one_label,sorted]
  split <;> simp only <;> omega

end
end ConjectureLab.Collatz.Synchronization
