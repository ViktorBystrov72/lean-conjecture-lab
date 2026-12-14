module

public import ConjectureLab.CollatzGapPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite certificate for realizing any positive difference from adjacent starts
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

variable {t a n m s k : ℕ}

/-- A pair of words with the same odd count changes difference n to m. -/
def Move (s k n m : ℕ) := ∃ r z, Path s k r z ∧ Path s k (r+n) (z+m)

theorem Move.apply (w : Move s k n m) (p : Pair t a 0 n) : Pair (t+s) (a+k) 0 m := by
  obtain ⟨r,z,f,g⟩ := w
  obtain ⟨x,u,v,q,l,b,c,e,w⟩ := p.choose s r
  simp only [pow_zero,one_mul] at e
  subst u
  subst v
  exact ⟨x,_,_,l,b.join (shift f q),c.join (by rw [add_assoc]; exact shift g q),
    by simp [add_assoc]⟩

theorem Move.extend (w : Move s k n m) (j : ℕ) :
    Move s k (n+2^s*j) (m+3^k*j) := by
  obtain ⟨r,z,f,g⟩ := w
  exact ⟨r,z,f,by rw [show r+(n+2^s*j)=2^s*j+(r+n) by omega,
    show z+(m+3^k*j)=3^k*j+(z+m) by omega]; exact shift g j⟩

def Reduces (m : ℕ) : Prop :=
  ∃ s k n, k ≤ 9 ∧ 0 < n ∧ 20*n ≤ 19*m ∧ Move s k n m

/-- A leaf covers one arithmetic progression. -/
def valid (m k s n r : ℕ) : Bool :=
  decide (k ≤ 9 ∧ 0 < n ∧ 20*n ≤ 19*m ∧ 20*2^s ≤ 19*3^k ∧
    oddSteps s r = k ∧ oddSteps s (r+n) = k ∧
    orbit shortcut s (r+n) = orbit shortcut s r + m)

theorem progression {r : ℕ} (e : valid m k s n r = true) (j : ℕ) :
    Reduces (m+3^k*j) := by
  unfold valid at e
  obtain ⟨a,b,c,d,f,g,h⟩ := of_decide_eq_true e
  have w : Move s k n m := ⟨r,_,⟨rfl,f⟩,h,g⟩
  refine ⟨s,k,n+2^s*j,a,by omega,?_,w.extend j⟩
  rw [mul_add,mul_add 19,← mul_assoc 20,← mul_assoc 19]
  exact Nat.add_le_add c (Nat.mul_le_mul_right _ d)

end
end ConjectureLab.Collatz.LongGap
