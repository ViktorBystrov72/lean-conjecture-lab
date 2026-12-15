module

public import ConjectureLab.CollatzTritPlacement
public import ConjectureLab.CollatzQueryClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paths of prescribed ordinary length with a common ternary prefix
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Partners Census

variable {a z L D : ℕ}

theorem fixed_paths (l : a < 2^s) (r : Fusion.Run s a L)
    (v : Frontier.period (oddSteps s a+0) ≤ k) (z : ℕ) :
    ∃ K C : ℕ, ∀ m D : ℕ, C+9*m ≤ D → ∀ y, ¬3 ∣ y →
      ∃ t d b : ℕ, t+d = D ∧ oddSteps s a+1+m ≤ d ∧ d ≤ oddSteps s a+1+m+K ∧
        ∃ S : Finset ℕ, 2^m ≤ S.card ∧ Apart L S ∧
          ∀ x ∈ S, ∀ i ≤ L, (x+i)/3^b = z ∧ Path t d (x+i) y := by
  obtain ⟨K,H⟩ := head_select (3*z+1)
  let p := oddSteps s a
  refine ⟨K,s+k+3*(p+1)+9*K+3*z+2,?_⟩
  intro m D g y h
  have py : 0 < y := by omega
  let n := D-(p+1+m)
  obtain ⟨i,hi,b,e⟩ := H y py n (by unfold n; omega)
  let j := m+i
  let d := p+1+j
  let u := s+k+6*j
  let t := n-i
  have h₁ : t+d = D := by unfold t d n j; omega
  have h₂ : u+2*d+(3*z+2) ≤ t := by unfold u d j; omega
  have h₃ := room py e h₂
  let N := t-u
  let Y := 2^N*y
  have et : u+N = t := by unfold N; omega
  have a₁ : 2^u*Y/3^b = 3*z+1 := by
    unfold Y
    rw [← mul_assoc,← pow_add,et]
    exact e
  obtain ⟨S,c,w,f⟩ := interval_paths l r (Frontier.scale_unit h N) v 0 j
  refine ⟨t,d,b-d+1,h₁,?_,?_,S,?_,w,?_⟩
  · change p+1+m ≤ p+1+(m+i)
    omega
  · change p+1+(m+i) ≤ p+1+m+K
    omega
  · rw [c]
    exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)
  intro x hx a ha
  have q : Path u d (x+a) Y := (f x hx).2 a ha
  refine ⟨preserve q a₁ h₃,?_⟩
  rw [← et]
  exact q.join (halves N y)

theorem prescribed {M : ℕ} (p : 0 < M) (R L z : ℕ) :
    ∃ C : ℕ, ∀ m D : ℕ, C+9*m ≤ D → ∀ y, ¬3 ∣ y →
      ∃ t d b : ℕ, t+d = D ∧ ∃ S : Finset ℕ, 2^m ≤ S.card ∧ Apart L S ∧
        ∀ x ∈ S, x ≡ R [MOD M] ∧ ∀ i ≤ L, (x+i)/3^b = z ∧ Path t d (x+i) y := by
  obtain ⟨a,l,_,r⟩ := Fusion.pattern (by decide : 0 < 2^0) (L+(M-1))
  obtain ⟨_,C,f⟩ := fixed_paths l r le_rfl z
  refine ⟨C,fun m D g y h => ?_⟩
  obtain ⟨t,d,b,e,_,_,S,c,w,u⟩ := f m D g y h
  obtain ⟨T,v,q,j⟩ := align p R w (P:=fun x => x/3^b = z ∧ Path t d x y) u
  exact ⟨t,d,b,e,T,c.trans_eq v.symm,q,j⟩

end
end ConjectureLab.Collatz.LeadTrit
