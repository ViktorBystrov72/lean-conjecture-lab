module

public import ConjectureLab.CollatzDelayBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Separation of stopping times with identical observed digits
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- All the dates are first visits of the ordinary map. -/
def Arrival (x D : ℕ) : Prop := orbit step D x = 1 ∧ AboveUntil D x 1

theorem Series.dates (r : Series k s m h) (p : 0 < s) :
    ∃ X A : ℕ → ℕ, A 0 = k+6 ∧
      (∀ i < m, A i+2 ≤ A (i+1) ∧ A (i+1) ≤ A i+3) ∧
      ∀ i ≤ m, Cell k s (X i) ∧ Arrival (X i) (A i) ∧
        53*k+137*(i+2) ≤ 53*A i := by
  obtain ⟨f,e,_,u,v⟩ := r
  have a (i : ℕ) : ∃ x, Cell k s x ∧ Clock x (k+f (min i m)) (min i m+2) :=
    (v _ (min_le_right i m)).1.place p
  choose X b using a
  refine ⟨X,fun i => k+f i+(i+2),by simp only [e],?_,?_⟩
  · intro i l
    have := u i l
    dsimp only
    omega
  intro i l
  have z := b i
  rw [min_eq_left l] at z
  have := (v i l).2
  exact ⟨z.1,z.2.first.2,by dsimp only; omega⟩

/-- Keep w unused binary digits after a fixed overhead. -/
theorem spread :
    ∃ K : ℕ, ∀ k s w : ℕ, 0 < s → s+K+w ≤ k →
      ∃ x y D : ℕ, Cell k s x ∧ Cell k s y ∧ Arrival x (k+6) ∧
        Arrival y D ∧ 4567*(k+6)+28770*w ≤ 4567*D := by
  obtain ⟨K,h⟩ := long_series
  refine ⟨K+1, fun k s w p e => ?_⟩
  let m := 11130*(w+1)/4567
  obtain ⟨v,r⟩ := h k s m (by unfold m; omega)
  obtain ⟨X,A,t,_,u⟩ := r.dates p
  obtain ⟨x,a,_⟩ := u 0 (Nat.zero_le m)
  obtain ⟨y,b,q⟩ := u m le_rfl
  rw [t] at a
  exact ⟨_,_,_,x,y,a,b,by unfold m at q ⊢; omega⟩

/-- A prediction that varies by at most c within this cell must
pay at least half the unexplained spread on one of the starts. -/
theorem error_pair (P : ℕ → ℝ) (e : (28770:ℝ)*m+4567*D ≤ 4567*H)
    (w : P y ≤ P x + c) :
    28770*(m:ℝ) ≤ 4567*(2*|P x-D|+c) ∨
    28770*(m:ℝ) ≤ 4567*(2*|P y-H|+c) := by
  by_contra! q
  linarith only [q.1,q.2,e,w,le_abs_self (P x-D),neg_le_abs (P y-H)]

theorem prediction_limit :
    ∃ K : ℕ, ∀ k s m : ℕ, 0 < s → s+K+m ≤ k →
      ∀ P : ℕ → ℝ, ∃ x D : ℕ, Cell k s x ∧ Arrival x D ∧
        14385*(m:ℝ) ≤ 4567*|P (x%2^s)-D| := by
  obtain ⟨K,u⟩ := spread
  refine ⟨K,fun k s m p l P => ?_⟩
  obtain ⟨x,y,D,f,g,a,b,h⟩ := u k s m p l
  have e : (28770:ℝ)*m+4567*↑(k+6:ℕ) ≤ 4567*D := by
    rw [add_comm]
    exact_mod_cast h
  have w : P (y%2^s) ≤ P (x%2^s) + 0 := by
    rw [add_zero,show x%2^s=y%2^s from f.same g]
  rcases error_pair (x:=x) (y:=y) (fun n => P (n%2^s)) e w with r|r
  · exact ⟨x,k+6,f,a,by linarith only [r]⟩
  exact ⟨y,D,g,b,by linarith only [r]⟩

end
end Delays
end ConjectureLab.Collatz
