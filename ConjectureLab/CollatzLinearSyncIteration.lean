module

public import ConjectureLab.CollatzLinearSyncStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterating the digit choices at a common linear horizon
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {G : ℕ} {S : Finset Row} {R : Row} {ξ : ℝ}

structure Plan (G J n L : ℕ) (S : Finset Row) (R : Row) (ξ : ℝ) : Prop where
  limits : Limits G J
  size : n < 2^J
  top : Top S R
  valid : Valid S ξ
  bound : Below S L
  room : L+steps n+duration J*S.card+duration J ≤ G
  small : value G J n 0 R S ξ+(steps n:ℝ)*S.card*bill J < (n:ℝ)^2

theorem Plan.iterate (h : Plan G J n L S R ξ) (l : k ≤ steps n) :
    ∃ t z, z < 2^t ∧ t+duration J*(act S t z).card ≤ k+duration J*S.card ∧
      ∃ P, Top (act S t z) P ∧
        value G J n k P (act S t z) (centre ξ t z) ≤
          value G J n 0 R S ξ+(k:ℝ)*S.card*bill J := by
  induction k with
  | zero =>
    refine ⟨0,0,by decide,?_,R,?_,?_⟩
    · rw [act_zero]
    · rw [act_zero]; exact h.top
    simp [act_zero,centre_zero]
  | succ k ih =>
    obtain ⟨t,z,a,b,P,p,u⟩ := ih (by omega)
    have g : P.1+duration J ≤ G := by
      have := h.bound.act t z P p.1
      have := h.room
      omega
    have q : value G J n k P (act S t z) (centre ξ t z) < (n:ℝ)^2 := by
      refine u.trans_lt (lt_of_le_of_lt (add_le_add le_rfl ?_) h.small)
      gcongr
      omega
    obtain ⟨s,y,v,w,Q,d,m⟩ := transition h.limits p g (h.valid.act t z) q h.size
    refine ⟨t+s,_,append_lt v a,?_,Q,?_,?_⟩
    · rw [act_add]; omega
    · rw [act_add]; exact d
    rw [act_add,centre_add]
    exact value_add (act_size _ _ _) u m

theorem Plan.merge (h : Plan G J n L S R ξ) :
    ∃ t ≤ steps n+duration J*S.card, ∃ z < 2^t, (act S t z).card ≤ 1 := by
  obtain ⟨t,z,a,b,P,_,u⟩ := h.iterate le_rfl
  exact ⟨t,by omega,z,a,finished (u.trans_lt h.small)⟩

end
end ConjectureLab.Collatz.LinearSync
