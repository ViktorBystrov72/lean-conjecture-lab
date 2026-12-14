module

public import ConjectureLab.CollatzContactOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite comparison at an endpoint with an additional odd allowance
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- h extra odd inputs are allowed on the competing side. -/
def Pass (t h x : ℕ) : Prop :=
  Best (oddSteps t x+h) (orbit shortcut t x) x t (oddSteps t x)

theorem high_target (a : 2^t*3^h ≤ x) :
    3^(oddSteps t x+h) ≤ orbit shortcut t x := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
  rw [pow_add,mul_left_comm]
  exact (Nat.mul_le_mul_left _ a).trans (shortcut_envelope t x).1

theorem pass_iff (a : 2^t*3^h ≤ x) :
    Pass t h x ↔ Cheapest (oddSteps t x+h) (orbit shortcut t x) x :=
  order_iff ⟨rfl,rfl⟩ (Nat.le_add_right _ _) (high_target a)

theorem time_bound (a : i ≤ j+h) (w : gain t j ≤ gain s i) :
    s ≤ t+2*h := by
  have z := (gain_iff a (Nat.le_add_right j h)).not.mp w.not_gt
  have u : 2^s ≤ 2^(t+2*h) := calc
    _ ≤ index (j+h) s i := Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ index (j+h) t j := le_of_not_gt z
    _ ≤ _ := by
      rw [index,Nat.add_sub_cancel_left,pow_add,pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  by_contra! f
  exact u.not_gt (Nat.pow_lt_pow_right (by decide) f)

theorem pass_finite :
    Pass t h x ↔ ∀ z s i, s ≤ t+2*h → i ≤ oddSteps t x+h →
      Path s i z (orbit shortcut t x) →
        gain s i < Peaks.slope t x ∨ (gain s i = Peaks.slope t x ∧ x ≤ z) := by
  constructor
  · intro w z s i _ a p
    exact (w.maximal p a).lt_or_eq.imp_right fun e => ⟨e,w.tie p a e⟩
  intro u
  constructor
  · intro z s i p a
    by_contra! l
    rcases u z s i (time_bound a l.le) a p with g|g
    · exact l.not_ge g.le
    exact l.ne g.1.symm
  intro z s i p a e
  exact ((u z s i (time_bound a e.symm.le) a p).resolve_left e.not_lt).2

theorem Pass.smaller (w : Pass t h x) (a : k ≤ h) : Pass t k x :=
  ⟨fun _ _ _ p l => w.maximal p (l.trans (Nat.add_le_add_left a _)),
    fun _ _ _ p l => w.tie p (l.trans (Nat.add_le_add_left a _))⟩

theorem Pass.prefix (w : Pass (t+r) h x) : Pass t h x := by
  have p : Path r (oddSteps r (orbit shortcut t x)) (orbit shortcut t x)
      (orbit shortcut (t+r) x) := ⟨(shortcut_orbit_add _ _ _).symm,rfl⟩
  unfold Pass at w
  rw [oddSteps_add] at w
  constructor
  · intro z s i q l
    have e := w.maximal (q.join p) (by omega)
    rwa [gain_add,gain_add,mul_le_mul_iff_left₀ (gain_pos _ _)] at e
  intro z s i q l e
  apply w.tie (q.join p) (by omega)
  rw [gain_add,gain_add,e]

end
end Contacts
end ConjectureLab.Collatz
