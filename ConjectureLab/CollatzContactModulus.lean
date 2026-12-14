module

public import ConjectureLab.CollatzContactScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common additive bound for all high simple segments
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- At scale k the floor H=2^k controls the total growth above that
floor, independently of the length of the simple segment. -/
def Control (B H : ℕ) : Prop :=
  ∀ {x t j y}, 0 < x → x ≤ B → Path t j x y →
    Set.InjOn (fun i => orbit shortcut i x) ↑(range t) →
    (∀ i < t, H ≤ orbit shortcut i x) → level j x ≤ (x:ℝ)+3*H

theorem squeeze {S E Y X U V : ℝ} (l : 1 ≤ U) (r : 4*U ≤ V) (a : X ≤ V)
    (g : 0 < S) (z : 0 ≤ E) (q : V*E ≤ U*S) (b : S*(Y-(X+1)) ≤ E*Y) :
    Y ≤ X+3*U := by
  have e : 4*E ≤ S := by
    apply le_of_mul_le_mul_left _ (by linarith only [l] : 0 < U)
    linarith only [q,mul_le_mul_of_nonneg_right r z]
  have d : Y ≤ 2*V := by
    by_contra! f
    have p : 0 < Y := by linarith only [f,r,l]
    have w : 4*(X+1) < 3*Y := by linarith only [f,a,r,l]
    linarith only [b,mul_le_mul_of_nonneg_right e p.le,mul_lt_mul_of_pos_left w g]
  have v : Y-(X+1) ≤ 2*U := by
    apply le_of_mul_le_mul_left _ g
    linarith only [b,q,mul_le_mul_of_nonneg_left d z]
  linarith only [l,v]

theorem control_at (r : 4*2^k ≤ B)
    (e : (B:ℝ)*Occupancy.envelope k ≤ 2^k*Occupancy.scale k) :
    Control B (2^k) := by
  intro x t j y px b p s u
  push_cast
  exact squeeze (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (by exact_mod_cast r) (by exact_mod_cast b)
    (Occupancy.scale_pos k) (Occupancy.envelope_nonneg k) e (correction px p s u)

/-- A single integer H works for every start up to B and for every
length. The conclusion on a trajectory uses only its distinct inputs. -/
theorem common_bound (m : ℕ) : ∃ L : ℕ, ∀ B ≥ L, ∃ H : ℕ,
    0 < H ∧ 4*H ≤ B ∧ (m*H)^21 ≤ B^20 ∧ Control B H := by
  obtain ⟨L,u⟩ := choose_scale m
  refine ⟨L,fun B v => ?_⟩
  obtain ⟨n,r,p,q⟩ := u B v
  refine ⟨_,Nat.two_pow_pos _,r,p,control_at r (q.trans ?_)⟩
  rw [show 21*n=20*n+n by omega,pow_add]
  exact mul_le_mul_of_nonneg_left (twenty n) (by positivity)

theorem Control.integral (h : Control B H) (px : 0 < x) (b : x ≤ B)
    (p : Path t j x y) (s : Set.InjOn (fun i => orbit shortcut i x) ↑(range t))
    (u : ∀ i < t, H ≤ orbit shortcut i x) :
    3^j*x ≤ 2^t*y ∧ 2^t*y ≤ 3^j*(x+3*H) := by
  have v := grow_lower x j
  have q := h px b p s u
  rw [level,Frontier.image_of_path p,div_le_iff₀ (by positivity),mul_comm (_+_)] at q
  rw [Frontier.image_of_path p] at v
  exact ⟨v,by exact_mod_cast q⟩

end
end Contacts
end ConjectureLab.Collatz
