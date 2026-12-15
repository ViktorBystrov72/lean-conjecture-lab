module

public import ConjectureLab.CollatzRouteTerminal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The average profile on successive doublings
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

theorem scale_ge (b i : ℕ) : b ≤ 2^i*b :=
  Nat.le_mul_of_pos_left _ (by positivity)

namespace Kernel
variable (K : Kernel) (a : Rates)

def profile (b n : ℕ) := K.evolve a n (n-b) (fun _ => 1)

theorem profile_low (l : b ≤ n) (hx : x ∈ active b n) : 0 ≤ K.profile a b n x :=
  K.evolve_nonneg a (by omega) hx (fun _ _ => le_rfl.trans zero_le_one)

theorem profile_step (l : b ≤ m) :
    K.profile a b (2*m) = K.evolve a (2*m) m (K.profile a b m) := by
  unfold profile
  rw [show 2*m-b=m+(m-b) by omega,K.compose,show 2*m-m=m by omega]

theorem profile_major (p : 128 ≤ b) (j : ℕ) :
    Major b (2^j*b) (1-(a.factor^j)⁻¹) (K.profile a b (2^j*b)) := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,inv_one,sub_self]
    refine ⟨fun _ => 0,by simp [Mass],?_⟩
    intro x _
    simp [profile,evolve,flips,words,path,hits,marks,digits]
  | succ j ih =>
    rw [pow_succ' (2:ℕ),mul_assoc,profile_step _ _ (scale_ge b j)]
    have h : 0 < a.factor := lt_trans zero_lt_one a.gt
    apply K.improve a (p.trans (scale_ge _ _)) (scale_ge _ _) ih
    · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ a.gt.le))
    · positivity
    rw [pow_succ,mul_inv, mul_assoc,inv_mul_cancel₀ h.ne',mul_one]
    ring

theorem profile_sum (p : 128 ≤ b) (i j : ℕ)
    (l : (readout (10*(2^j*b)):ℝ) ≤ a.κ*a.factor^j) :
    (∑ x ∈ active b (2^(i+1+j)*b), K.profile a b (2^(i+1+j)*b) x) ≤ a.r^i := by
  induction i with
  | zero =>
    rw [pow_zero,zero_add,add_comm 1,pow_succ' (2:ℕ),mul_assoc,profile_step _ _ (scale_ge b j)]
    have h : 0 < a.factor := lt_trans zero_lt_one a.gt
    apply K.finish a (p.trans (scale_ge _ _)) (scale_ge _ _) (K.profile_major a p j)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ a.gt.le)))
      (ρ := (a.factor^j)⁻¹) (by positivity) (by ring)
    rw [mul_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact l
  | succ i ih =>
    rw [show i.succ+1+j = (i+1+j)+1 by omega,pow_succ' (2:ℕ),mul_assoc,
      profile_step _ _ (scale_ge b _),pow_succ' a.r]
    exact (K.contract a (p.trans (scale_ge _ _)) (scale_ge _ _)
      (fun _ => K.profile_low a (scale_ge _ _))).trans (mul_le_mul_of_nonneg_left ih a.pos.le)

end Kernel

end
end ConjectureLab.Collatz.Route
