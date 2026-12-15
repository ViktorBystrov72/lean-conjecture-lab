module

public import ConjectureLab.CollatzLinearSyncEqual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short digit block for tied maxima
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {S : Finset Row} {P R : Row} {ξ : ℝ}

theorem forced_bound (f : Valid S ξ) (h : total S ξ ≤ (n:ℝ)^2)
    (e : n < 2^J) (a : 1 ≤ J) (z : ℕ) :
    ∀ Q ∈ act S (12*J) z, residual (centre ξ (12*J) z) Q ≤ 2^(17*J) := by
  intro Q q
  obtain ⟨P,p,rfl⟩ := mem_image.mp q
  have g : (n:ℝ)^4 ≤ 2^(4*J) := by
    rw [mul_comm 4,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast e.le) 4
  have u : residual ξ P+1 ≤ 2^(5*J) := by
    have v : (2:ℝ)^(4*J+1) ≤ 2^(5*J) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at v
    linarith only [within f h p,g,v,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 4*J)]
  have b := (rest_growth (f P p) (12*J) z).trans
    (mul_le_mul_of_nonneg_left u (by positivity))
  rw [← pow_add,show 12*J+5*J=17*J by omega] at b
  exact le_trans (le_add_of_nonneg_right zero_le_one) b

def duration (J : ℕ) := 12*J+100*(17*J)

theorem resolve (g : Top S R) (q : ¬Unique S R) (f : Valid S ξ)
    (h : total S ξ ≤ (n:ℝ)^2) (e : n < 2^J) (a : 1 ≤ J) :
    ∃ z < 2^duration J, act S (duration J) z ⊆ act (S.erase R) (duration J) z ∧
      total (act S (duration J) z) (centre ξ (duration J) z) ≤ 102*S.card := by
  obtain ⟨P,p,l⟩ := tie g q
  obtain ⟨y,b,u⟩ := fuse_tie f h e (mem_of_mem_erase p) g.1 l
  have s : (act S (12*J) y).Nonempty := ⟨_,act_mem g.1 _ _⟩
  obtain ⟨z,v,w⟩ := smooth s (f.act _ _) (forced_bound f h e a y)
  refine ⟨_,append_lt v b,omit_top p ?_,?_⟩
  · rw [duration,branch_add,branch_add,u]
  rw [duration,act_add,centre_add]
  exact w.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (act_size _ _ _)) (by norm_num))

end
end ConjectureLab.Collatz.LinearSync
