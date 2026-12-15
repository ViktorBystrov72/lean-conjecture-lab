module

public import ConjectureLab.CollatzTiltVisits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Only linearly many distinct labels after the initial extension
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

variable {D : ℕ}

theorem linear_card (p : 0 < n) (g : Good n D x) (v : D+1 ≤ 2^n) :
    (starts (100*n) D x).card ≤ 1290000*n := by
  let S := starts (100*n) D x
  have b : ∀ P ∈ S, n ≤ appearances (100*n) x P := by
    intro P e
    obtain ⟨i,l,rfl⟩ := mem_image.mp e
    have c : i ≤ D := Nat.le_of_lt_succ (mem_range.mp l)
    exact (many_visits p ((Nat.succ_le_succ c).trans v) (g i c)).le.trans
      (visits_le _ _ _)
  have h := (sum_le_sum b).trans (appearances_bound _ _ S)
  rw [sum_const,smul_eq_mul,mul_comm] at h
  exact Nat.le_of_mul_le_mul_left (h.trans_eq (by ring)) p

theorem initial_set (p : 0 < n) (u : b ≤ n) (l : r < 2^b) (v : D+1 ≤ 2^n)
    (h : 2580000*n ≤ W) :
    ∃ x < 2^(200*n), x%2^b = r ∧ Fits W (starts (200*n) D x) ∧
      (starts (200*n) D x).card ≤ W := by
  obtain ⟨x,f,e,g⟩ := initial_bits p u l v
  have q := linear_card (by omega : 0 < 2*n) g
    (v.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [show 100*(2*n) = 200*n by ring] at f q
  exact ⟨x,f,e,starts_fit f (v.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (by omega),by omega⟩

theorem one_image (h : ((starts s D x).image (branch t z)).card ≤ 1) :
    Fusion.Run (s+t) (2^s*z+x) D := by
  intro i l
  have a := label_mem s x (Nat.zero_le D)
  rw [add_zero] at a
  have e := card_le_one.mp h _ (mem_image_of_mem _ a) _
    (mem_image_of_mem _ (label_mem s x l))
  rw [meet_label,add_assoc,translated,translated]
  simpa only [label,zero_add] using e

end
end ConjectureLab.Collatz.Tilt
