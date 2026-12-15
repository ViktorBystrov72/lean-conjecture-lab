module

public import ConjectureLab.CollatzMismatchFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The minimum of the distinguished palindrome lies on the original orbit
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem on_orbit (a : 0 < x) (l : w < t) (g : k ≤ t)
    (b : Palindrome.Bottom k (orbit shortcut (t-k) (2^w*x)) i m) :
    w ≤ t-k+i ∧ t-k+i < t ∧ orbit shortcut (t-k+i-w) x = m := by
  have r := b.index
  have e := b.value
  rw [← shortcut_orbit_add] at e
  have u : w ≤ t-k+i := by
    by_contra! z
    have c := b.least (w-(t-k)) (by omega)
    rw [← shortcut_orbit_add,Nat.add_sub_of_le (by omega),(Partners.halves _ _).1] at c
    rw [during_halves _ _ _ z.le] at e
    have d := Nat.mul_lt_mul_of_pos_right
      (Nat.one_lt_pow (by omega : w-(t-k+i) ≠ 0) (by decide : 1 < 2)) a
    omega
  refine ⟨u,by omega,?_⟩
  conv at e => lhs; arg 2; rw [← Nat.add_sub_of_le u]
  rwa [shortcut_orbit_add,(Partners.halves _ _).1] at e

theorem Frame.minimum (f : Frame n p x w j k) :
    ∃ i m, Palindrome.Bottom k (orbit shortcut (w+j+1-k) (2^w*x)) i m ∧
      (i,m) ∈ Palindrome.options k ∧ k ≤ j+1+i ∧ i < k ∧
      orbit shortcut (j+1+i-k) x = m := by
  have h := f.stop.picked f.suffix
  obtain ⟨i,m,b⟩ := h.bottom
  have a := f.positive
  have c := f.suffix.length
  obtain ⟨l,_,e⟩ := on_orbit a (by omega : w < w+j+1) c b
  exact ⟨i,m,b,h.option (shortcut_positive (by positivity) _) b,by omega,b.index,
    by rwa [show j+1+i-k=w+j+1-k+i-w by omega]⟩

end
end ConjectureLab.Collatz.Mismatch
