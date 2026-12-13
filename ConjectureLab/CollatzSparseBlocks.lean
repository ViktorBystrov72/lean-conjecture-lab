module

public import ConjectureLab.CollatzSparsePowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# From parity blocks to a chain of translated powers

Each piece is a positive integral power of a nonempty parity word
of length at most l. If a translation vanishes at the source of any
piece, there is an actual positive return inside the segment.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}

inductive Blocks (l : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : Blocks l 0 x 0
  | step {k x t s : ℕ} (prev : Blocks l k x t) (next : Block l (orbit shortcut t x) s) :
      Blocks l (k+1) x (t+s)

def Short (l x t : ℕ) : Prop :=
  ∃ i p, 0 < p ∧ p ≤ l ∧ i+p ≤ t ∧ orbit shortcut (i+p) x = orbit shortcut i x

theorem Short.extend (a : Short l x s) (le : s ≤ t) : Short l x t := by
  obtain ⟨i,p,pp,pl,h,e⟩ := a
  exact ⟨i,p,pp,pl,h.trans le,e⟩

theorem Short.prepend (a : Short l (orbit shortcut t x) s) : Short l x (t+s) := by
  obtain ⟨i,p,pp,pl,h,e⟩ := a
  exact ⟨t+i,p,pp,pl,by omega,by rw [add_assoc,shortcut_orbit_add,shortcut_orbit_add t i,e]⟩

theorem Blocks.chain (e : Blocks l k x t) (px : 0 < x) (avoid : ¬Short l x t) :
    ∃ u a, Chain 0 (scale l*3^l) k (scale l*x) (scale l*orbit shortcut t x) t u a := by
  induction e with
  | nil => exact ⟨0,0,.nil (Nat.mul_pos (scale_pos l) px)⟩
  | @step k x t s prev next ih =>
    obtain ⟨u,a,c⟩ := ih px (fun h => avoid (h.extend (Nat.le_add_right _ _)))
    rcases next.dichotomy (shortcut_positive px t) with ⟨p,pp,pl,h,r⟩ | ⟨w,b,g⟩
    · exact False.elim (avoid ⟨t,p,pp,pl,by omega,by rw [shortcut_orbit_add,r]⟩)
    rw [shortcut_orbit_add]
    exact ⟨_,_,.step c g (Nat.zero_le _)⟩

theorem Blocks.split (e : Blocks l (k+m) x t) :
    ∃ s r, t = s+r ∧ Blocks l k x s ∧ Blocks l m (orbit shortcut s x) r := by
  induction m generalizing t with
  | zero => exact ⟨t,0,rfl,e,.nil _⟩
  | succ m ih =>
    cases e with
    | @step i x t r prev next =>
      obtain ⟨s,q,rfl,a,b⟩ := ih prev
      rw [shortcut_orbit_add] at next
      exact ⟨s,q+r,by omega,a,.step b next⟩

theorem injective_no_short (e : InjectiveOrbit x) (l t : ℕ) : ¬Short l x t := by
  rintro ⟨i,p,pp,_,_,h⟩
  have r : i+p = i := e h
  omega

theorem single_no_short (px : 0 < x) (t : ℕ) : ¬Short 1 x t := by
  rintro ⟨i,p,pp,pl,_,h⟩
  rw [show p=1 by omega,shortcut_orbit_add] at h
  have pos := shortcut_positive px i
  change shortcut (orbit shortcut i x) = orbit shortcut i x at h
  generalize orbit shortcut i x = z at h pos
  unfold shortcut at h
  split at h <;> omega

end
end Sparse
end ConjectureLab.Collatz
