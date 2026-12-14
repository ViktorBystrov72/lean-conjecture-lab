module

public import ConjectureLab.CollatzSparsePieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Move the origin of a list of pattern powers

An interior cut affects a single block. The two resulting words
can each use two blocks in place of their part of the cut word.
Joining pieces adds the two counts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}
variable {K W g i j : ℕ}

theorem Blocks.join (a : Blocks l i x t) (b : Blocks l j (orbit shortcut t x) s) :
    Blocks l (i+j) x (t+s) := by
  generalize hy : orbit shortcut t x = y at b
  induction b with
  | nil => exact a
  | @step k y q r prev next ih =>
    rw [← add_assoc,← add_assoc]
    apply Blocks.step (ih hy)
    rw [shortcut_orbit_add,hy]
    exact next

theorem Block.cut (e : Block l x t) (le : s ≤ t) :
    ∃ i j, i+j ≤ 4 ∧ Blocks l i x s ∧ Blocks l j (orbit shortcut s x) (t-s) := by
  obtain ⟨p,n,pp,pl,_,rfl,power⟩ := e
  have pat := power.repeats pp
  obtain ⟨i,hi,a⟩ := (pat.fragment (s:=0) (r:=s) (by omega)).pieces pp pl
  obtain ⟨j,hj,b⟩ := (pat.fragment (s:=s) (r:=p*n-s) (by omega)).pieces pp pl
  exact ⟨i,j,by omega,a,b⟩

theorem Blocks.cut (e : Blocks l k x t) (le : s ≤ t) :
    ∃ i j, i+j ≤ k+3 ∧ Blocks l i x s ∧ Blocks l j (orbit shortcut s x) (t-s) := by
  induction e with
  | nil =>
    rw [Nat.eq_zero_of_le_zero le]
    exact ⟨0,0,by decide,.nil _,.nil _⟩
  | @step k x t r prev next ih =>
    rcases le_or_gt s t with low|high
    · obtain ⟨i,j,c,a,b⟩ := ih low
      refine ⟨i,j+1,by omega,a,?_⟩
      rw [show t+r-s = t-s+r by omega]
      apply Blocks.step b
      rwa [← shortcut_orbit_add,Nat.add_sub_of_le low]
    · obtain ⟨i,j,c,a,b⟩ := next.cut (s:=s-t) (by omega)
      have h := prev.join a
      rw [Nat.add_sub_of_le high.le] at h
      rw [← shortcut_orbit_add,Nat.add_sub_of_le high.le,show r-(s-t)=t+r-s by omega] at b
      exact ⟨k+i,j,by omega,h,b⟩

theorem Blocks.rotate (e : Blocks l k x t) (loop : orbit shortcut t x = x) (le : s ≤ t) :
    ∃ i ≤ k+3, Blocks l i (orbit shortcut s x) t := by
  obtain ⟨i,j,c,a,b⟩ := e.cut le
  have z : orbit shortcut (t-s) (orbit shortcut s x) = x := by
    rw [← shortcut_orbit_add,Nat.add_sub_of_le le,loop]
  have rotated := b.join (show Blocks l i (orbit shortcut (t-s) (orbit shortcut s x)) s by
    rw [z]; exact a)
  rw [Nat.sub_add_cancel le] at rotated
  exact ⟨_,by omega,rotated⟩

end
end Sparse
end ConjectureLab.Collatz
