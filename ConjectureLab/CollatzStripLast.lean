module

public import ConjectureLab.CollatzStripClearance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The last copy is read from digits alone

For close powers the rise count is maximal. Nothing smaller can
give another copy after the last crossing. On a nonrepeating path
the equality alternative is impossible at any displacement.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

variable {n i j v : ℕ}

theorem Tie.repeat (h : Tie p u x) : ¬InjectiveOrbit x := by
  obtain ⟨k,y,f⟩ := read_exists h.1.member.pos u
  intro inj
  have g := inj.tail k
  rw [(path_to_odd h.1.member.pos f.1 f.2).1] at g
  exact h.1.member.time.ne' (g (a₁:=p) (a₂:=0) (h.periodic f).1)

theorem Sink.return_of_injective (s : Sink p u x) (inj : InjectiveOrbit x) :
    ∃ k a y, Return p u x k a y :=
  (s.kind.resolve_right (fun e => e.repeat inj)).returns

theorem near_top (hn : Near n p u) (pn : 0<n) (h : Strip p v x) : v ≤ u := by
  by_contra! lt
  have g := (Nat.pow_le_pow_right (by decide : 0<3)
    (show u+1 ≤ v from lt)).trans_lt h.gap
  rw [pow_succ] at g
  have a := Nat.mul_lt_mul_of_pos_left g (show 0<3*n by omega)
  have b := Nat.mul_le_mul_right (3^u) (show 3*n+1 ≤ 3*n*3 by omega)
  nlinarith only [a,b,hn.2]

theorem near_over (hn : Near n p u) (pn : 0<n) (h : Strip p v x) : Over p u x := by
  rcases (near_top hn pn h).eq_or_lt with eq|lt
  · exact eq ▸ h.1.le
  · exact h.1.le.trans ((Nat.le_mul_of_pos_left _ (show 0<3 by decide)).trans (image_jump x lt))

theorem last_none (g : Last p u x) (hn : Near n p u) (pn : 0<n) (hi : 0 < i) :
    ¬Prefix p (path x i) := by
  intro c
  obtain ⟨_,h,_⟩ := (prefix_iff (shortcut_positive (show 0<x by have := g.odd; omega) i)).mp c
  exact g.after i hi (near_over hn pn h)

def Final (n p i : ℕ) : Prop :=
  Prefix p (path n i) ∧ ∀ j > i, ¬Prefix p (path n j)

theorem Final.unique (f : Final n p i) (g : Final n p j) : i=j :=
  le_antisymm (le_of_not_gt fun l => g.2 i l f.1) (le_of_not_gt fun l => f.2 j l g.1)

theorem final_of_last (pn : 0<n) (hn : Near n p u) (g : Last p u (path n i)) :
    Final n p i := by
  obtain ⟨_,_,_,a⟩ := g.returns
  refine ⟨(strict_sink a).member.ternary,?_⟩
  intro j l
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l.le
  rw [path,shortcut_orbit_add]
  exact last_none g hn pn (i:=m) (by omega)

theorem final_iff (pn : 0<n) (inj : InjectiveOrbit n) (hn : Near n p u) :
    Final n p i ↔ Last p u (path n i) := by
  refine ⟨fun f => ?_,final_of_last pn hn⟩
  obtain ⟨t,a⟩ := crossing inj pn hn
  have e := f.unique (final_of_last pn hn (i:=t) a)
  exact e.symm ▸ a

theorem final_exists (pn : 0<n) (inj : InjectiveOrbit n) (hn : Near n p u) :
    ∃! i, Final n p i := by
  obtain ⟨i,a⟩ := crossing inj pn hn
  have f := final_of_last pn hn (i:=i) a
  exact ⟨i,f,fun _ g => g.unique f⟩

end
end PrefixForest
end ConjectureLab.Collatz
