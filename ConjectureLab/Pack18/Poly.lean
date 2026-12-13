module

public import ConjectureLab.Pack18.Base
import Mathlib.Tactic.Linarith

/-!
# Certified changes to a list of halfplanes

An empty list denotes an impossible cell. To insert a new line, a certificate
may discard arbitrarily many old lines. It must prove that under the opposite
inequality the selected old lines force a contradiction.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip

abbrev Poly := List Plane

def Bound (p : Pose) (ps : Poly) := ps ≠ [] ∧ ∀ l ∈ ps, l.Holds (X p) (Y p)

namespace Code
-- The certificate generator does not need to be trusted to encode a record.
def op (c : Nat) := c % 8
def arg (c : Nat) := c >>> 3 % 128
def start (c : Nat) := c >>> 10 % 256
def count (c : Nat) := c >>> 18 % 256
def line (c : Nat) : Plane :=
  ⟨c >>> 26 % 536870912,c >>> 55 % 536870912,c >>> 84⟩
def label (x : Nat) : Mark := ⟨x%21,Nat.mod_lt _ (by decide)⟩

def arc (ps : Poly) (c : Nat) := ps.drop (start c) ++ ps.take (start c+1)
def after (ps : Poly) (c : Nat) (h : Plane) : Poly := h::(arc ps c).drop (count c)
def cap (ps : Poly) (c : Nat) : Poly :=
  (line c).flip :: (arc ps c).take (count c + 1)

theorem arc_mem {ps : Poly} {c : Nat} {l : Plane} (h : l ∈ arc ps c) : l ∈ ps := by
  rcases List.mem_append.mp h with a|b
  · exact List.mem_of_mem_drop a
  · exact List.mem_of_mem_take b

theorem after_sound {ps : Poly} {p : Pose} {c : Nat} {l : Plane} (b : Bound p ps)
    (h : l.Holds (X p) (Y p)) : Bound p (after ps c l) := by
  refine ⟨List.cons_ne_nil _ _,?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with rfl|m
  · exact h
  · exact b.2 _ (arc_mem (List.mem_of_mem_drop m))

theorem cap_sound {ps : Poly} {p : Pose} {c : Nat} (b : Bound p ps)
    (v : (line c).valid) (h : ¬(line c).Holds (X p) (Y p)) :
    ∀ l ∈ cap ps c, l.Holds (X p) (Y p) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|m
  · exact Plane.reverse v h
  · exact b.2 _ (arc_mem (List.mem_of_mem_take m))
end Code

def remove (ps : Poly) (c : Nat) (f : Vertex → Bool) : Option Poly :=
  if Code.count c = 0 then
    if cycle f ps then some [] else none
  else
    if (Code.line c).valid && cycle f (Code.cap ps c) then
      some (Code.after ps c (Code.line c))
    else none

variable {ps qs : Poly} {p : Pose} {c : Nat} {f : Vertex → Bool}

theorem remove_sound (b : Bound p ps) (no : Enclosed f (X p) (Y p) → False)
    (ok : remove ps c f = some qs) : Bound p qs := by
  unfold remove at ok
  split at ok
  · split at ok
    · rename_i h
      exact False.elim (no (cycle_sound h b.2))
    · contradiction
  · split at ok
    · rename_i h
      obtain ⟨v,good⟩ := Bool.and_eq_true_iff.mp h
      cases ok
      apply Code.after_sound b
      by_contra outside
      exact no (cycle_sound good (Code.cap_sound b v outside))
    · contradiction

def restrict (ps : Poly) (c : Nat) (r : Raw) : Option Poly :=
  if r.valid then
    if Code.count c = 0 then
      let g := fun _ : Nat => Raw.mk (-r.a) (-r.b) (-r.k)
      if (g 0).valid && cycle (Batch.make 1 (fun _ => (g 0).line)).test ps then some []
      else none
    else some (Code.after ps c r.line)
  else none

theorem restrict_sound {r : Raw} (b : Bound p ps) (h : r.eval (X p) (Y p) ≤ 0)
    (ok : restrict ps c r = some qs) : Bound p qs := by
  unfold restrict at ok
  split at ok
  · rename_i valid
    split at ok
    · dsimp only at ok
      split at ok
      · rename_i check
        obtain ⟨v,check⟩ := Bool.and_eq_true_iff.mp check
        let g : Raw := ⟨-r.a,-r.b,-r.k⟩
        have s := Batch.spec_make (n:=1) (f:=fun _=>g.line) (fun _ _ => (Raw.components v).1)
        have bad := Raw.strict (f:=g) v (Batch.sound s (cycle_sound check b.2) 0 (by decide))
        simp only [g,Raw.eval,Int.cast_neg] at bad h
        exfalso
        linarith only [bad,h]
      · contradiction
    · cases ok
      exact Code.after_sound b (Raw.sound valid h)
  · contradiction

def forbid (ps : Poly) (c : Nat) (g : Nat → Raw) : Option Poly :=
  if Raw.allValid g then remove ps c (Raw.batch g).test else none

theorem forbid_sound {g : Nat → Raw} (b : Bound p ps)
    (no : Raw.allValid g → Enclosed (Raw.batch g).test (X p) (Y p) → False)
    (ok : forbid ps c g = some qs) : Bound p qs := by
  unfold forbid at ok
  split at ok
  · exact remove_sound b (no ‹_›) ok
  · contradiction

end ConjectureLab.Pack18.Clip
