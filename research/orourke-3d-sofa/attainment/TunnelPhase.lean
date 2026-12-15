import ConjectureLab.Orourke.RemoteIntegers
import ConjectureLab.Orourke.RemoteSpace

/-!
# The middle phase of a passage is a tube configuration

The two labels of the finite test are the two elbows of the corridor.
The lower label forces the span of the material along the first elbow,
the upper label forces the span along the second one.  The statement
checked here is that the two labels agree exactly on the rotations in
which the material spans at most the tolerance in both directions,
that is, in which it fits the unit tube of the corridor.

Such a rotation cell is a switch.  A witness whose lower part reaches a
switch, and whose upper part leaves a switch, admits a walk with
exactly one transfer.  Every walk from the lower label to the upper
label has at least one transfer.
-/

namespace OrourkeSofa.TunnelPhase

open Relation
open OrourkeSofa.Remote
open OrourkeSofa.Remote.Discrete
open OrourkeSofa.RemoteGrid

variable {n : ℕ}

/-- A rotation cell that passes both labels. -/
def switchCell (S : Finset (Index n)) (j : Facet n) : Prop := lower S j ∧ upper S j

/-- The two labels agree exactly on the tube configurations.  The lower
label forces the span along the first elbow and the upper label forces
the span along the second one.  Each of the two gates is then automatic,
because the span of the other direction is already short. -/
theorem switch_iff (S : Finset (Index n)) (j : Facet n) :
    switchCell S j ↔ (slab S j 0 ∧ slab S j 2) := by
  constructor
  · intro h
    have h' : lower S j ∧ upper S j := h
    have hl : slab S j 2 ∧ ∀ a b c : S, gate j 0 b a ∨ gate j 1 a c := h'.1
    have hu : slab S j 0 ∧ ∀ a b c : S, gate j 2 a b ∨ gate j 1 c a := h'.2
    exact ⟨hu.1, hl.1⟩
  · intro h
    have h0 : slab S j 0 := h.1
    have h2 : slab S j 2 := h.2
    refine ⟨?_, ?_⟩
    · refine ⟨h2, ?_⟩
      intro a b c
      exact Or.inl (h0 b a)
    · refine ⟨h0, ?_⟩
      intro a b c
      exact Or.inl (h2 a b)

/-- The two labels agree exactly on the tube configurations, in the
continuous setting.  A rotation passes both elbows of the corridor if
and only if the body spans at most the width across the corridor and at
most the width along the first turn.  The middle phase of a passage is
therefore exactly the set of tube rotations. -/
theorem accepts_iff {I : Type*} (w : ℝ) (q : Q) (f : I → P) :
    accepts false w q f ∧ accepts true w q f ↔
      (Slab w (fun i => rot q (f i) 2) ∧ Slab w (fun i => rot q (f i) 0)) := by
  constructor
  · rintro ⟨hl, hu⟩
    have hl' : Slab w (fun i => rot q (f i) 2) ∧
        ∀ i j k, rot q (f j) 0 - rot q (f i) 0 ≤ w ∨
          rot q (f i) 1 - rot q (f k) 1 ≤ w := hl
    have hu' : Slab w (fun i => rot q (f i) 0) ∧
        ∀ i j k, rot q (f i) 2 - rot q (f j) 2 ≤ w ∨
          rot q (f k) 1 - rot q (f i) 1 ≤ w := hu
    exact ⟨hl'.1, hu'.1⟩
  · rintro ⟨hz, hx⟩
    have hx' : Slab w (fun i => rot q (f i) 0) := hx
    have hz' : Slab w (fun i => rot q (f i) 2) := hz
    refine ⟨⟨hz', ?_⟩, ⟨hx', ?_⟩⟩
    · intro i j k
      exact Or.inl (hx' j i)
    · intro i j k
      exact Or.inl (hz' i j)

/-- The relation on the retained vertices of one label. -/
def labelRel (S : Finset (Index n)) (l : Bool) (u v : Vertex S) : Prop :=
  edge S u v ∧ u.val.1 = l ∧ v.val.1 = l

/-- A walk in the labelled rotation graph.  The last index counts the
transfers between the two labels.  A walk is built by appending one
vertex at a time, so the count is the number of consecutive pairs with
different labels. -/
inductive Chain (S : Finset (Index n)) : Vertex S → Vertex S → ℕ → Prop
  | refl (v : Vertex S) : Chain S v v 0
  | step {u v w : Vertex S} {k : ℕ} :
      Chain S u v k → edge S v w → v.val.1 = w.val.1 → Chain S u w k
  | change {u v w : Vertex S} {k : ℕ} :
      Chain S u v k → edge S v w → v.val.1 ≠ w.val.1 → Chain S u w (k + 1)

/-- Concatenation of two walks adds the transfers. -/
theorem Chain.trans {u v w : Vertex S} {k l : ℕ} (h₁ : Chain S u v k) (h₂ : Chain S v w l) :
    Chain S u w (k + l) := by
  induction h₂ generalizing k with
  | refl => exact h₁
  | step hpre hedge heq ih =>
      exact Chain.step (ih h₁) hedge heq
  | change hpre hedge hne ih =>
      exact Chain.change (ih h₁) hedge hne

/-- A path that stays in one label has no transfer. -/
theorem Chain.of_reflTransGen {l : Bool} {u v : Vertex S}
    (h : ReflTransGen (labelRel S l) u v) : Chain S u v 0 := by
  induction h with
  | refl => exact Chain.refl u
  | tail hxy hyz ih =>
      refine Chain.step ih hyz.1 ?_
      exact hyz.2.1.trans hyz.2.2.symm

/-- A walk that leaves one label for the other has at least one
transfer. -/
theorem Chain.at_least_one {u v : Vertex S} {k : ℕ} (h : Chain S u v k)
    (hne : u.val.1 ≠ v.val.1) : 1 ≤ k := by
  induction h with
  | refl => exact (hne (Eq.refl _)).elim
  | step hpre hedge heq ih =>
      exact ih (fun h => hne (h.trans heq))
  | change hpre hedge hne' ih =>
      omega

/-- Two cells of one face touch each other. -/
theorem touches_self (j : Facet n) : touches j j := by
  intro k
  have h : lo j k ≤ hi j k := by
    simp only [lo, hi, radius]
    split <;> omega
  exact ⟨h, h⟩

/-- **One transfer at a tube configuration.**  Suppose that some rotation
cell fits the unit tube, that the lower label reaches that cell from the
entry, and that the upper label reaches the exit from that cell.  Then
the witness admits a walk with exactly one transfer, and the transfer
sits at a cell in which the material spans at most the tolerance in both
directions. -/
theorem one_transfer {S : Finset (Index n)} {j : Facet n} (hjb : switchCell S j)
    {start term : Vertex S}
    (hl : ReflTransGen (labelRel S false) start ⟨(false, j), hjb.1⟩)
    (hu : ReflTransGen (labelRel S true) ⟨(true, j), hjb.2⟩ term) :
    ∃ k, Chain S start term k ∧ k = 1 := by
  have hlow : Chain S start ⟨(false, j), hjb.1⟩ 0 := Chain.of_reflTransGen hl
  have hupp : Chain S ⟨(true, j), hjb.2⟩ term 0 := Chain.of_reflTransGen hu
  have hedge : edge S ⟨(false, j), hjb.1⟩ ⟨(true, j), hjb.2⟩ := touches_self j
  have hjump : Chain S ⟨(false, j), hjb.1⟩ ⟨(true, j), hjb.2⟩ 1 :=
    Chain.change (Chain.refl _) hedge Bool.false_ne_true
  refine ⟨1, ?_⟩
  have h₁ := hlow.trans hjump
  have h₂ := h₁.trans hupp
  exact ⟨by simpa using h₂, rfl⟩

#print axioms accepts_iff
#print axioms switch_iff
#print axioms Chain.trans
#print axioms Chain.of_reflTransGen
#print axioms Chain.at_least_one
#print axioms touches_self
#print axioms one_transfer

end OrourkeSofa.TunnelPhase
