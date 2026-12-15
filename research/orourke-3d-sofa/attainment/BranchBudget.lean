import ConjectureLab.Orourke.RemoteIntegers
import ConjectureLab.Orourke.RemoteGrid
import TunnelPhase

/-!
# The transfer budget of a dyadic branch

The attainment criterion of REMOTE_ATTAINMENT.md asks, for an unbounded
sequence of levels, for near maximal witnesses whose walks have a
bounded number of blocks at every resolution.  Uniform bounds on transfers
and on center-list lengths give such bounds.  The number of transfers
between the two labels is the part of the complexity that survives a
refinement of the grid, because the refinement of a level keeps the
label of every vertex.

This module records the facts about that number.  The number of
transfers of a list of labels is the number of changes of label in it,
a label preserving map of a list of labels keeps that number, a
concatenation of two lists of labels has at most one transfer more than
the two of them together, and a split of the labels into blocks with one
label each has at most as many transfers as blocks.  A projection of the
vertices of a walk that keeps the labels and the adjacency is a walk
with the same number of transfers, so the transfers of a walk and of
its image at the parent level agree.
-/

namespace OrourkeSofa.BranchBudget

open Relation
open OrourkeSofa.Remote
open OrourkeSofa.Remote.Discrete
open OrourkeSofa.RemoteGrid
open OrourkeSofa.TunnelPhase

variable {n : ℕ}

/-- The number of transfers of a list of labels, counted from a previous
label. -/
def transfersFrom {α : Type*} (π : α → Bool) (prev : Bool) : List α → ℕ
  | [] => 0
  | x :: rest => (if prev = π x then 0 else 1) + transfersFrom π (π x) rest

/-- The number of transfers of a list of labels: the number of
consecutive pairs with different labels. -/
def labelTransfers {α : Type*} (π : α → Bool) : List α → ℕ
  | [] => 0
  | x :: rest => transfersFrom π (π x) rest

/-- The label of the last element of a list of labels, with a default
for the empty list. -/
def lastLabel {α : Type*} (π : α → Bool) : List α → Bool
  | [] => false
  | x :: rest => match rest with
    | [] => π x
    | _ => lastLabel π rest

/-- A label preserving map of a list of labels keeps the number of
transfers. -/
theorem transfersFrom_map {α β : Type*} (π : α → Bool) (ρ : β → Bool)
    (f : α → β) (h : ∀ a, ρ (f a) = π a) (l : List α) :
    ∀ prev, transfersFrom ρ prev (l.map f) = transfersFrom π prev l := by
  induction l with
  | nil => intro prev; rfl
  | cons a l ih =>
      intro prev
      simp only [List.map_cons, transfersFrom]
      have h1 : transfersFrom ρ (ρ (f a)) (l.map f) = transfersFrom π (ρ (f a)) l := ih (ρ (f a))
      rw [h1]
      rw [h a]

/-- The number of transfers of a list of labels is kept by a label
preserving map of the list. -/
theorem labelTransfers_map {α β : Type*} (π : α → Bool) (ρ : β → Bool)
    (f : α → β) (h : ∀ a, ρ (f a) = π a) (l : List α) :
    labelTransfers ρ (l.map f) = labelTransfers π l := by
  cases l with
  | nil => rfl
  | cons a rest =>
      have h1 := transfersFrom_map π ρ f h rest (ρ (f a))
      simp only [List.map_cons, labelTransfers]
      rw [h1, h a]

/-- The transfers of a concatenation of two lists of labels. -/
theorem transfersFrom_append {α : Type*} (π : α → Bool) (prev : Bool)
    (l₁ l₂ : List α) (hl₁ : l₁ ≠ []) :
    transfersFrom π prev (l₁ ++ l₂) =
      transfersFrom π prev l₁ + transfersFrom π (lastLabel π l₁) l₂ := by
  induction l₁ generalizing prev with
  | nil => exact absurd hl₁ (by simp)
  | cons a l ih =>
      cases l with
      | nil =>
          simp only [List.cons_append, transfersFrom, lastLabel]
          rfl
      | cons b rest =>
          have hlast : lastLabel π (a :: b :: rest) = lastLabel π (b :: rest) := by
            rfl
          have h := ih (π a) (by simp)
          rw [List.cons_append]
          rw [show transfersFrom π prev (a :: ((b :: rest) ++ l₂)) =
            (if prev = π a then 0 else 1) + transfersFrom π (π a) ((b :: rest) ++ l₂) from rfl]
          rw [h]
          rw [show transfersFrom π prev (a :: b :: rest) =
            (if prev = π a then 0 else 1) + transfersFrom π (π a) (b :: rest) from rfl]
          rw [hlast]
          omega

/-- The transfers of a list of labels that starts with one element differ
from the transfers of the whole list by at most one. -/
theorem transfersFrom_le {α : Type*} (π : α → Bool) (prev : Bool)
    (x : α) (rest : List α) :
    transfersFrom π prev (x :: rest) ≤ labelTransfers π (x :: rest) + 1 := by
  simp only [transfersFrom, labelTransfers]
  by_cases h : prev = π x
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

/-- A concatenation of two lists of labels has at most one transfer more
than the two of them together. -/
theorem labelTransfers_append {α : Type*} (π : α → Bool) (l₁ l₂ : List α) :
    labelTransfers π (l₁ ++ l₂) ≤ labelTransfers π l₁ + labelTransfers π l₂ + 1 := by
  cases l₁ with
  | nil => simp [labelTransfers]
  | cons a rest =>
      cases l₂ with
      | nil => simp [labelTransfers]
      | cons b rest₂ =>
          have hle : transfersFrom π (lastLabel π rest) (b :: rest₂) ≤
              transfersFrom π (π b) rest₂ + 1 := by
            have h := transfersFrom_le π (lastLabel π rest) b rest₂
            simpa only [labelTransfers] using h
          have hrec : labelTransfers π (b :: rest₂) = transfersFrom π (π b) rest₂ := rfl
          have hrec2 : labelTransfers π (a :: rest) = transfersFrom π (π a) rest := rfl
          by_cases hrest : rest = []
          · subst hrest
            have h := transfersFrom_le π (π a) b rest₂
            have h' : transfersFrom π (π a) (b :: rest₂) ≤
                transfersFrom π (π b) rest₂ + 1 := by
              simpa only [labelTransfers] using h
            simp only [List.cons_append, List.nil_append]
            rw [show labelTransfers π (a :: (b :: rest₂)) =
              transfersFrom π (π a) (b :: rest₂) from rfl]
            rw [hrec, hrec2]
            omega
          · have h := transfersFrom_append π (π a) rest (b :: rest₂) hrest
            simp only [List.cons_append]
            rw [show labelTransfers π (a :: (rest ++ b :: rest₂)) =
              transfersFrom π (π a) (rest ++ b :: rest₂) from rfl]
            rw [h]
            rw [hrec, hrec2]
            omega

/-- A list of labels with one label has no transfer. -/
theorem labelTransfers_const {α : Type*} (π : α → Bool) {l : List α}
    (h : ∀ x ∈ l, ∀ y ∈ l, π x = π y) : labelTransfers π l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have ha : ∀ x ∈ l, π x = π a := by
        intro x hx
        exact h x (by simp [hx]) a (by simp)
      have hrest : ∀ x ∈ l, ∀ y ∈ l, π x = π y := by
        intro x hx y hy
        rw [ha x hx, ha y hy]
      cases l with
      | nil => rfl
      | cons b rest =>
          have hab : π a = π b := (ha b (by simp)).symm
          simp only [labelTransfers, transfersFrom]
          rw [ite_eq_left hab]
          have h1 := ih hrest
          simpa only [labelTransfers, zero_add] using h1

/-- A split of the labels of a walk into blocks with one label each has
at most as many transfers as blocks.  The blocks of the attainment
criterion have one label each, so the number of blocks bounds the
number of transfers from below. -/
theorem labelTransfers_le_blocks {α : Type*} (π : α → Bool) :
    ∀ (bs : List (List α)), (∀ b ∈ bs, b ≠ [] ∧ ∀ x ∈ b, ∀ y ∈ b, π x = π y) →
      labelTransfers π bs.flatten ≤ bs.length := by
  intro bs
  induction bs with
  | nil => intro h; simp [labelTransfers]
  | cons b bs ih =>
      intro h
      have hb : b ≠ [] ∧ ∀ x ∈ b, ∀ y ∈ b, π x = π y := h b (by simp)
      have hrest : ∀ c ∈ bs, c ≠ [] ∧ ∀ x ∈ c, ∀ y ∈ c, π x = π y := by
        intro c hc
        exact h c (by simp [hc])
      have hconcat : (b :: bs).flatten = b ++ bs.flatten := by
        simp [List.flatten]
      rw [hconcat]
      have hconst : labelTransfers π b = 0 := labelTransfers_const π hb.2
      have happ := labelTransfers_append π b bs.flatten
      rw [hconst] at happ
      have hrec := ih hrest
      have hlen : (b :: bs).length = bs.length + 1 := by simp
      omega

/-- A projection of the vertices of a walk into the vertices of another
selection that keeps the labels and the adjacency. -/
structure Proj {n n' : ℕ} {S : Finset (Index n)} {S' : Finset (Index n')}
    (π : Vertex S → Vertex S') : Prop where
  label : ∀ v, (π v).val.1 = v.val.1
  edge : ∀ {u v}, edge S u v → edge S' (π u) (π v)

/-- The projection of a walk is a walk with the same number of
transfers.  The refinement of a level maps every vertex to the parent
cell with the same label, and the parent cells of two touching cells
touch as well, so the projection of the refinement is such a
projection.  The transfers of a walk and of its image at the parent level
therefore agree. -/
theorem Chain.map {S : Finset (Index n)} {S' : Finset (Index n')}
    {π : Vertex S → Vertex S'} (hp : Proj (π := π)) {u v : Vertex S} {k : ℕ}
    (h : Chain S u v k) : Chain S' (π u) (π v) k := by
  induction h with
  | refl => exact Chain.refl _
  | step hpre hedge heq ih =>
      exact Chain.step ih (hp.edge hedge) (by
        calc (π _).val.1 = _ := hp.label _
          _ = _ := heq
          _ = (π _).val.1 := (hp.label _).symm)
  | change hpre hedge hne ih =>
      refine Chain.change ih (hp.edge hedge) ?_
      intro hc
      apply hne
      calc _ = (π _).val.1 := (hp.label _).symm
        _ = (π _).val.1 := hc
        _ = _ := hp.label _

#print axioms transfersFrom_map
#print axioms labelTransfers_map
#print axioms transfersFrom_append
#print axioms transfersFrom_le
#print axioms labelTransfers_append
#print axioms labelTransfers_const
#print axioms labelTransfers_le_blocks
#print axioms Chain.map

end OrourkeSofa.BranchBudget
