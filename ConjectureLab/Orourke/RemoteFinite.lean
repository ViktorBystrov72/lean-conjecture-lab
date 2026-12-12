module

public import ConjectureLab.Orourke.RemoteRefinement

/-!
# Executable finite reachability

Each iteration retains the reached set and adds all its neighbours.
A strict expansion adds at least one vertex. A stationary step gives
the full transitive closure from the chosen start.
-/

@[expose] public section

namespace OrourkeSofa.Remote.FiniteSearch

open Relation

variable {X : Type} [Fintype X] [DecidableEq X]
  (E : X → X → Prop) [DecidableRel E]

def expand (S : Finset X) : Finset X :=
  S ∪ Finset.univ.filter (fun y => ∃ x ∈ S, E x y)

lemma mem_expand {S : Finset X} {y : X} :
    y ∈ expand E S ↔ y ∈ S ∨ ∃ x ∈ S, E x y := by
  simp [expand]

lemma increasing (S : Finset X) : S ⊆ expand E S := fun _ hx => (mem_expand E).mpr (Or.inl hx)

def flood (x : X) : ℕ → Finset X
  | 0 => {x}
  | k+1 => expand E (flood x k)

lemma contains (x : X) (k : ℕ) : x ∈ flood E x k := by
  induction k with
  | zero => simp [flood]
  | succ k ih => exact increasing E _ ih

lemma size_or_fixed (x : X) (k : ℕ) :
    k < (flood E x k).card ∨ expand E (flood E x k) = flood E x k := by
  induction k with
  | zero => simp [flood]
  | succ k ih =>
    by_cases h : expand E (flood E x k) = flood E x k
    · right
      rw [flood,h,h]
    · have h₁ := ih.resolve_right h
      have h₂ : flood E x k ⊂ expand E (flood E x k) :=
        ⟨increasing E _,fun ht => h (Finset.Subset.antisymm ht (increasing E _))⟩
      exact Or.inl (Nat.lt_of_le_of_lt h₁ (Finset.card_lt_card h₂))

lemma fixed (x : X) : expand E (flood E x (Fintype.card X)) = flood E x (Fintype.card X) :=
  (size_or_fixed E x _).resolve_left (not_lt.mpr (Finset.card_le_univ _))

lemma flood_sound (x : X) (k : ℕ) {y : X} (hy : y ∈ flood E x k) : ReflTransGen E x y := by
  induction k generalizing y with
  | zero =>
    simp only [flood,Finset.mem_singleton] at hy
    subst y
    exact .refl
  | succ k ih =>
    rw [flood,mem_expand] at hy
    rcases hy with hy|⟨z,hz,hzy⟩
    · exact ih hy
    · exact (ih hz).tail hzy

lemma flood_complete {x y : X} (hw : ReflTransGen E x y) : y ∈ flood E x (Fintype.card X) := by
  induction hw with
  | refl => exact contains E _ _
  | tail _ h ih =>
    rw [← fixed E x,mem_expand]
    exact Or.inr ⟨_,ih,h⟩

def reachable (x y : X) := y ∈ flood E x (Fintype.card X)

instance decReachable (x y : X) : Decidable (reachable E x y) := by
  unfold reachable
  infer_instance

theorem reachable_iff {x y : X} : reachable E x y ↔ ReflTransGen E x y :=
  ⟨flood_sound E x _,flood_complete E⟩

end OrourkeSofa.Remote.FiniteSearch
