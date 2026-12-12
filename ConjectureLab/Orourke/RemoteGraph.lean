module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Passing between the cell graph and continuous paths

The finite index type may contain several labels with the same cell.
The forward lemma uses a connected trace, without an a priori
parametrization. In the other direction a path within each cell lifts
by a continuous placement rule. Different lifts at a common rotation
may be joined by a feasible translation.
-/

@[expose] public section

namespace OrourkeSofa.RemoteGraph

open Set Relation

variable {X Y I J : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def Meets (C : I → Set X) (i j : I) : Prop := (C i ∩ C j).Nonempty

/-- Use this once for the body and once for the rotation trace.
Restrict I to the retained cells before applying the theorem. -/
theorem walk_of_cover [Finite I] (C : I → Set X) (hc : ∀ i, IsClosed (C i))
    {S : Set X} (hs : IsPreconnected S) (hcov : ∀ x ∈ S, ∃ i, x ∈ C i)
    {a b : I} (ha : (S ∩ C a).Nonempty) (hb : (S ∩ C b).Nonempty) :
    ReflTransGen (Meets C) a b := by
  classical
  let R : Set I := {i | ReflTransGen (Meets C) a i}
  let U := ⋃ i ∈ R, C i
  let V := ⋃ i ∈ Rᶜ, C i
  have hu : IsClosed U := R.toFinite.isClosed_biUnion (fun i _ => hc i)
  have hv : IsClosed V := Rᶜ.toFinite.isClosed_biUnion (fun i _ => hc i)
  have huv : S ⊆ U ∪ V := by
    intro x hx
    obtain ⟨i, hi⟩ := hcov x hx
    by_cases hr : i ∈ R
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,hr,hi⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,hr,hi⟩)
  by_contra h
  obtain ⟨p, hp, hap⟩ := ha
  obtain ⟨q, hq, hbq⟩ := hb
  have hpu : p ∈ U := mem_iUnion₂.mpr ⟨a, ReflTransGen.refl, hap⟩
  have hqv : q ∈ V := mem_iUnion₂.mpr ⟨b, h, hbq⟩
  obtain ⟨x, _, hxu, hxv⟩ := isPreconnected_closed_iff.mp hs U V hu hv huv
    ⟨p,hp,hpu⟩ ⟨q,hq,hqv⟩
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hxu
  obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hxv
  exact hj (ReflTransGen.tail hi ⟨x, hxi, hxj⟩)

omit [TopologicalSpace X] in
/-- Project a fine walk to parents without requiring injectivity. -/
theorem parent_walk (C : I → Set X) (D : J → Set X) (f : I → J)
    (h : ∀ i, C i ⊆ D (f i)) {a b : I} (hw : ReflTransGen (Meets C) a b) :
    ReflTransGen (Meets D) (f a) (f b) := by
  induction hw with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    obtain ⟨x,hb,hc⟩ := hbc
    exact ih.tail ⟨x,h b hb,h c hc⟩

/-- Each rotation cell can be lifted separately. Agreement on an
intersection is stronger than necessary, a path in the allowed set suffices. -/
theorem passage_of_walk (C : I → Set X) (D : Set Y) (g : I → X → Y)
    (hc : ∀ i, IsPathConnected (C i)) (hg : ∀ i, ContinuousOn (g i) (C i))
    (hd : ∀ i, g i '' C i ⊆ D)
    (hj : ∀ i j x, x ∈ C i → x ∈ C j → JoinedIn D (g i x) (g j x))
    {a b : I} (hw : ReflTransGen (Meets C) a b) {p q : X}
    (hp : p ∈ C a) (hq : q ∈ C b) : JoinedIn D (g a p) (g b q) := by
  have localPath (i : I) (x y : X) (hx : x ∈ C i) (hy : y ∈ C i) :
      JoinedIn D (g i x) (g i y) :=
    (((hc i).joinedIn x hx y hy).map (hg i)).mono (hd i)
  induction hw generalizing q with
  | refl => exact localPath _ _ _ hp hq
  | @tail b c _ hbc ih =>
    obtain ⟨x,hxb,hxc⟩ := hbc
    exact ((ih hxb).trans (hj b c x hxb hxc)).trans (localPath c x q hxc hq)

/-- No carries into the next digit. The index set consists of successful
word/root pairs. The base also exceeds the number of all pairs. -/
theorem leading_digit (T : Finset I) (s : I → ℕ) {A B : ℕ} (hB : T.card < B)
    (hmax : ∀ i ∈ T, s i ≤ A) (htop : ∃ i ∈ T, s i = A) :
    Nat.log B (∑ i ∈ T, B ^ s i) = A := by
  obtain ⟨i,hi,he⟩ := htop
  have hb : 0 < B := (Nat.zero_le _).trans_lt hB
  have hl : B ^ A ≤ ∑ j ∈ T, B ^ s j := by
    rw [← he]
    exact Finset.single_le_sum (f := fun j => B ^ s j) (fun j _ => Nat.zero_le _) hi
  have hu : (∑ j ∈ T, B ^ s j) < B ^ (A + 1) := by
    have h := Finset.sum_le_card_nsmul T (fun j => B ^ s j) (B ^ A)
      (fun j hj => Nat.pow_le_pow_right hb (hmax j hj))
    rw [smul_eq_mul] at h
    rw [pow_succ, Nat.mul_comm (B ^ A)]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right hB (pow_pos hb _))
  exact Nat.log_eq_of_pow_le_of_lt_pow hl hu

end OrourkeSofa.RemoteGraph
