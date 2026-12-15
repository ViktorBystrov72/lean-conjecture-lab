import ConjectureLab.Orourke.RemoteLabelPaths
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-!
# Both switch boundaries are approached in the other reachability class

In a closed cover by two compact labels with path connected components,
failure of finite passage forces a color change on a limit of switches.
When large components are finite in number at each scale, the switches of
the opposite color can also be taken on either of the two boundaries.
-/

open Set Metric Relation Topology Filter

namespace OrourkeSofa.SwitchBoundary
open Labels

variable {X : Type*} [MetricSpace X]

def Large (A : Set X) (r : ℝ) : Set (Set X) :=
  {C | (∃ x ∈ A, C = connectedComponentIn A x) ∧
    ∃ y ∈ C, ∃ z ∈ C, r ≤ dist y z}

def NullFamily (A : Set X) := ∀ r : ℝ, 0 < r → (Large A r).Finite

def ConstantOnComponents (A : Set X) (c : X → Prop) :=
  ∀ x ∈ A, ∀ y ∈ connectedComponentIn A x, c x ↔ c y

def Edge (S A : Set X) := (S ∩ A) ∩ closure (S \ A)

def Switch (S A B : Set X) := S ∩ (A ∩ B)

lemma closed_component {A : Set X} (ha : IsCompact A) {p : X} (hp : p ∈ A) :
    IsClosed (connectedComponentIn A p) := by
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp ha
  rw [connectedComponentIn_eq_image hp]
  exact (isClosed_connectedComponent.isCompact.image continuous_subtype_val).isClosed

lemma small_near {A : Set X} {c : X → Prop} (ha : IsCompact A)
    (hn : NullFamily A) (hc : ConstantOnComponents A c) (p : X)
    {U : Set X} (hu : U ∈ 𝓝 p) :
    ∀ᶠ q in 𝓝 p, q ∈ A → ¬(c q ↔ c p) → connectedComponentIn A q ⊆ U := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hu
  let D := {C ∈ Large A (r/2) | p ∉ C}
  have fin : D.Finite := (hn (r/2) (by linarith)).subset (fun _ h => h.1)
  have closed : IsClosed (⋃ C ∈ D, C) := by
    apply fin.isClosed_biUnion
    rintro C ⟨⟨⟨x,hx,rfl⟩,_⟩,_⟩
    exact closed_component ha hx
  have out : p ∈ (⋃ C ∈ D, C)ᶜ := by
    intro hp
    obtain ⟨C, hC, h⟩ := mem_iUnion₂.mp hp
    exact hC.2 h
  filter_upwards [closed.isOpen_compl.mem_nhds out, ball_mem_nhds p (show 0 < r/2 by linarith)]
    with q hq hdist hA diff z hz
  have near : dist z q < r/2 := by
    by_contra! far
    have mem := mem_connectedComponentIn hA
    have big : connectedComponentIn A q ∈ Large A (r/2) :=
      ⟨⟨q,hA,rfl⟩,z,hz,q,mem,far⟩
    have miss : p ∉ connectedComponentIn A q := fun h => diff (hc q hA p h)
    exact hq (mem_iUnion₂.mpr ⟨_,⟨big,miss⟩,mem⟩)
  exact sub (mem_ball.mpr (by linarith [dist_triangle z q p,mem_ball.mp hdist]))

lemma touches {S A : Set X} (hs : IsCompact S) (conn : IsPreconnected S)
    (ha : IsClosed A) (out : (S \ A).Nonempty) {q : X} (hq : q ∈ S ∩ A) :
    ∃ z ∈ Edge S A, z ∈ connectedComponentIn A q := by
  by_contra! fail
  obtain ⟨U,V,hu,hv,uv,disj,gu,fv⟩ :=
    split_label (hs.inter_right ha) (isClosed_singleton (x := q))
      (isClosed_closure (s := S \ A)) (by
        intro x _ hx y hy hg same
        obtain rfl : x = q := hx
        exact fail y ⟨hy,hg⟩ (connectedComponentIn_mono _ inter_subset_right same))
  have cov : S ⊆ U ∪ (V ∪ closure (S \ A)) := by
    intro x hx
    by_cases mem : x ∈ A
    · have h : x ∈ U ∪ V := uv.symm ▸ (show x ∈ S ∩ A from ⟨hx,mem⟩)
      exact h.imp_right Or.inl
    · exact Or.inr (Or.inr (subset_closure ⟨hx,mem⟩))
  have empty : S ∩ (U ∩ (V ∪ closure (S \ A))) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro x ⟨_,xu,xv|xg⟩
    · exact disjoint_left.mp disj xu xv
    · exact disjoint_left.mp gu xg xu
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp conn _ _ hu
      (hv.union isClosed_closure) cov empty with left|right
  · obtain ⟨z,hz⟩ := out
    exact disjoint_left.mp gu (subset_closure hz) (left hz.1)
  · have q' : q ∈ U ∪ V := uv.symm ▸ hq
    have qU := q'.resolve_right (disjoint_left.mp fv (mem_singleton q))
    exact (right hq.1).elim (disjoint_left.mp disj qU)
      (fun qg => disjoint_left.mp gu qg qU)

lemma bad_color {K : Set X} (hk : IsClosed K) (c : X → Prop)
    (bad : ¬ IsClosed {q | q ∈ K ∧ c q}) :
    ∃ p ∈ K, p ∈ closure {q | q ∈ K ∧ ¬ (c q ↔ c p)} := by
  by_contra! safe
  apply bad
  apply isClosed_of_closure_subset
  intro p h
  have mem : p ∈ K := by
    refine closure_minimal ?_ hk h
    exact fun _ h' => h'.1
  refine ⟨mem,?_⟩
  by_contra no
  refine safe p mem (closure_mono ?_ h)
  exact fun _ h' => ⟨h'.1,Or.inl ⟨h'.2,no⟩⟩

lemma limit_switch {A B S : Set X} {x y : X} (ha : IsCompact A) (hb : IsCompact B)
    (a : Good A) (b : Good B) (hs : IsClosed S) (conn : IsPreconnected S)
    (sub : S ⊆ A ∪ B) (hx : x ∈ S) (hy : y ∈ S) (failure : ¬ chain A B x y) :
    ∃ p ∈ Switch S A B, p ∈ closure {q | q ∈ Switch S A B ∧
      ¬(chain A B x q ↔ chain A B x p)} := by
  have hk : IsClosed (Switch S A B) := hs.inter (ha.isClosed.inter hb.isClosed)
  by_cases yes : IsClosed {q | q ∈ Switch S A B ∧ chain A B x q}
  · have no : ¬ IsClosed {q | q ∈ Switch S A B ∧ ¬chain A B x q} :=
      fun h => failure (chain_of_closed_parts ha hb a b conn sub hx hy yes h)
    obtain ⟨p,hp,lim⟩ := bad_color hk (fun q => ¬chain A B x q) no
    refine ⟨p,hp,closure_mono ?_ lim⟩
    exact fun _ h => ⟨h.1,fun e => h.2 (not_congr e)⟩
  · exact bad_color hk (chain A B x) yes

lemma boundary_limit {S A : Set X} {p : X} {c : X → Prop}
    (hs : IsCompact S) (conn : IsPreconnected S) (ha : IsCompact A)
    (hn : NullFamily A) (hc : ConstantOnComponents A c)
    (out : (S \ A).Nonempty)
    (lim : p ∈ closure {q | q ∈ S ∩ A ∧ ¬(c q ↔ c p)}) :
    p ∈ closure {q | q ∈ Edge S A ∧ ¬(c q ↔ c p)} := by
  apply mem_closure_iff_nhds.mpr
  intro U hu
  have near := small_near ha hn hc p hu
  obtain ⟨q,hq,mem,bad⟩ := mem_closure_iff_nhds.mp lim _ near
  obtain ⟨z,hz,comp⟩ := touches hs conn ha.isClosed out mem
  exact ⟨z,hq mem.2 bad comp,hz,fun e => bad ((hc q mem.2 z comp).trans e)⟩

theorem both_boundaries {A B S : Set X} {x y : X} (ha : IsCompact A) (hb : IsCompact B)
    (a : Good A) (b : Good B) (na : NullFamily A) (nb : NullFamily B)
    (hs : IsCompact S) (conn : IsPreconnected S) (sub : S ⊆ A ∪ B)
    (hx : x ∈ S) (hy : y ∈ S) (failure : ¬ chain A B x y) :
    ∃ p ∈ Switch S A B,
       p ∈ closure {q | q ∈ Edge S A ∧ ¬(chain A B x q ↔ chain A B x p)} ∧
       p ∈ closure {q | q ∈ Edge S B ∧ ¬(chain A B x q ↔ chain A B x p)} := by
  have outA : (S \ A).Nonempty := by
    by_contra fail
    have subA : S ⊆ A := fun _ h => Classical.byContradiction (fun n => fail ⟨_,h,n⟩)
    exact failure (.single (Or.inl (a x (subA hx) y (subA hy)
      (conn.subset_connectedComponentIn hx subA hy))))
  have outB : (S \ B).Nonempty := by
    by_contra fail
    have subB : S ⊆ B := fun _ h => Classical.byContradiction (fun n => fail ⟨_,h,n⟩)
    exact failure (.single (Or.inr (b x (subB hx) y (subB hy)
      (conn.subset_connectedComponentIn hx subB hy))))
  obtain ⟨p,hp,lim⟩ := limit_switch ha hb a b hs.isClosed conn sub hx hy failure
  have ca : ConstantOnComponents A (chain A B x) := by
    intro q hq z hz
    have j := a q hq z (connectedComponentIn_subset _ _ hz) hz
    exact ⟨fun h => h.tail (Or.inl j),fun h => h.tail (Or.inl j.symm)⟩
  have cb : ConstantOnComponents B (chain A B x) := by
    intro q hq z hz
    have j := b q hq z (connectedComponentIn_subset _ _ hz) hz
    exact ⟨fun h => h.tail (Or.inr j),fun h => h.tail (Or.inr j.symm)⟩
  refine ⟨p,hp,boundary_limit hs conn ha na ca outA ?_,boundary_limit hs conn hb nb cb outB ?_⟩
  · refine closure_mono ?_ lim
    exact fun _ h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩
  · refine closure_mono ?_ lim
    exact fun _ h => ⟨⟨h.1.1,h.1.2.2⟩,h.2⟩

#print axioms both_boundaries

end OrourkeSofa.SwitchBoundary
