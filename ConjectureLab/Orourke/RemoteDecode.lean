module

public import ConjectureLab.Orourke.RemoteCells

/-!
# Decoding finite witnesses in the actual corridor

Each accepted selection yields a compact connected solid, together
with an ordinary passage with a strong exit. We also define the finite
maximum and show that it is realized by a selection.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set Relation RemoteGraph

noncomputable section

variable {n : ℕ} {I J : Type} (G : SolidGrid n I) (R : RotationGrid n J)

def strongPassage (B : Set P) : Prop :=
  ∃ g h, entry B g ∧ exitArm B h ∧ (∀ p ∈ B, 1 ≤ rot h.1 p 2 + h.2 2) ∧
    JoinedIn (positions B) g h

lemma strongPassage.weaken {B : Set P} (h : strongPassage B) : passage B := by
  obtain ⟨g,k,hg,hk,_,h⟩ := h
  exact ⟨g,k,hg,hk,h⟩

lemma fill_cells (hn : 0 < n) (S : Set I) {q : Q} {j : J} (hj : q ∈ R.cell j) :
    (∀ l, accepts l (tol n) (R.center j) (G.sites S) →
      accepts l 1 q (pts (G.solid S))) ∧
    (tall (tol n) (R.center j) (G.sites S) → tall 1 q (pts (G.solid S))) := by
  have pick (p : G.raw S) : ∃ i : S, (p : P) ∈ G.cube i := mem_iUnion.mp p.property
  choose f hf using pick
  have dilate (p : G.solid S) : ∃ x : G.raw S, (p : P) = ratio n • (x : P) := by
    obtain ⟨x,hx,e⟩ := p.property
    exact ⟨⟨x,hx⟩,e.symm⟩
  choose g hg using dilate
  have h := transfer (a:=G.sites S) (b:=pts (G.raw S)) (w:=tol n) f (step_nonneg n)
    (R.inside j hj) (R.inside j (R.marked j)) (R.radius j q hj)
    (fun i => G.inside i (G.marked i)) (fun p => G.radius (f p) p (hf p))
  have k := factor (a:=pts (G.raw S)) (b:=pts (G.solid S)) (q:=q) g
    (ratio_nonneg n) (ratio_tol hn) hg
  exact ⟨fun l => (k.1 l) ∘ (h.1 l), k.2 ∘ h.2⟩

theorem decode [Finite I] (hn : 0 < n) {S : Set I} (hs : Valid G R S) :
    strongPassage (G.solid S) := by
  obtain ⟨hs,a,b,ha,ha',hb,hb',walk⟩ := hs
  have hc := G.solid_compact S
  have he := (G.solid_connected hs).nonempty
  have hi := G.solid_inside S
  have fit (v : Node G R S) (q : Q) (hq : q ∈ patch G R v) :
      accepts v.val.1 1 q (pts (G.solid S)) := (fill_cells G R hn S hq).1 _ v.property
  let lift := fun v : Node G R S => placement (G.solid S) v.val.1
  have inside (v : Node G R S) (q : Q) (hq : q ∈ patch G R v) :
      q ∈ face := R.inside v.val.2 hq
  have move : JoinedIn (positions (G.solid S)) (lift a north) (lift b (R.center b.val.2)) :=
    passage_of_walk (patch G R) _ lift (fun v => R.path v.val.2)
      (fun v => (placement_cont hc v.val.1).continuousOn)
      (by
        rintro v _ ⟨q,hq,rfl⟩
        exact place_fits hc he hi (inside v q hq) _ (fit v q hq))
      (fun u v q hu hv => switch hc he hi (inside u q hu) (fit u q hu) (fit v q hv))
      walk ha' (R.marked b.val.2)
  have endFits := fit b _ (R.marked b.val.2)
  dsimp only [lift] at move
  rw [ha,hb] at move
  rw [hb] at endFits
  obtain ⟨g,hg,pathIn⟩ := approach hc he hi north_face
  obtain ⟨k,hk,pathOut,hz⟩ := depart hc he (inside b _ (R.marked b.val.2)) endFits
    ((fill_cells G R hn S (R.marked b.val.2)).2 hb')
  exact ⟨g,k,hg,hk,hz,pathIn.trans (move.trans pathOut)⟩

lemma singleton_valid (i : I) : Valid G R {i} := by
  have ht : 0 ≤ tol n := by unfold tol; linarith [step_nonneg n]
  have diff (q : Q) (k : Fin 3) (a b : ({i} : Set I)) :
      rot q (G.sites {i} a) k - rot q (G.sites {i} b) k ≤ tol n := by
    rw [Subsingleton.elim a b, sub_self]
    exact ht
  obtain ⟨j,hj⟩ := R.cover north north_face
  let a : Node G R {i} :=
    ⟨(false,j),⟨diff _ 2,fun _ _ _ => Or.inl (diff _ 0 _ _)⟩⟩
  let b : Node G R {i} :=
    ⟨(true,j),⟨diff _ 0,fun _ _ _ => Or.inl (diff _ 2 _ _)⟩⟩
  refine ⟨⟨singleton_nonempty i,?_⟩,a,b,rfl,hj,rfl,diff _ 1, .single ⟨north,hj,hj⟩⟩
  intro x y
  rw [Subsingleton.elim x y]

def score (k : ℕ) : Prop := ∃ S, Valid G R S ∧ S.ncard = k

open Classical in
def best : ℕ := Nat.findGreatest (score G R) (Nat.card I)

lemma best_le : best G R ≤ Nat.card I := by
  classical
  exact Nat.findGreatest_le _

lemma le_best [Finite I] {S : Set I} (hs : Valid G R S) : S.ncard ≤ best G R := by
  classical
  exact Nat.le_findGreatest (P:=score G R) S.ncard_le_card ⟨S,hs,rfl⟩

lemma realize [Finite I] : ∃ S, Valid G R S ∧ S.ncard = best G R := by
  classical
  obtain ⟨i,_⟩ := G.cover 0 (by simp [box])
  exact Nat.findGreatest_spec (P:=score G R) (ncard_le_card {i})
    ⟨{i},singleton_valid G R i,rfl⟩

end
end OrourkeSofa.Remote
