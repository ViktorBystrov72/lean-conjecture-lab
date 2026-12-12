module

public import ConjectureLab.Orourke.RemoteSigns
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Passage lifting by propagation across the charts

Reachability in the signed pose space is constant along a matrix path.
Inside each chart, either sign gives a continuous lift, so reachability
and its complement are both open in the parameter interval. The proof
requires no regularity of the feasible set in pose space.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set Matrix Topology

noncomputable section

abbrev MatrixPose := Mat × P

section Local

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] [PreconnectedSpace X]

lemma propagate {I : Type} (U : I → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ t, ∃ i, t ∈ U i) (r : X → Prop)
    (hf : ∀ i s t, JoinedIn (U i) s t → r s → r t) {x : X} (hx : r x) (y : X) : r y := by
  let S := {t | r t}
  have he : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨i,hi⟩ := hc s
    have h : s ∈ pathComponentIn (U i) s := JoinedIn.refl hi
    exact Filter.mem_of_superset (((ho i).pathComponentIn s).mem_nhds h)
      (fun t ht => hf i s t ht hs)
  have hf' : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨i,hi⟩ := hc s
    have h : s ∈ pathComponentIn (U i) s := JoinedIn.refl hi
    refine Filter.mem_of_superset (((ho i).pathComponentIn s).mem_nhds h) ?_
    intro t ht hr
    exact hs (hf i t s (JoinedIn.symm ht) hr)
  have eq : S = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hf',he⟩ ⟨x,hx⟩
  change y ∈ S
  rw [eq]
  exact mem_univ y

end Local

def signed (b : Bool) (q : Q) := if b then q else -q

lemma signed_face (b : Bool) {q : Q} (h : q ∈ face) : signed b q ∈ face := by
  cases b
  · exact face_neg h
  · exact h

lemma signed_matrix (b : Bool) (q : Q) : matrixOf (signed b q) = matrixOf q := by
  cases b
  · exact matrix_neg _
  · rfl

lemma signed_cont (b : Bool) : Continuous (signed b) := by
  cases b
  · exact continuous_id.neg
  · exact continuous_id

variable {X : Type*} [TopologicalSpace X] (f : X → MatrixPose)

def chartSet (k : Fin 4) := {t | liftCol (f t).1 k k ≠ 0}

def sectionPose (k : Fin 4) (b : Bool) (t : X) : Pose :=
  (signed b (rep k (f t).1),(f t).2)

lemma chart_open (hf : Continuous f) (k : Fin 4) : IsOpen (chartSet f k) := by
  have hc := (continuous_apply k).comp ((lift_cont k).comp hf.fst)
  exact isOpen_ne_fun hc continuous_const

lemma section_cont (hf : Continuous f) (k : Fin 4) (b : Bool) :
    ContinuousOn (sectionPose f k b) (chartSet f k) := by
  have hr : ContinuousOn (fun t => rep k (f t).1) (chartSet f k) :=
    rep_cont hf.fst (fun _ ht => ht)
  exact ((signed_cont b).comp_continuousOn hr).prodMk hf.snd.continuousOn

theorem lift_reachability [LocallyPathConnectedSpace X] [PreconnectedSpace X]
    (hf : Continuous f) (hr : ∀ t, (f t).1 ∈ SO)
    (D : Set Pose) (hd : ∀ t q, q ∈ face → matrixOf q = (f t).1 → (q,(f t).2) ∈ D)
    (s t : X) {q₀ : Q} (h₀ : q₀ ∈ face) (he : matrixOf q₀ = (f s).1) :
    ∃ q ∈ face, matrixOf q = (f t).1 ∧ JoinedIn D (q₀,(f s).2) (q,(f t).2) := by
  let r := fun u => ∃ q ∈ face, matrixOf q = (f u).1 ∧ JoinedIn D (q₀,(f s).2) (q,(f u).2)
  have start : r s := ⟨q₀,h₀,he,.refl (hd s q₀ h₀ he)⟩
  refine propagate (chartSet f) (chart_open f hf) (fun u => some_chart (f u).1) r ?_ start t
  rintro k x y hw ⟨q,hq,hx,path⟩
  have h₁ : x ∈ chartSet f k := by simpa using hw.somePath_mem 0
  have h₂ : y ∈ chartSet f k := by simpa using hw.somePath_mem 1
  have hsign : ∃ b, signed b (rep k (f x).1) = q := by
    rcases rep_sign hq hx h₁ with e|e
    · exact ⟨true,e⟩
    · exact ⟨false,by simp [signed,e]⟩
  obtain ⟨b,hb⟩ := hsign
  have good (z : X) (hz : z ∈ chartSet f k) :
      signed b (rep k (f z).1) ∈ face ∧ matrixOf (signed b (rep k (f z).1)) = (f z).1 := by
    obtain ⟨a,c⟩ := rep_matrix (hr z) hz
    exact ⟨signed_face _ a,(signed_matrix _ _).trans c⟩
  refine ⟨_,(good y h₂).1,(good y h₂).2,path.trans ?_⟩
  have ex : sectionPose f k b x = (q,(f x).2) := by rw [sectionPose,hb]
  rw [← ex]
  refine (hw.map (section_cont f hf k b)).mono ?_
  rintro _ ⟨z,hz,rfl⟩
  exact hd z _ (good z hz).1 (good z hz).2

end
end OrourkeSofa.Remote
