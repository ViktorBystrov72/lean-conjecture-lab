import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Topology.Separation.Regular

set_option linter.style.haveILetI false

namespace OrourkeSofa

open Set
open Filter
open Topology

/-- In a compact Hausdorff space, two closed sets whose points lie in distinct
connected components can be separated by one clopen set. The proof uses the
clopen-neighborhood characterization of components and two finite subcovers. -/
theorem compact_closed_sets_separated_by_clopen
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A D : Set X} (hA : IsClosed A) (hD : IsClosed D)
    (hcomponents : ∀ a ∈ A, ∀ d ∈ D, d ∉ connectedComponent a) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ Disjoint D U := by
  classical
  let Neighborhood (a : X) := {V : Set X // IsClopen V ∧ a ∈ V}
  have hDcompact : IsCompact D := hD.isCompact
  have hAcompact : IsCompact A := hA.isCompact
  have finiteNeighborhoods (a : X) (ha : a ∈ A) :
      ∃ t : Finset (Neighborhood a), D ⊆ ⋃ i ∈ t, (i.1)ᶜ := by
    have hcover : D ⊆ ⋃ i : Neighborhood a, (i.1)ᶜ := by
      intro d hd
      have hnot : d ∉ connectedComponent a := hcomponents a ha d hd
      rw [connectedComponent_eq_iInter_isClopen a] at hnot
      simp only [mem_iInter, not_forall] at hnot
      rcases hnot with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨i, hi⟩
    exact hDcompact.elim_finite_subcover
      (fun i : Neighborhood a => (i.1)ᶜ)
      (fun i => i.2.1.1.isOpen_compl) hcover
  choose t ht using finiteNeighborhoods
  let V (a : X) (ha : a ∈ A) : Set X := ⋂ i ∈ t a ha, i.1
  have hVclopen (a : X) (ha : a ∈ A) : IsClopen (V a ha) := by
    exact isClopen_biInter_finset fun i hi => i.2.1
  have hVcontains (a : X) (ha : a ∈ A) : a ∈ V a ha := by
    simp only [V, mem_iInter]
    intro i hi
    exact i.2.2
  have hVmisses (a : X) (ha : a ∈ A) : Disjoint D (V a ha) := by
    apply disjoint_left.mpr
    intro d hd hV
    have hfinite := ht a ha hd
    rcases mem_iUnion₂.mp hfinite with ⟨i, hi, hcomplement⟩
    have hmember : d ∈ ⋂ i ∈ t a ha, i.1 := by simpa [V] using hV
    have hmember' : d ∈ i.1 := (mem_iInter₂.mp hmember) i hi
    exact hcomplement hmember'
  let Index := {a : X // a ∈ A}
  let cover (i : Index) : Set X := V i.1 i.2
  have hAcovered : A ⊆ ⋃ i : Index, cover i := by
    intro a ha
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, hVcontains a ha⟩
  obtain ⟨finiteCover, hfiniteCover⟩ :=
    hAcompact.elim_finite_subcover cover
      (fun i => (hVclopen i.1 i.2).2) hAcovered
  let U : Set X := ⋃ i ∈ finiteCover, cover i
  have hUclopen : IsClopen U := by
    exact isClopen_biUnion_finset fun i hi => hVclopen i.1 i.2
  have hAinU : A ⊆ U := by
    intro a ha
    have h := hfiniteCover ha
    rcases mem_iUnion₂.mp h with ⟨i, hi, hmem⟩
    exact mem_iUnion₂.mpr ⟨i, hi, hmem⟩
  have hDdisjoint : Disjoint D U := by
    apply disjoint_left.mpr
    intro d hd hU
    rcases mem_iUnion₂.mp hU with ⟨i, hi, hmem⟩
    exact (disjoint_left.mp (hVmisses i.1 i.2) hd hmem)
  exact ⟨U, hUclopen, hAinU, hDdisjoint⟩

/-- If a compact connected body is the union of two disjoint closed wings and
a closed compact core, then some connected component of the core meets both
wings. Otherwise a clopen separation of the core extends to a separation of
the whole body. -/
theorem compact_connected_core_component_meets_wings
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {B C L R : Set X}
    (hBclosed : IsClosed B) (hBconnected : IsConnected B)
    (hCcompact : IsCompact C)
    (hLclosed : IsClosed L) (hRclosed : IsClosed R)
    (hdecomp : B = (L ∪ C) ∪ R) (hLR : Disjoint L R)
    (hLnonempty : L.Nonempty) (hRnonempty : R.Nonempty) :
    ∃ a b, a ∈ L ∩ C ∧ b ∈ R ∩ C ∧ b ∈ connectedComponentIn C a := by
  classical
  let Y := {x : X // x ∈ C}
  let A : Set Y := {x | x.1 ∈ L}
  let D : Set Y := {x | x.1 ∈ R}
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp hCcompact
  letI : T2Space Y := inferInstance
  have hAclosed : IsClosed A := hLclosed.preimage continuous_subtype_val
  have hDclosed : IsClosed D := hRclosed.preimage continuous_subtype_val
  have hAcompact : IsCompact A := hAclosed.isCompact
  have hDcompact : IsCompact D := hDclosed.isCompact
  by_contra hno
  have hcomponents :
      ∀ a ∈ A, ∀ b ∈ D, b ∉ connectedComponent a := by
    intro a ha b hb hbc
    apply hno
    refine ⟨a.1,b.1,?_,?_,?_⟩
    · exact ⟨ha,a.2⟩
    · exact ⟨hb,b.2⟩
    rw [connectedComponentIn_eq_image a.2]
    exact ⟨b,hbc,rfl⟩
  obtain ⟨U,hUclopen,hAinU,hDdisjoint⟩ :=
    compact_closed_sets_separated_by_clopen hAclosed hDclosed hcomponents
  let W : Set X := Subtype.val '' U
  let Wbar : Set X := Subtype.val '' Uᶜ
  have hUcompact : IsCompact U := hUclopen.1.isCompact
  have hUbarCompact : IsCompact Uᶜ := (IsClopen.compl hUclopen).1.isCompact
  have hWclosed : IsClosed W := (hUcompact.image continuous_subtype_val).isClosed
  have hWbarClosed : IsClosed Wbar :=
    (hUbarCompact.image continuous_subtype_val).isClosed
  have hWsubset : W ⊆ C := by
    rintro x ⟨y,hy,rfl⟩
    exact y.2
  have hWbarSubset : Wbar ⊆ C := by
    rintro x ⟨y,hy,rfl⟩
    exact y.2
  have hLtoW : L ∩ C ⊆ W := by
    rintro x ⟨hxL,hxC⟩
    have hxU : (⟨x,hxC⟩ : Y) ∈ U := hAinU hxL
    exact ⟨⟨x,hxC⟩,hxU,rfl⟩
  have hRtoWbar : R ∩ C ⊆ Wbar := by
    rintro x ⟨hxR,hxC⟩
    have hxD : (⟨x,hxC⟩ : Y) ∈ D := hxR
    have hxNotU : (⟨x,hxC⟩ : Y) ∉ U :=
      (disjoint_left.mp hDdisjoint) hxD
    exact ⟨⟨x,hxC⟩,hxNotU,rfl⟩
  have hWWbar : Disjoint W Wbar := by
    apply disjoint_left.mpr
    rintro x ⟨a,ha,rfl⟩ ⟨b,hb,hval⟩
    have hab : a=b := Subtype.ext hval.symm
    subst b
    exact hb ha
  let P : Set X := L ∪ W
  let Q : Set X := R ∪ Wbar
  have hPclosed : IsClosed P := hLclosed.union hWclosed
  have hQclosed : IsClosed Q := hRclosed.union hWbarClosed
  have hPQ : Disjoint P Q := by
    apply disjoint_left.mpr
    intro x hxP hxQ
    rcases hxP with hxL | hxW <;> rcases hxQ with hxR | hxWbar
    · exact (disjoint_left.mp hLR) hxL hxR
    · have hxC : x ∈ C := hWbarSubset hxWbar
      exact (disjoint_left.mp hWWbar) (hLtoW ⟨hxL,hxC⟩) hxWbar
    · have hxC : x ∈ C := hWsubset hxW
      exact (disjoint_left.mp hWWbar) hxW (hRtoWbar ⟨hxR,hxC⟩)
    · exact (disjoint_left.mp hWWbar) hxW hxWbar
  have hPQcover : B ⊆ P ∪ Q := by
    intro x hxB
    rw [hdecomp] at hxB
    rcases hxB with hxLC | hxR
    · rcases hxLC with hxL | hxCore
      · exact Or.inl (Or.inl hxL)
      · by_cases hxU : (⟨x,hxCore⟩ : Y) ∈ U
        · exact Or.inl (Or.inr ⟨⟨x,hxCore⟩,hxU,rfl⟩)
        · exact Or.inr (Or.inr ⟨⟨x,hxCore⟩,hxU,rfl⟩)
    · exact Or.inr (Or.inl hxR)
  have hpre := hBconnected.2
  have hchoice :=
    (isPreconnected_iff_subset_of_fully_disjoint_closed hBclosed).mp hpre
      P Q hPclosed hQclosed hPQcover hPQ
  rcases hchoice with hBP | hBQ
  · obtain ⟨x,hxR⟩ := hRnonempty
    have hxB : x ∈ B := by rw [hdecomp]; exact Or.inr hxR
    have hxQ : x ∈ Q := Or.inl hxR
    exact (disjoint_left.mp hPQ) (hBP hxB) hxQ
  · obtain ⟨x,hxL⟩ := hLnonempty
    have hxB : x ∈ B := by rw [hdecomp]; exact Or.inl (Or.inl hxL)
    have hxP : x ∈ P := Or.inl hxL
    exact (disjoint_left.mp hPQ) hxP (hBQ hxB)

abbrev K4Point := ℝ × (ℝ × ℝ)

def k4LowerClosure : Set K4Point :=
  Set.Iic (0:ℝ) ×ˢ (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)

def k4CoreRegion : Set K4Point :=
  Set.Icc (0:ℝ) 1 ×ˢ (Set.Icc (0:ℝ) 6 ×ˢ Set.Icc (0:ℝ) 1)

def k4UpperClosure : Set K4Point :=
  Set.Icc (0:ℝ) 1 ×ˢ (Set.Icc (5:ℝ) 6 ×ˢ Set.Ici (1:ℝ))

def k4LowerStrictWing : Set K4Point :=
  Set.Iio (0:ℝ) ×ˢ (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)

def k4UpperStrictWing : Set K4Point :=
  Set.Icc (0:ℝ) 1 ×ˢ (Set.Icc (5:ℝ) 6 ×ˢ Set.Ioi (1:ℝ))

def k4LowerWall : Set K4Point :=
  ({0} : Set ℝ) ×ˢ (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)

def k4UpperWall : Set K4Point :=
  Set.Icc (0:ℝ) 1 ×ˢ (Set.Icc (5:ℝ) 6 ×ˢ ({1} : Set ℝ))

def k4CorridorRegion : Set K4Point :=
  (k4LowerClosure ∪ k4CoreRegion) ∪ k4UpperClosure

theorem isClosed_k4CorridorRegion : IsClosed k4CorridorRegion := by
  exact (isClosed_Iic.prod (isClosed_Icc.prod isClosed_Icc)).union
    (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)) |>.union
      (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Ici))

/-- A connected body inside the exact K4 corridor that protrudes strictly into
both exterior arms contains an ordered pair of core wall contacts. The two
points lie in one connected component of the core. -/
theorem compact_connected_body_has_k4_ordered_core_contacts
    {body : Set K4Point}
    (hbodyCompact : IsCompact body) (hbodyConnected : IsConnected body)
    (hcorridor : body ⊆ (k4LowerClosure ∪ k4CoreRegion) ∪ k4UpperClosure)
    (hlower : (body ∩ k4LowerStrictWing).Nonempty)
    (hupper : (body ∩ k4UpperStrictWing).Nonempty) :
    ∃ a b, a ∈ body ∧ b ∈ body ∧ a ∈ k4LowerWall ∧ b ∈ k4UpperWall ∧
      b ∈ connectedComponentIn (body ∩ k4CoreRegion) a := by
  let lower : Set K4Point := body ∩ k4LowerClosure
  let core : Set K4Point := body ∩ k4CoreRegion
  let upper : Set K4Point := body ∩ k4UpperClosure
  have hbodyClosed : IsClosed body := hbodyCompact.isClosed
  have hlowerClosed : IsClosed lower := hbodyClosed.inter
    (isClosed_Iic.prod (isClosed_Icc.prod isClosed_Icc))
  have hupperClosed : IsClosed upper := hbodyClosed.inter
    (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Ici))
  have hcoreCompact : IsCompact core := hbodyCompact.inter_right
    (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc))
  have hdecomp : body = (lower ∪ core) ∪ upper := by
    ext q
    constructor
    · intro hq
      have hqCorridor := hcorridor hq
      rcases hqCorridor with hqLC | hqUpper
      · rcases hqLC with hqLower | hqCore
        · exact Or.inl (Or.inl ⟨hq,hqLower⟩)
        · exact Or.inl (Or.inr ⟨hq,hqCore⟩)
      · exact Or.inr ⟨hq,hqUpper⟩
    · intro hq
      rcases hq with hqLC | hqUpper
      · rcases hqLC with hqLower | hqCore
        · exact hqLower.1
        · exact hqCore.1
      · exact hqUpper.1
  have hdisjoint : Disjoint lower upper := by
    apply disjoint_left.mpr
    intro q hqLower hqUpper
    simp [lower,k4LowerClosure,upper,k4UpperClosure] at hqLower hqUpper
    have hlowY : q.2.1 ≤ 1 := (Prod.mk_le_mk.mp hqLower.2.2.2).1
    have huppY : 5 ≤ q.2.1 := hqUpper.2.2.1.1
    linarith
  have hlowerNonempty : lower.Nonempty := by
    obtain ⟨q,hq⟩ := hlower
    rcases hq with ⟨hqBody,hqWing⟩
    have hqClosure : q ∈ k4LowerClosure := by
      simp [k4LowerStrictWing,k4LowerClosure] at hqWing ⊢
      exact ⟨by linarith [hqWing.1],hqWing.2.1,hqWing.2.2⟩
    exact ⟨q,hqBody,hqClosure⟩
  have hupperNonempty : upper.Nonempty := by
    obtain ⟨q,hq⟩ := hupper
    rcases hq with ⟨hqBody,hqWing⟩
    have hqClosure : q ∈ k4UpperClosure := by
      simp [k4UpperStrictWing,k4UpperClosure] at hqWing ⊢
      exact ⟨hqWing.1,hqWing.2.1,by linarith [hqWing.2.2]⟩
    exact ⟨q,hqBody,hqClosure⟩
  obtain ⟨a,b,haLowerCore,hbUpperCore,hbComponent⟩ :=
    compact_connected_core_component_meets_wings hbodyClosed hbodyConnected
      hcoreCompact hlowerClosed hupperClosed hdecomp hdisjoint
      hlowerNonempty hupperNonempty
  have haBody : a ∈ body := haLowerCore.1.1
  have hbBody : b ∈ body := hbUpperCore.1.1
  have haLower : a ∈ k4LowerClosure := haLowerCore.1.2
  have haCore : a ∈ k4CoreRegion := haLowerCore.2.2
  have hbUpper : b ∈ k4UpperClosure := hbUpperCore.1.2
  have hbCore : b ∈ k4CoreRegion := hbUpperCore.2.2
  have haWall : a ∈ k4LowerWall := by
    simp [k4LowerClosure,k4CoreRegion,k4LowerWall] at haLower haCore ⊢
    have hax0 : 0 ≤ a.1 := (Prod.mk_le_mk.mp haCore.1).1
    exact ⟨le_antisymm haLower.1 hax0,haLower.2.1,haLower.2.2⟩
  have hbWall : b ∈ k4UpperWall := by
    simp [k4UpperClosure,k4CoreRegion,k4UpperWall] at hbUpper hbCore ⊢
    have hbCoreUpper := Prod.mk_le_mk.mp hbCore.2
    have hbZupper : b.2.2 ≤ 1 := (Prod.mk_le_mk.mp hbCoreUpper.2).2
    exact ⟨hbUpper.1,hbUpper.2.1,le_antisymm hbZupper hbUpper.2.2⟩
  refine ⟨a,b,haBody,hbBody,haWall,hbWall,?_⟩
  simpa [core] using hbComponent

private theorem compact_motion_closed_contact_limit
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] {body : Set X} (hbody : IsCompact body)
    {times : ℕ → ℝ} {t0 : ℝ}
    (htimes : Filter.Tendsto times Filter.atTop (nhds t0))
    (motion : ℝ × X → Y) (hmotion : Continuous motion)
    (target : Set Y) (htarget : IsClosed target)
    (points : ℕ → X) (hpoints : ∀ n, points n ∈ body)
    (hcontacts : ∀ n, motion (times n, points n) ∈ target) :
    ∃ point ∈ body, motion (t0, point) ∈ target := by
  obtain ⟨point, hpoint, subsequence, hsubsequence, hpointLimit⟩ :=
    hbody.tendsto_subseq hpoints
  have htimeLimit : Tendsto (fun n => times (subsequence n)) atTop (nhds t0) :=
    htimes.comp hsubsequence.tendsto_atTop
  have hpairLimit :
      Tendsto (fun n => (times (subsequence n), points (subsequence n)))
        atTop (nhds (t0, point)) :=
    htimeLimit.prodMk_nhds hpointLimit
  have hmotionLimit :
      Tendsto (fun n => motion (times (subsequence n), points (subsequence n)))
        atTop (nhds (motion (t0, point))) :=
    hmotion.tendsto (t0, point) |>.comp hpairLimit
  have hfrequently :
      ∀ᶠ n : ℕ in atTop,
        motion (times (subsequence n), points (subsequence n)) ∈ target :=
    Filter.Eventually.of_forall (fun n => hcontacts (subsequence n))
  exact ⟨point,hpoint,htarget.mem_of_tendsto hmotionLimit hfrequently⟩

/-- At any fixed pose of a compact connected body, strict protrusions into both
K4 exterior arms force an ordered wall-contact pair in one component of the
world core. -/
theorem continuous_k4_strict_pose_has_ordered_contacts
    {X : Type*} [TopologicalSpace X]
    {body : Set X} (hbodyCompact : IsCompact body)
    (hbodyConnected : IsConnected body)
    (time : ℝ) (motion : ℝ × X → K4Point) (hmotion : Continuous motion)
    (hcorridor : ∀ x, x ∈ body → motion (time,x) ∈ k4CorridorRegion)
    (hlower : ∃ x ∈ body, motion (time,x) ∈ k4LowerStrictWing)
    (hupper : ∃ x ∈ body, motion (time,x) ∈ k4UpperStrictWing) :
    ∃ a b, a ∈ body ∧ b ∈ body ∧
      motion (time,a) ∈ k4LowerWall ∧ motion (time,b) ∈ k4UpperWall ∧
      motion (time,b) ∈
        connectedComponentIn (((fun x => motion (time,x)) '' body) ∩ k4CoreRegion)
          (motion (time,a)) := by
  let pose : X → K4Point := fun x => motion (time,x)
  have hposeContinuous : Continuous pose := by
    exact hmotion.comp (continuous_const.prodMk continuous_id)
  let image : Set K4Point := pose '' body
  have hImageCompact : IsCompact image := hbodyCompact.image hposeContinuous
  have hImageConnected : IsConnected image :=
    hbodyConnected.image pose hposeContinuous.continuousOn
  have hImageCorridor : image ⊆ k4CorridorRegion := by
    rintro q ⟨x,hx,rfl⟩
    exact hcorridor x hx
  have hImageLower : (image ∩ k4LowerStrictWing).Nonempty := by
    obtain ⟨x,hxBody,hxWing⟩ := hlower
    exact ⟨pose x,⟨⟨x,hxBody,rfl⟩,hxWing⟩⟩
  have hImageUpper : (image ∩ k4UpperStrictWing).Nonempty := by
    obtain ⟨x,hxBody,hxWing⟩ := hupper
    exact ⟨pose x,⟨⟨x,hxBody,rfl⟩,hxWing⟩⟩
  obtain ⟨a,b,haBody,hbBody,haWall,hbWall,hbComponent⟩ :=
    compact_connected_body_has_k4_ordered_core_contacts
      hImageCompact hImageConnected hImageCorridor hImageLower hImageUpper
  rcases haBody with ⟨aMaterial,haMaterial,rfl⟩
  rcases hbBody with ⟨bMaterial,hbMaterial,rfl⟩
  exact ⟨aMaterial,bMaterial,haMaterial,hbMaterial,haWall,hbWall,hbComponent⟩

/-- Contacts supplied at every strict two-wing pose survive at a limiting
one-wing boundary pose. The strict poses need only approach the boundary along
an arbitrary sequence; the whole motion map remains continuous. -/
theorem continuous_k4_passage_boundary_has_ordered_contacts
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {body : Set X} (hbodyCompact : IsCompact body)
    (hbodyConnected : IsConnected body)
    {times : ℕ → ℝ} {t0 : ℝ}
    (htimes : Filter.Tendsto times Filter.atTop (nhds t0))
    (motion : ℝ × X → K4Point) (hmotion : Continuous motion)
    (hcorridor : ∀ n x, x ∈ body →
      motion (times n,x) ∈ k4CorridorRegion)
    (hlower : ∀ n, ∃ x ∈ body, motion (times n,x) ∈ k4LowerStrictWing)
    (hupper : ∀ n, ∃ x ∈ body, motion (times n,x) ∈ k4UpperStrictWing) :
    ∃ a b, a ∈ body ∧ b ∈ body ∧
      motion (t0,a) ∈ k4LowerWall ∧ motion (t0,b) ∈ k4UpperWall ∧
      ∀ x ∈ body, motion (t0,x) ∈ k4CorridorRegion := by
  classical
  have hcontacts : ∀ n, ∃ a ∈ body, ∃ b ∈ body,
      motion (times n,a) ∈ k4LowerWall ∧ motion (times n,b) ∈ k4UpperWall := by
    intro n
    obtain ⟨a,b,ha,hb,haWall,hbWall,_⟩ :=
      continuous_k4_strict_pose_has_ordered_contacts hbodyCompact
        hbodyConnected (times n) motion hmotion (hcorridor n) (hlower n) (hupper n)
    exact ⟨a,ha,b,hb,haWall,hbWall⟩
  classical
  choose a ha b hb hLower hUpper using hcontacts
  have hLowerClosed : IsClosed k4LowerWall :=
    isClosed_singleton.prod (isClosed_Icc.prod isClosed_Icc)
  have hUpperClosed : IsClosed k4UpperWall :=
    isClosed_Icc.prod (isClosed_Icc.prod isClosed_singleton)
  obtain ⟨a0,ha0,hLower0⟩ := compact_motion_closed_contact_limit
    hbodyCompact htimes motion hmotion k4LowerWall hLowerClosed a ha hLower
  obtain ⟨b0,hb0,hUpper0⟩ := compact_motion_closed_contact_limit
    hbodyCompact htimes motion hmotion k4UpperWall hUpperClosed b hb hUpper
  have hboundaryCorridor : ∀ x ∈ body, motion (t0,x) ∈ k4CorridorRegion := by
    intro x hx
    have hpair : Tendsto (fun n => (times n,x)) atTop (nhds (t0,x)) :=
      htimes.prodMk_nhds tendsto_const_nhds
    have hlimit := hmotion.tendsto (t0,x) |>.comp hpair
    have hfrequently : ∀ᶠ n : ℕ in atTop, motion (times n,x)∈k4CorridorRegion :=
      Filter.Eventually.of_forall (fun n => hcorridor n x hx)
    exact isClosed_k4CorridorRegion.mem_of_tendsto hlimit hfrequently
  exact ⟨a0,b0,ha0,hb0,hLower0,hUpper0,hboundaryCorridor⟩

end OrourkeSofa
