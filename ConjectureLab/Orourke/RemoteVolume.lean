module

public import ConjectureLab.Orourke.RemoteMaterial
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Volumes of occupied covers and decoded solids

The cubes are closed, so they preserve contact at edges and vertices.
Half-open representatives serve only to justify additivity of volume.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set MeasureTheory

noncomputable section

variable {n : ℕ}

def vol (B : Set P) : ℝ := (volume B).toReal

def halfOpen (d : ℕ) (i : Index n) : Set P :=
  univ.pi (fun k => Ico (bottom d i k) (topEnd d i k))

lemma almost_cube (d : ℕ) (i : Index n) : halfOpen d i =ᵐ[volume] cubeAt d i :=
  Measure.univ_pi_Ico_ae_eq_Icc (μ:=fun _ : Fin 3 => (volume : Measure ℝ))

lemma cubes_disjoint (d : ℕ) {i j : Index n} (h : i ≠ j) :
    AEDisjoint volume (cubeAt d i) (cubeAt d j) := by
  refine AEDisjoint.congr (s:=halfOpen d i) (t:=halfOpen d j)
    (Disjoint.aedisjoint ?_) (almost_cube d i).symm (almost_cube d j).symm
  rw [Set.disjoint_left]
  intro p hp hp'
  apply h
  funext k
  apply Fin.ext
  rcases lt_trichotomy (i k).val (j k).val with hs|hs|hs
  · exact False.elim ((not_lt.mpr ((ends_separate hs d).trans (hp' k trivial).1))
      (hp k trivial).2)
  · exact hs
  · exact False.elim ((not_lt.mpr ((ends_separate hs d).trans (hp k trivial).1))
      (hp' k trivial).2)

lemma cube_vol (d : ℕ) (i : Index n) : vol (cubeAt d i) = (step d)^3 := by
  have h : bottom d i ≤ topEnd d i := fun k => (ends d (i k)).1.trans (ends d (i k)).2
  rw [vol,cubeAt,Real.volume_Icc_pi_toReal h]
  simp only [topEnd,bottom,end_width,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma union_vol (d : ℕ) (S : Set (Index n)) :
    vol (⋃ i : S, cubeAt d i.val) = S.ncard / (d : ℝ)^3 := by
  classical
  let _ := Fintype.ofFinite S
  have h (i : S) : IsCompact (cubeAt d i.val) := isCompact_Icc
  have e : S.ncard = Fintype.card S := by rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  rw [vol, measure_iUnion₀ (fun i j hij => cubes_disjoint d (Subtype.val_injective.ne hij))
      (fun i => (h i).measurableSet.nullMeasurableSet),
    tsum_fintype, ENNReal.toReal_sum (fun i _ => (h i).measure_ne_top)]
  change (∑ i : S, vol (cubeAt d i.val)) = _
  simp only [cube_vol,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,step,e]
  ring

lemma cover_vol (hn : 0 < n) (S : Set (Index n)) :
    vol ((material hn).raw S) = S.ncard / (n : ℝ)^3 := union_vol n S

lemma at_scale (hn : 0 < n) (i : Index n) (p : P) :
    ratio n • p ∈ cubeAt (n+4) i ↔ p ∈ cubeAt n i := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  have h' : 0 < (n : ℝ) + 4 := by positivity
  have a (k : Fin 3) : bottom (n+4) i k ≤ (ratio n • p) k ↔ bottom n i k ≤ p k := by
    simp only [bottom,leftEnd,ratio,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    field_simp
  have b (k : Fin 3) : (ratio n • p) k ≤ topEnd (n+4) i k ↔ p k ≤ topEnd n i k := by
    simp only [topEnd,rightEnd,ratio,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    field_simp
  exact ⟨fun e => ⟨fun k => (a k).mp (e.1 k),fun k => (b k).mp (e.2 k)⟩,
    fun e => ⟨fun k => (a k).mpr (e.1 k),fun k => (b k).mpr (e.2 k)⟩⟩

lemma solid_vol (hn : 0 < n) (S : Set (Index n)) :
    vol ((material hn).solid S) = S.ncard / ((n : ℝ)+4)^3 := by
  have e : (material hn).solid S = ⋃ i : S, cubeAt (n+4) i.val := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,(at_scale hn i x).mpr hi⟩
    · intro hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      have hs : ratio n ≠ 0 := by unfold ratio; positivity
      have eq := smul_inv_smul₀ hs p
      refine ⟨(ratio n)⁻¹ • p,mem_iUnion.mpr ⟨i,(at_scale hn i _).mp ?_⟩,eq⟩
      rwa [eq]
  rw [e,union_vol,Nat.cast_add,Nat.cast_ofNat]

end
end OrourkeSofa.Remote
