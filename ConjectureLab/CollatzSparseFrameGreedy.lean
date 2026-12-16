module

public import ConjectureLab.CollatzSparseFrameStability
public import ConjectureLab.CollatzSparseFrameDetection
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Minimum bases via simultaneous threshold counts

Successively fix a least-weight active row and restrict to its
kernel. At every real threshold the number of chosen rows above it
is the dimension remaining after all rows at or below the threshold
have been set to zero. Every basis has at least this many heavy rows.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Module Finset

noncomputable section

variable {ι : Type} [Fintype ι] {W V : Submodule ℚ (ι → ℚ)}
  {I : Finset ι} {i : ι} {F : Frame ι}

def Frame.kernel (F : Frame ι) (t : ℝ) : Submodule ℚ (ι → ℚ) where
  carrier := {x | ∀ i, i≠F.skip → F.w i ≤ t → x i=0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' a b i hi lt := by rw [Pi.add_apply,a _ hi lt,b _ hi lt,zero_add]
  smul_mem' c _ a i hi lt := by rw [Pi.smul_apply,a _ hi lt,smul_zero]

def Frame.tail (F : Frame ι) (I : Finset ι) (t : ℝ) :=
  (I.filter fun i => t < F.w i).card

theorem BasisAt.tail_ge (b : BasisAt W F I) (t : ℝ) :
    finrank ℚ (W ⊓ F.kernel t : Submodule ℚ (ι → ℚ)) ≤ F.tail I t := by
  apply Detects.size
  intro x hx vanish
  apply b.1.detects _ hx.1
  intro i hi
  rcases lt_or_ge t (F.w i) with lt|le
  · exact vanish i (mem_filter.mpr ⟨hi,lt⟩)
  exact hx.2 i (fun e => b.2 (e ▸ hi)) le

theorem Balanced.kill (bw : Balanced W) (i : ι) : Balanced (Frames.kill W i) :=
  fun x hx => bw x (kill_iff.mp hx).1

theorem Balanced.lower (bw : Balanced W) (le : V ≤ W) : Balanced V :=
  fun x hx => bw x (le hx)

variable [DecidableEq ι]

theorem Balanced.cheapest (bw : Balanced W) (pos : 0 < finrank ℚ W) (F : Frame ι) :
    ∃ i, i≠F.skip ∧ Active W i ∧ ∀ j, j≠F.skip → Active W j → F.w i ≤ F.w j := by
  let S := {i | i≠F.skip ∧ Active W i}
  have ne : S.Nonempty := by
    obtain ⟨x,hx,nz⟩ := (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp pos)
    by_contra bad
    have z (i : ι) (hi : i≠F.skip) : x i=0 :=
      by_contra fun a => bad ⟨i,hi,x,hx,a⟩
    apply nz
    funext j
    by_cases e : j=F.skip
    · subst j
      have eq := bw x hx
      rw [sum_eq_single F.skip (fun i _ hi => z i hi) (by simp)] at eq
      exact eq
    exact z j e
  obtain ⟨i,⟨ni,ai⟩,le⟩ := Set.exists_min_image S F.w (Set.toFinite _) ne
  exact ⟨i,ni,ai,fun j nj aj => le _ ⟨nj,aj⟩⟩

theorem Balanced.greedy (bw : Balanced W) (F : Frame ι) :
    ∃ I, BasisAt W F I ∧ ∀ t, F.tail I t =
      finrank ℚ (W ⊓ F.kernel t : Submodule ℚ (ι → ℚ)) := by
  induction h : finrank ℚ W using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    by_cases zero : n=0
    · have e := Submodule.finrank_eq_zero.mp (h.trans zero)
      refine ⟨∅,⟨Detects.basis ?_ (by simp [h,zero]),by simp⟩,?_⟩
      · intro x hx _
        rwa [e,Submodule.mem_bot] at hx
      intro t
      have le := Submodule.finrank_mono (show W ⊓ F.kernel t ≤ W from inf_le_left)
      rw [h,zero] at le
      simp only [Frame.tail,filter_empty,card_empty,Nat.eq_zero_of_le_zero le]
    obtain ⟨i,keep,a,low⟩ := bw.cheapest (by omega) F
    have drop := a.drop
    obtain ⟨I,⟨b,skip⟩,e⟩ := ih _ (by omega : finrank ℚ (Frames.kill W i) < n)
      (bw.kill i) rfl
    have ni : i∉I := fun h => inactive W i (b.active h)
    have basis := CoordinateBasis.extend_active a b
    refine ⟨insert i I,⟨basis,by simp [keep.symm,skip]⟩,?_⟩
    intro t
    rcases lt_or_ge t (F.w i) with lt|le
    · have inc : W ≤ F.kernel t := by
        intro x hx j nj jle
        by_contra z
        exact lt.not_ge ((low j nj ⟨x,hx,z⟩).trans jle)
      have all (j : ι) (hj : j∈insert i I) : t < F.w j := by
        have nj : j≠F.skip := by rintro rfl; simp [keep.symm,skip] at hj
        exact lt.trans_le (low _ nj (basis.active hj))
      rw [Frame.tail,filter_true_of_mem all,inf_eq_left.mpr inc]
      exact basis.1
    have eq : Frames.kill W i ⊓ F.kernel t = W ⊓ F.kernel t := by
      ext x
      exact ⟨fun h => ⟨(kill_iff.mp h.1).1,h.2⟩,
        fun h => ⟨kill_iff.mpr ⟨h.1,h.2 i keep le⟩,h.2⟩⟩
    rw [← eq,← e]
    simp only [Frame.tail,filter_insert,ite_eq_right le.not_gt]

omit [DecidableEq ι] in
theorem kernel_super (W V K : Submodule ℚ (ι → ℚ)) :
    finrank ℚ (W ⊓ K : Submodule ℚ (ι → ℚ)) + finrank ℚ (V ⊓ K : Submodule ℚ (ι → ℚ)) ≤
      finrank ℚ ((W ⊔ V) ⊓ K : Submodule ℚ (ι → ℚ)) +
      finrank ℚ ((W ⊓ V) ⊓ K : Submodule ℚ (ι → ℚ)) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add (Submodule.finrank_mono (sup_le
    (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)))
    (Submodule.finrank_mono (by intro x h; exact ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩))

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
