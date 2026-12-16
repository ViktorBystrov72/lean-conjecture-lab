module

public import ConjectureLab.CollatzSparseFrameEquations
public import ConjectureLab.CollatzSparseFrameDisplay
import Mathlib.Tactic.FinCases

/-!
# Transport of rational row bases to the sum-zero hyperplane

Any n independent forms chosen from the n coordinates and their
sum admit a labelling by all but one of the n+1 extended coordinates.
The extra coordinate has the opposite sign from the sum. Vanishing
and the choice of minimum-weight bases are unchanged.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Module Finset

noncomputable section

variable {n : ℕ} {A : Rows n} {u : Fin n → ℝ} {F : Frame (Fin (n+1))}
  {V : Submodule ℚ (Fin n → ℚ)} {I : Finset (Fin n)}

def catalogue (n : ℕ) : Fin (n+1) → (Fin n → ℚ) :=
  Fin.cons (fun _ => 1) coords

theorem row_label (a : Allowed A) :
    ∃ e : Equiv.Perm (Fin (n+1)), ∀ i : Fin n, A i = catalogue n (e i.succ) := by
  have h (i : Fin n) : ∃ j : Fin (n+1), A i = catalogue n j := by
    rcases a.1 i with ⟨j,h⟩|h
    · exact ⟨j.succ,h⟩
    exact ⟨0,h⟩
  choose g e using h
  have inj : Function.Injective g := by
    intro i j eq
    exact a.2.injective ((e i).trans ((congrArg _ eq).trans (e j).symm))
  have missing : ∃ j, ∀ i, g i≠j := by
    by_contra! sur
    have le := Fintype.card_le_of_surjective g sur
    rw [Fintype.card_fin,Fintype.card_fin] at le
    omega
  obtain ⟨j,nj⟩ := missing
  let f : Fin (n+1) → Fin (n+1) := Fin.cons j g
  have one : Function.Injective f := by
    intro i k eq
    cases i using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => rfl
      | succ k => exact (nj k eq.symm).elim
    | succ i =>
      cases k using Fin.cases with
      | zero => exact (nj i eq).elim
      | succ k => exact congrArg _ (inj eq)
  exact ⟨Equiv.ofBijective f ⟨one,Finite.surjective_of_injective one⟩,e⟩

structure Label (A : Rows n) (u : Fin n → ℝ) (F : Frame (Fin (n+1))) where
  perm : Equiv.Perm (Fin (n+1))
  rows : ∀ i : Fin n, A i = catalogue n (perm i.succ)
  weights : Displays F u perm

theorem label (o : Fin n) (a : Allowed A) (h : (∑ i, u i)=0) :
    ∃ F, Nonempty (Label A u F) := by
  obtain ⟨e,he⟩ := row_label a
  obtain ⟨F,hw⟩ := display o u h e
  exact ⟨F,⟨e,he,hw⟩⟩

def RowBasis (V : Submodule ℚ (Fin n → ℚ)) (A : Rows n) (I : Finset (Fin n)) : Prop :=
  I.card=finrank ℚ V ∧
  ∀ x ∈ V, (∀ i ∈ I, evaluateRows A x i=0) → x=0

def raiseSpace (V : Submodule ℚ (Fin n → ℚ)) := V.map (embed n)

theorem raiseSpace_dim (V : Submodule ℚ (Fin n → ℚ)) :
    finrank ℚ (raiseSpace V) = finrank ℚ V :=
  (Submodule.equivMapOfInjective _ (embed_injective n) V).finrank_eq.symm

theorem raiseSpace_balanced (V : Submodule ℚ (Fin n → ℚ)) : Balanced (raiseSpace V) := by
  rintro _ ⟨x,_,rfl⟩
  exact embed_total x

namespace Label

variable (l : Label A u F)

def index (i : Fin n) := l.perm i.succ

def lift (I : Finset (Fin n)) := I.image l.index

theorem injective : Function.Injective l.index :=
  l.perm.injective.comp (Fin.succ_injective n)

theorem eval_zero (x : Fin n → ℚ) (i : Fin n) :
    evaluateRows A x i=0 ↔ embed n x (l.index i)=0 := by
  unfold evaluateRows index
  rw [l.rows i]
  generalize l.perm i.succ=j
  cases j using Fin.cases with
  | zero =>
    change (∑ j, (1:ℚ) * x j)=0 ↔ -(∑ j, x j)=0
    simp
  | succ j =>
    change evaluateRows coords x j=0 ↔ x j=0
    rw [coords_evaluate]

theorem avoids (I : Finset (Fin n)) : F.skip ∉ l.lift I := by
  intro h
  obtain ⟨i,_,e⟩ := mem_image.mp h
  exact Fin.succ_ne_zero i (l.perm.injective (e.trans l.weights.1))

theorem retrieve {J : Finset (Fin (n+1))} (h : F.skip ∉ J) :
    ∃ I, l.lift I=J := by
  refine ⟨univ.filter (fun i => l.index i ∈ J),?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2
  intro hy
  obtain ⟨j,rfl⟩ := l.perm.surjective y
  cases j using Fin.cases with
  | zero => exact (h (l.weights.1.symm ▸ hy)).elim
  | succ j => exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩

theorem sum_weights (I : Finset (Fin n)) :
    (∑ j ∈ l.lift I, F.w j) = ∑ i ∈ I, u i := by
  rw [lift,sum_image l.injective.injOn]
  exact sum_congr rfl fun i _ => l.weights.2.1 i

theorem basis_iff : BasisAt (raiseSpace V) F (l.lift I) ↔ RowBasis V A I := by
  have card : (l.lift I).card=I.card := card_image_of_injective _ l.injective
  constructor
  · intro b
    refine ⟨by rw [← card,b.1.1,raiseSpace_dim],?_⟩
    intro x hx vanish
    apply embed_injective n
    rw [map_zero]
    apply b.1.detects _ ⟨x,hx,rfl⟩
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (l.eval_zero x i).mp (vanish i hi)
  intro b
  have det : Detects (raiseSpace V) (l.lift I) := by
    rintro _ ⟨x,hx,rfl⟩ h
    have zero := b.2 _ hx (fun i hi => (l.eval_zero x i).mpr (h _ (mem_image_of_mem _ hi)))
    rw [zero,map_zero]
  exact ⟨det.basis (by rw [card,b.1,raiseSpace_dim]),l.avoids _⟩

end Label

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
