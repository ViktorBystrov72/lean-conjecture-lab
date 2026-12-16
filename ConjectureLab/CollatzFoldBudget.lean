module

public import ConjectureLab.CollatzFoldPairs
public import ConjectureLab.CollatzHeightWords
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Packing a word with ordered pairs

In every ordered pair (a,b), keep a with weight two and b-a with
weight one. The heavy coordinates have an exact total. The light
ones share the remaining budget, including a single slack coordinate.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.FoldCode

open Finset

variable {n p b : ℕ} {f g : Fin n → ℕ}

namespace Pairing

variable (P : Pairing n p)

def left := P.right.image prev

theorem left_card : P.left.card = p := (card_image_of_injOn P.inj).trans P.card

theorem other_card : P.leftᶜ.card = n-p := by
  rw [card_compl,Fintype.card_fin,P.left_card]

def residual (f : Fin n → ℕ) (i : Fin n) : ℕ :=
  if i ∈ P.right then f i - f (prev i) else f i

theorem mass (h : P.Ordered f) :
    2*(∑ i ∈ P.left, f i) + (∑ i ∈ P.leftᶜ, P.residual f i) = ∑ i, f i := by
  have a (i : Fin n) (_ : i ∈ univ) :
      f i = P.residual f i + if i ∈ P.right then f (prev i) else 0 := by
    by_cases s : i ∈ P.right
    · simp only [residual,ite_eq_left s,Nat.sub_add_cancel (h i s)]
    simp [residual,s]
  have d : (∑ i, if i ∈ P.right then f (prev i) else 0) = ∑ i ∈ P.left, f i := by
    rw [← sum_filter,left,sum_image P.inj]
    simp
  have c : (∑ i ∈ P.left, P.residual f i) = ∑ i ∈ P.left, f i := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨j,s,rfl⟩ := mem_image.mp hi
    exact ite_eq_right (P.sep j s)
  have l := sum_congr rfl a
  rw [sum_add_distrib,d] at l
  rw [← sum_add_sum_compl P.left (P.residual f),c] at l
  rw [l]
  omega

noncomputable def coords (s : Finset (Fin n)) (c : s.card = p) : Fin p ≃ s :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans c)).symm

noncomputable def project (s : Finset (Fin n)) (c : s.card = p)
    (f : Fin n → ℕ) : Fin p → ℕ := fun i => f (coords s c i)

private theorem sum_project (s : Finset (Fin n)) (c : s.card = p) (f : Fin n → ℕ) :
    ∑ i, project s c f i = ∑ i ∈ s, f i :=
  (Equiv.sum_comp (coords s c) (fun j : s => f j)).trans (sum_coe_sort s f)

private theorem project_eq {s : Finset (Fin n)} {c : s.card = p}
    (e : project s c f = project s c g) (i : Fin n) (hi : i ∈ s) : f i = g i := by
  obtain ⟨j,v⟩ := (coords s c).surjective ⟨i,hi⟩
  simpa only [project,v] using congrFun e j

noncomputable def heavy (f : Fin n → ℕ) := project P.left P.left_card f

noncomputable def light (f : Fin n → ℕ) := project P.leftᶜ P.other_card (P.residual f)

theorem split_mass (h : P.Ordered f) :
    2*(∑ i, P.heavy f i) + (∑ i, P.light f i) = ∑ i, f i := by
  rw [heavy,light,sum_project,sum_project,P.mass h]

theorem recover (a : P.Ordered f) (b : P.Ordered g)
    (e : P.heavy f = P.heavy g) (l : P.light f = P.light g) : f = g := by
  have v : ∀ i ∈ P.left, f i = g i := project_eq e
  funext i
  by_cases s : i ∈ P.left
  · exact v i s
  have d : P.residual f i = P.residual g i := project_eq l i (mem_compl.mpr s)
  unfold residual at d
  split at d
  · rename_i u
    have r := v (prev i) (mem_image.mpr ⟨i,u,rfl⟩)
    have := a i u
    have := b i u
    omega
  exact d

end Pairing

/-- Choose the heavy mass, then an exact multiset and a bounded one. -/
abbrev PairBudget (n p b : ℕ) :=
  Σ j : Fin (b/2+1), Sym (Fin p) j.val × Budget (n-p) (b-2*j.val)

def pairCapacity (n p b : ℕ) :=
  ∑ j ∈ range (b/2+1), (p+j-1).choose j * (n-p+(b-2*j)).choose (b-2*j)

theorem pair_size (n p b : ℕ) :
    Fintype.card (PairBudget n p b) = pairCapacity n p b := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,size]
  simp only [Sym.card_sym_eq_choose,Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun j =>
    (p+j-1).choose j * (n-p+(b-2*j)).choose (b-2*j)) _

def Pairing.Codes (P : Pairing n p) (f : Fin n → ℕ) (w : PairBudget n p b) : Prop :=
  (Sym.equivNatSumOfFintype _ _ w.2.1).val = P.heavy f ∧
  ∃ h, pack (P.light f) h = w.2.2

theorem Pairing.code (P : Pairing n p) (h : P.Ordered f) (s : ∑ i, f i ≤ b) :
    ∃ w : PairBudget n p b, P.Codes f w := by
  have u := P.split_mass h
  let j : Fin (b/2+1) := ⟨∑ i, P.heavy f i,by omega⟩
  have v : ∑ i, P.light f i ≤ b-2*j.val := by dsimp [j]; omega
  refine ⟨⟨j,(Sym.equivNatSumOfFintype _ _).symm ⟨P.heavy f,rfl⟩,pack (P.light f) v⟩,
    ?_,v,rfl⟩
  rw [Equiv.apply_symm_apply]

theorem Pairing.decode (P : Pairing n p) (a : P.Ordered f) (b' : P.Ordered g)
    {w : PairBudget n p b} (u : P.Codes f w) (v : P.Codes g w) : f = g := by
  obtain ⟨e,_,l⟩ := u
  obtain ⟨d,_,k⟩ := v
  exact P.recover a b' (e.symm.trans d) (unpack (l.trans k.symm))

end ConjectureLab.Collatz.Returns.FoldCode
