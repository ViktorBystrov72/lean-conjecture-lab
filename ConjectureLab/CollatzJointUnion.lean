module

public import ConjectureLab.CollatzJointExtension
public import ConjectureLab.CollatzJointClocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Joint cost of disjoint escaping trajectories and cycles
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Periods

variable {ι : Type*} {I : Finset ι} {X P : ι → ℕ}

structure Separate (S : Finset ℕ) : Prop where
  unit : ∀ x ∈ S, ¬3 ∣ x
  escape : ∀ x ∈ S, InjectiveOrbit x
  apart : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ i j, orbit shortcut i x ≠ orbit shortcut j y

theorem Separate.pos (a : Separate S) (h : x ∈ S) : 0 < x := by
  have := a.unit x h
  omega

def segments (S : Finset ℕ) (T : ℕ → ℕ) := S.biUnion fun x => vertices x (T x)

theorem Separate.sum (a : Separate S) (T : ℕ → ℕ) :
    ∑ x ∈ S, ∑ v ∈ vertices x (T x), tax v = ∑ v ∈ segments S T, tax v := by
  have d : (↑S : Set ℕ).PairwiseDisjoint (fun x => vertices x (T x)) := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro v h g
    obtain ⟨i,_,e⟩ := mem_image.mp h
    obtain ⟨j,_,r⟩ := mem_image.mp g
    exact a.apart x hx y hy ne i j (e.trans r.symm)
  exact (sum_biUnion d).symm

theorem Separate.free (a : Separate S) (T : ℕ → ℕ) (h : v ∈ segments S T) : InjectiveOrbit v := by
  obtain ⟨x,hx,hg⟩ := mem_biUnion.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  exact (a.escape x hx).tail i

theorem Separate.disjoint (a : Separate S) (f : Family I X P) (T : ℕ → ℕ) :
    Disjoint (segments S T) (allVertices I X P) := by
  apply disjoint_left.mpr
  intro x h g
  obtain ⟨i,hi,mem⟩ := mem_biUnion.mp g
  exact off_cycle (a.free T h) ((f.lap i hi).sub mem)

theorem Separate.paid (a : Separate S) (T : ℕ → ℕ) (h : 0 < ε) :
    ∃ n, (∑ x ∈ S, errorTerm (T x) x) ≤ (∑ v ∈ segments S n, tax v) + ε := by
  classical
  let δ := ε/(S.card+1:ℝ)
  have d : 0 < δ := by unfold δ; positivity
  have b (x : ℕ) : ∃ n, x ∈ S → errorTerm (T x) x ≤ (∑ y ∈ vertices x n, tax y) + δ := by
    by_cases hx : x ∈ S
    · obtain ⟨n,l⟩ := extension (a.pos hx) (a.escape x hx) (a.unit x hx) (T x) d
      exact ⟨n,fun _ => l⟩
    exact ⟨0,fun g => (hx g).elim⟩
  choose n hn using b
  refine ⟨n,(sum_le_sum (s:=S) hn).trans ?_⟩
  rw [sum_add_distrib,a.sum,sum_const,nsmul_eq_mul]
  have g : ((S.card:ℝ)+1)*δ=ε := mul_div_cancel₀ _ (by positivity)
  linarith only [g,d]

theorem Separate.joint (a : Separate S) (T : ℕ → ℕ) (f : Family I X P)
    (m : 1 ∉ allVertices I X P) :
    (∑ x ∈ S, errorTerm (T x) x) + gap (∑ i ∈ I, P i) (totalOdd I X P) ≤ 38853/100000 := by
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨n,l⟩ := a.paid T h
  have w := tax_sum (segments S n ∪ allVertices I X P)
  rw [sum_union (a.disjoint f n)] at w
  linarith only [l,w,f.without_one m]

end
end Joint
end ConjectureLab.Collatz
