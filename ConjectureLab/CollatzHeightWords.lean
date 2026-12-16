module

public import ConjectureLab.CollatzHeightPacking
public import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting folded words by total level

A word of mass at most b on n positions is a multiset of size b
on n+1 positions. The last position records unused mass. The grid
pivot contributes a factor of n, regardless of the ceiling.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset

variable {M n b : ℕ} {Y Z T U : ℕ → ℕ}

namespace FoldCode

abbrev Budget (n b : ℕ) := Sym (Fin (n+1)) b

noncomputable def pack (f : Fin n → ℕ) (p : ∑ i, f i ≤ b) : Budget n b :=
  (Sym.equivNatSumOfFintype _ _).symm
    ⟨Fin.snoc f (b - ∑ i, f i),by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc,Fin.snoc_last]
      exact Nat.add_sub_of_le p⟩

theorem unpack {f g : Fin n → ℕ} {p : ∑ i, f i ≤ b} {q : ∑ i, g i ≤ b}
    (e : pack f p = pack g q) : f = g := by
  have h := congrArg (Sym.equivNatSumOfFintype _ _) e
  simp only [pack,Equiv.apply_symm_apply,Subtype.mk.injEq] at h
  funext i
  simpa only [Fin.snoc_castSucc] using congrFun h i.castSucc

theorem size (n b : ℕ) : Fintype.card (Budget n b) = (n+b).choose b := by
  rw [Sym.card_sym_eq_choose,Fintype.card_fin,show n+1+b-1 = n+b by omega]

abbrev Word (n b : ℕ) := Fin n × Budget n b

def Fits (M : ℕ) (Y T : ℕ → ℕ) (w : Word n b) : Prop :=
  Pivot M n Y T w.1 ∧
  ∃ p, pack (fun i : Fin n => tier M (Y i)) p = w.2

end FoldCode

open FoldCode

theorem Run.word (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (p : 0 < n) (l : n ≤ 665) (c : ∀ i < n, Y i ≤ M)
    (v : tierSum M Y n ≤ b) : ∃ w : Word n b, Fits M Y T w := by
  obtain ⟨k,a⟩ := r.pivot h p l c
  have u : ∑ i : Fin n, tier M (Y i) ≤ b := by
    rw [Fin.sum_univ_eq_sum_range (fun i => tier M (Y i))]
    exact v
  exact ⟨⟨k,pack _ u⟩,a,u,rfl⟩

theorem Run.word_count (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (p : 0 < n) (l : n ≤ 665) (z : M ≤ 4*3^(n-1))
    (S : Finset ℕ) (u : Set.InjOn Y S)
    (c : ∀ i ∈ S, ∀ j < n, Y (i+j) ≤ M)
    (v : ∀ i ∈ S, tierSum M (fun j => Y (i+j)) n ≤ b) :
    S.card ≤ n*(n+b).choose b := by
  have f (i : S) := (r.shift i.val).word (r.high_shift h i.val) p l
    (c i.val i.property) (v i.val i.property)
  choose W a using f
  have inj : Function.Injective W := by
    intro i j eq
    have d := a i
    rw [eq] at d
    obtain ⟨k,_,e⟩ := d
    obtain ⟨g,_,q⟩ := a j
    have t := unpack (e.trans q.symm)
    have y := (r.shift i.val).pivot_decode (r.shift j.val) z k g (c i.val i.property)
      (c j.val j.property) (fun m hm => congrFun t ⟨m,hm⟩)
    exact Subtype.ext (u i.property j.property (by simpa only [add_zero] using y))
  have s := Fintype.card_le_of_injective W inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,size] at s
  exact s

end ConjectureLab.Collatz.Returns
