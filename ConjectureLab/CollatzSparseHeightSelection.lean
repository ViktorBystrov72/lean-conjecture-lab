module

public import ConjectureLab.CollatzSparseHeightWords
public import ConjectureLab.CollatzSparseHeightGrid
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Removing vanishing subsums and normalizing a surviving list

A shortest sublist with the original sum has no vanishing nonempty
subsum. Once the penalized prefix has been chosen, every possible first
surviving term permits normalization with controlled coefficient cost.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open Finset

noncomputable section

variable {q l x t k K n M R : ℕ}

/-- A sublist in the same chronological order. -/
structure Selection (z : Fin q → ℤ) where
  n : ℕ
  pos : 0 < n
  emb : Fin n ↪o Fin q
  bounded : n + (emb ⟨0,pos⟩).val ≤ q
  total : (∑ i, z (emb i)) = ∑ i, z i
  good : Nondegenerate (fun i => z (emb i))

theorem selection (z : Fin q → ℤ) (nz : (∑ i, z i) ≠ 0) :
    Nonempty (Selection z) := by
  classical
  let sets := (univ : Finset (Fin q)).powerset.filter
    (fun J => (∑ i ∈ J, z i) = ∑ i, z i)
  have all : (univ : Finset (Fin q)) ∈ sets := mem_filter.mpr ⟨mem_powerset.mpr le_rfl,rfl⟩
  obtain ⟨J,mem,minimal⟩ := exists_min_image sets Finset.card ⟨_,all⟩
  have eq := (mem_filter.mp mem).2
  have pos : 0 < J.card := by
    by_contra! bad
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero bad),sum_empty] at eq
    exact nz eq.symm
  let e := J.orderEmbOfFin rfl
  have m : J ⊆ Ici (e ⟨0,pos⟩) := by
    intro i hi
    apply mem_Ici.mpr
    rw [show e ⟨0,pos⟩ = J.min' (card_pos.mp pos) by
      exact orderEmbOfFin_zero rfl pos]
    exact min'_le J i hi
  have c := card_le_card m
  rw [Fin.card_Ici] at c
  refine ⟨⟨J.card,pos,e,by omega,?_,?_⟩⟩
  · change (∑ i, z (e.toEmbedding i)) = _
    rw [← sum_map (f:=z) (s:=univ) (e:=e.toEmbedding)]
    rw [show univ.map e.toEmbedding = J from J.map_orderEmbOfFin_univ rfl]
    exact eq
  intro H ne zero
  let U := H.map e.toEmbedding
  have sub : U ⊆ J := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact J.orderEmbOfFin_mem rfl j
  have kill : (∑ i ∈ U, z i) = 0 := by
    rw [show U=H.map e.toEmbedding from rfl,sum_map]
    exact zero
  have keep : J \ U ∈ sets := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
    have a := sum_sdiff sub (f:=z)
    rwa [kill,add_zero,eq] at a
  have small := minimal _ keep
  rw [card_sdiff_of_subset sub,show U=H.map e.toEmbedding from rfl,card_map] at small
  have := card_pos.mpr ne
  omega

def entries (U : ℕ) (C : Fin n → ℤ) (E O : Fin n → ℕ) (i : Fin n) : ℤ :=
  C i * 2^(E i + O i) * 3^(U-O i)

/-- A finite list with nondecreasing even and odd counts from its
first boundary. The last field records whether the start survived. -/
structure Packet (K l x t n R : ℕ) where
  C : Fin n → ℤ
  E : Fin n → ℕ
  O : Fin n → ℕ
  U : ℕ
  power : ℕ
  pos : 0 < n
  dim : n ≤ K+1
  rpos : 0 < R
  lower : t ≤ 2048*K*R
  upper : R ≤ t
  allowance : (2048*n)*(5*K*l) ≤ R
  saved : 2047*R ≤ 2048*power
  start : ∀ i : Fin n, i.val=0 → E i = 0 ∧ O i = 0
  even_mono : Monotone E
  odd_mono : Monotone O
  steps : ∀ i, E i + O i ≤ R
  odds : ∀ i, O i ≤ U
  good : Nondegenerate (entries U C E O)
  divides : (2:ℤ)^power ∣ ∑ i, entries U C E O i
  source :
    (R = t ∧ (∀ i, E i ≤ t-oddSteps t x) ∧ (∀ i, O i ≤ oddSteps t x) ∧
      (∀ i, (C i).natAbs ≤ 2^(5*K*l)*(if i.val=0 then x else 1))) ∨
    (∀ i, (C i).natAbs ≤ 2^(5*K*l))

theorem coefficient_cap (pk : 0 < K) (pl : 0 < l) (le : k ≤ K) (cost : M ≤ 3^(k*l)) :
    2*M*3^l ≤ 2^(5*K*l) := by
  have a : M ≤ (2^2)^(K*l) := cost.trans
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ le)).trans
      (Nat.pow_le_pow_left (by decide) _))
  have b : 3^l ≤ (2^2)^(K*l) :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ pk)).trans
      (Nat.pow_le_pow_left (by decide) _)
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 a) b).trans
  rw [← pow_mul,← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.mul_pos pk pl]

theorem allowance_of_budget (pk : 0 < K) (long : 2^25*K^2*l ≤ t)
    (budget : t*n ≤ 2048*K*R) : (2048*n)*(5*K*l) ≤ R := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2048*K by positivity)
  nlinarith only [Nat.mul_le_mul_right n long,budget,Nat.zero_le (n*(K^2*l))]

namespace Selection

variable {z : Fin q → ℤ} (c : Selection z)

def first : Fin q := c.emb ⟨0,c.pos⟩

theorem first_le (i : Fin c.n) : c.first ≤ c.emb i :=
  c.emb.monotone (by exact Nat.zero_le _)

theorem scaled {v : Fin c.n → ℤ} {m : ℤ} (eq : ∀ i, z (c.emb i) = m*v i) :
    Nondegenerate v ∧ m * (∑ i, v i) = ∑ i, z i := by
  constructor
  · intro J ne kill
    apply c.good J ne
    simp only [eq,← mul_sum,kill,mul_zero]
  have h := c.total
  simpa only [eq,← mul_sum] using h

end Selection

namespace Prefix

variable (w : Prefix K l x t) (a : Expansion l w.count x w.time M)
  (c : Selection a.term)

def span : ℕ := if c.first=0 then t else w.time-a.P c.first

theorem span_le : w.span a c ≤ t := by
  unfold span
  split
  · exact le_rfl
  exact (Nat.sub_le _ _).trans w.within

theorem saved : 2047*w.span a c ≤ 2048*(w.time-a.P c.first) := by
  unfold span
  split
  · rename_i h
    rw [h,a.start,Nat.sub_zero]
    exact w.keep
  omega

theorem budget (pk : 0 < K) : t*c.n ≤ 2048*K*w.span a c := by
  have ord : c.n + c.first.val ≤ w.count+1 := c.bounded
  unfold span
  split
  · rw [mul_comm (2048*K)]
    exact Nat.mul_le_mul_left t (by have := w.quota; omega)
  rename_i h
  have hp : 0 < c.first.val := Nat.pos_of_ne_zero (fun e => h (Fin.ext e))
  have cover := a.trunc c.first h
  have m : c.first.val - 1 ≤ w.count := by omega
  have u := w.suffix _ m _ (a.bound c.first) cover
  exact (Nat.mul_le_mul_left t (show c.n ≤ w.count-(c.first.val-1) by omega)).trans u

end Prefix

namespace Prefix

variable (w : Prefix K l x t) (a : Expansion l w.count x w.time M)
  (c : Selection a.term)

def times (i : Fin c.n) : ℕ := a.P (c.emb i)

def evens (i : Fin c.n) : ℕ :=
  (w.times a c i - oddSteps (w.times a c i) x) -
    (a.P c.first - oddSteps (a.P c.first) x)

def odds (i : Fin c.n) : ℕ := oddSteps (w.times a c i) x - oddSteps (a.P c.first) x

def top : ℕ := oddSteps w.time x - oddSteps (a.P c.first) x

theorem times_lo (i : Fin c.n) : a.P c.first ≤ w.times a c i :=
  a.mono (c.first_le i)

theorem times_hi (i : Fin c.n) : w.times a c i ≤ w.time := a.bound _

theorem add_counts (i : Fin c.n) :
    a.P c.first + (w.evens a c i + w.odds a c i) = w.times a c i := by
  have lo := w.times_lo a c i
  have e := even_mono x lo
  have o := odd_mono x lo
  have h := oddSteps_le (w.times a c i) x
  have h' := oddSteps_le (a.P c.first) x
  unfold evens odds
  omega

theorem odd_count (i : Fin c.n) :
    w.top a c - w.odds a c i = oddSteps w.time x - oddSteps (w.times a c i) x := by
  have lo := odd_mono x (w.times_lo a c i)
  have hi := odd_mono x (w.times_hi a c i)
  unfold top odds
  omega

theorem term_eq (i : Fin c.n) :
    a.term (c.emb i) = 2^(a.P c.first) *
      entries (w.top a c) (fun j => a.C (c.emb j)) (w.evens a c) (w.odds a c) i := by
  unfold entries
  rw [w.odd_count a c i]
  have u := congrArg (fun j => (2:ℤ)^j) (w.add_counts a c i)
  rw [pow_add] at u
  unfold Expansion.term
  change a.C (c.emb i) * 2^w.times a c i * 3^(oddSteps w.time x-oddSteps (w.times a c i) x) = _
  rw [← u,← mul_assoc,mul_comm (a.C (c.emb i)) (2^(a.P c.first))]
  simp only [mul_assoc]
  rfl

theorem make_packet (pk : 0 < K) (pl : 0 < l) (pt : 0 < t)
    (long : 2^25*K^2*l ≤ t) (cost : M ≤ 3^(w.count*l)) :
    Nonempty (Packet K l x t c.n (w.span a c)) := by
  obtain ⟨good,total⟩ := c.scaled (w.term_eq a c)
  have le := w.span_le a c
  have bd := w.budget a c pk
  have lower := (Nat.le_mul_of_pos_right t c.pos).trans bd
  have pos : 0 < w.span a c := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at lower; omega)
  have dim : c.n + c.first.val ≤ w.count+1 := c.bounded
  have bound := coefficient_cap pk pl w.quota cost
  have tm : Monotone (w.times a c) := a.mono.comp c.emb.monotone
  refine ⟨⟨fun i => a.C (c.emb i),w.evens a c,w.odds a c,w.top a c,w.time-a.P c.first,
    c.pos,by have := w.quota; omega,pos,lower,le,allowance_of_budget pk long bd,
    w.saved a c,?_,?_,?_,?_,?_,good,?_,?_⟩⟩
  · intro i hi
    have eq : c.emb i = c.first := congrArg c.emb (show i=⟨0,c.pos⟩ from Fin.ext hi)
    simp only [evens,odds,times,eq,Nat.sub_self,and_self]
  · intro i j ij
    exact Nat.sub_le_sub_right (even_mono x (tm ij)) _
  · intro i j ij
    exact Nat.sub_le_sub_right (odd_mono x (tm ij)) _
  · intro i
    have u := w.add_counts a c i
    have v := w.times_hi a c i
    unfold span
    have := w.within
    split <;> omega
  · intro i
    exact Nat.sub_le_sub_right (odd_mono x (w.times_hi a c i)) _
  · refine ⟨(↑(M*orbit shortcut w.time x:ℕ):ℤ)+a.shift,?_⟩
    apply mul_left_cancel₀ (show (2:ℤ)^(a.P c.first) ≠ 0 by positivity)
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (a.bound c.first)]
    exact total.trans a.sum_eq
  by_cases h : c.first=0
  · refine Or.inl ⟨by simp only [span,h,ite_true],?_,?_,?_⟩
    · intro i
      exact (Nat.sub_le _ _).trans (even_mono x ((w.times_hi a c i).trans w.within))
    · intro i
      exact (Nat.sub_le _ _).trans (odd_mono x ((w.times_hi a c i).trans w.within))
    intro i
    by_cases eq : i.val = 0
    · have at0 : c.emb i = 0 := (congrArg c.emb
        (show i=⟨0,c.pos⟩ from Fin.ext eq)).trans h
      have mc : M ≤ 2^(5*K*l) :=
        ((Nat.le_mul_of_pos_left M (by decide : 0 < 2)).trans
          (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^l))).trans bound
      rw [at0,a.source,Int.natAbs_natCast,ite_eq_left eq]
      exact Nat.mul_le_mul_right _ mc
    have nz : c.emb i ≠ 0 := fun e =>
      eq (congrArg Fin.val (c.emb.injective (e.trans h.symm) : i=⟨0,c.pos⟩))
    rw [ite_eq_right eq,mul_one]
    exact (a.size _ nz).trans bound
  apply Or.inr
  intro i
  have ne : c.emb i ≠ 0 := fun e =>
    h (le_antisymm ((c.first_le i).trans_eq e) (Fin.zero_le _))
  exact (a.size _ ne).trans bound

end Prefix

theorem packet_exists (pk : 0 < K) (pl : 0 < l) (px : 0 < x) (le : k ≤ K)
    (long : 2^25*K^2*l ≤ t) (e : Description l k x t) :
    ∃ n R, Nonempty (Packet K l x t n R) := by
  obtain ⟨w⟩ := prefix_exists pk le e
  obtain ⟨M,pm,cost,f⟩ := expansions px w.cover
  obtain ⟨a⟩ := f M pm (dvd_refl _)
  have nz : (∑ i, a.term i) ≠ 0 := by
    have h : (∑ i, a.term i) =
        (2:ℤ)^w.time * ((↑(M*orbit shortcut w.time x:ℕ):ℤ)+a.shift) := a.sum_eq
    rw [h]
    exact mul_ne_zero (by positivity) a.nz
  obtain ⟨c⟩ := selection _ nz
  exact ⟨_,_,w.make_packet a c pk pl (lt_of_lt_of_le (by positivity) long) long cost⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid
