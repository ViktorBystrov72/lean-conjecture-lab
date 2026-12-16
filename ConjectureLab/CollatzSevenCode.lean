module

public import ConjectureLab.CollatzHeightRun
public import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Parity words with no three consecutive odd inputs

Record the number of preceding even shortcut inputs at each of the first
k+1 odd inputs. Each slot has at most two occupants. Recording the missing
occupants gives a multiset of small cardinality.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Seven

open Finset

variable {Y T Z U : ℕ → ℕ} {k i j t : ℕ}

def Safe (Y : ℕ → ℕ) (k : ℕ) := ∀ i < k-1, Y i % 8 ≠ 7

def slot (T : ℕ → ℕ) (i : ℕ) := T i-i

theorem slot_mono (r : Run Y T) : Monotone (slot T) := by
  intro i j h
  have l := r.inc.add_le_nat (j-i) i
  rw [Nat.sub_add_cancel h] at l
  unfold slot
  omega

theorem slot_strict (r : Run Y T) (h : Safe Y k) (p : i+2 ≤ k) :
    slot T i < slot T (i+2) := by
  have l : T i < T (i+1) := r.inc (Nat.lt_succ_self i)
  have m : T (i+1) < T (i+2) := r.inc (Nat.lt_succ_self (i+1))
  have g : i ≤ T i := r.inc.id_le i
  unfold slot
  by_contra! b
  have e := r.edge i
  have f : 3*Y (i+1)+1 = 2^(T (i+2)-T (i+1))*Y (i+2) := r.edge (i+1)
  rw [show T (i+1)-T i=1 by omega,pow_one] at e
  rw [show T (i+2)-T (i+1)=1 by omega,pow_one] at f
  have a := r.odd (i+2)
  exact h i (by omega) (by omega)

def bucket (T : ℕ → ℕ) (k c : ℕ) :=
  (range (k+1)).filter fun i => slot T i = c

theorem bucket_size (r : Run Y T) (h : Safe Y k) (c : ℕ) :
    (bucket T k c).card ≤ 2 := by
  let s := bucket T k c
  by_cases p : s.Nonempty
  · let a := s.min' p
    have b : ∀ i ∈ s, i ≤ k ∧ slot T i = c := by
      intro i hi
      obtain ⟨l,e⟩ := mem_filter.mp hi
      exact ⟨Nat.le_of_lt_succ (mem_range.mp l),e⟩
    have ha := b a (min'_mem _ _)
    have sub : s ⊆ {a,a+1} := by
      intro i hi
      have l : a ≤ i := min'_le s _ hi
      have w := b i hi
      by_cases d : a+2 ≤ i
      · have z := (slot_strict r h (show a+2 ≤ k by omega)).trans_le (slot_mono r d)
        omega
      simp only [mem_insert,mem_singleton]
      omega
    exact (card_le_card sub).trans card_le_two
  change s.card ≤ 2
  simp [not_nonempty_iff_eq_empty.mp p]

theorem bucket_sum (r : Run Y T) (e : T k = t) :
    ∑ c ∈ range (t-k+1), (bucket T k c).card = k+1 := by
  have a : Set.MapsTo (slot T) ↑(range (k+1)) ↑(range (t-k+1)) := by
    intro i h
    have p := slot_mono r (Nat.le_of_lt_succ (mem_range.mp h))
    change _ ∈ range (t-k+1)
    rw [mem_range]
    unfold slot at p ⊢
    omega
  exact (card_eq_sum_card_fiberwise a).symm.trans (card_range _)

theorem slot_minimum (r : Run Y T) (h : Safe Y k) (e : T k = t) :
    k+1 ≤ 2*(t-k+1) := by
  have f := sum_le_sum (s:=range (t-k+1)) (fun c _ => bucket_size r h c)
  rw [bucket_sum r e,sum_const,card_range,smul_eq_mul,Nat.mul_comm _ 2] at f
  exact f

def deficit (k t : ℕ) := 2*(t-k+1)-(k+1)
abbrev Code (k t : ℕ) := Sym (Fin (t-k+1)) (deficit k t)

def size (k t : ℕ) := (t-k+deficit k t).choose (deficit k t)

theorem code_size (k t : ℕ) : Fintype.card (Code k t) = size k t := by
  rw [Sym.card_sym_eq_choose,Fintype.card_fin,
    show t-k+1+deficit k t-1=t-k+deficit k t by omega]
  rfl

noncomputable def encode (r : Run Y T) (h : Safe Y k) (e : T k = t) : Code k t :=
  (Sym.equivNatSumOfFintype _ _).symm
    ⟨fun c => 2-(bucket T k c.val).card,by
      rw [Fin.sum_univ_eq_sum_range (fun c => 2-(bucket T k c).card)]
      rw [sum_tsub_distrib _ (fun c _ => bucket_size r h c),
        bucket_sum r e,sum_const,card_range,smul_eq_mul,Nat.mul_comm _ 2]
      rfl⟩

private theorem bucket_lt (_r : Run Y T) (s : Run Z U) (l : i ≤ k)
    (p : slot T i < slot U i) (a : ∀ j < i, slot T j = slot U j) :
    (bucket U k (slot T i)).card < (bucket T k (slot T i)).card := by
  apply card_lt_card
  constructor
  · intro j hj
    obtain ⟨v,b⟩ := mem_filter.mp hj
    have q : j < i := by
      by_contra! w
      have f := slot_mono s w
      omega
    exact mem_filter.mpr ⟨v,(a j q).trans b⟩
  intro sub
  have w : i ∈ bucket T k (slot T i) := mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩
  exact p.ne ((mem_filter.mp (sub w)).2.symm)

theorem times (r : Run Y T) (s : Run Z U) (h : Safe Y k) (b : Safe Z k)
    (e : T k = t) (f : U k = t) (c : encode r h e = encode s b f) :
    ∀ i ≤ k, T i = U i := by
  have eq : ∀ j ≤ t-k, (bucket T k j).card = (bucket U k j).card := by
    intro j l
    have p := congrArg (fun a : Code k t =>
      (Sym.equivNatSumOfFintype _ _ a).val ⟨j,by omega⟩) c
    simp only [encode,Equiv.apply_symm_apply] at p
    have := bucket_size r h j
    have := bucket_size s b j
    omega
  intro i l
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have a (j : ℕ) (u : j < i) : slot T j = slot U j := by
      rw [slot,slot,ih j u (by omega)]
    rcases lt_trichotomy (slot T i) (slot U i) with p|p|p
    · have q := slot_mono r l
      rw [show slot T k = t-k by rw [slot,e]] at q
      exact ((bucket_lt r s l p a).ne (eq _ q).symm).elim
    · have g : i ≤ T i := r.inc.id_le i
      have v : i ≤ U i := s.inc.id_le i
      unfold slot at p
      omega
    have q := slot_mono s l
    rw [show slot U k = t-k by rw [slot,f]] at q
    exact ((bucket_lt s r l p (fun j u => (a j u).symm)).ne (eq _ q)).elim

theorem congruent (r : Run Y T) (s : Run Z U) (a : ∀ i ≤ k, T i = U i) :
    Y 0 ≡ Z 0 [MOD 2^(T k+1)] := by
  have e (i : ℕ) (l : i ≤ k) :
      2^(T i)*Y i + 3^i*Z 0 = 2^(T i)*Z i + 3^i*Y 0 := by
    induction i with
    | zero => simp [r.zero,Nat.add_comm]
    | succ i ih =>
      have p := r.edge i
      have q := s.edge i
      rw [← a (i+1) l,← a i (by omega)] at q
      have w : T i ≤ T (i+1) := r.inc.monotone (Nat.le_succ i)
      have x := congrArg (fun t => 2^(T i)*t) p
      have y := congrArg (fun t => 2^(T i)*t) q
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le w] at x y
      rw [pow_succ]
      linarith only [x,y,ih (by omega)]
  have v : 2^(T k)*Y k ≡ 2^(T k)*Z k [MOD 2^(T k+1)] := by
    rw [pow_succ]
    exact Nat.ModEq.mul_left' _ (show Y k ≡ Z k [MOD 2] from (r.odd k).trans (s.odd k).symm)
  have b : 3^k*Y 0 ≡ 3^k*Z 0 [MOD 2^(T k+1)] := by
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (2^(T k)*Y k))
    rw [e k le_rfl]
    exact v.add_right _
  exact Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 2 3 by decide).pow _ _) b

end ConjectureLab.Collatz.Returns.Seven
