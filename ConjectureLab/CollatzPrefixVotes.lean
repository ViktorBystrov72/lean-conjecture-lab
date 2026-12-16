module

public import ConjectureLab.CollatzPrefixCut
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Card

/-!
# Certifying the vote count without locating any empty band

The separation hypothesis is a family of arithmetic checks at the given
precisions. No estimate for a linear form in logarithms is assumed here.
-/

@[expose] public section
namespace ConjectureLab.Collatz.PrefixRuns

open Finset
open scoped Classical

variable {L U B k r h s a y v w t d x u m : ℕ}
  {s' a' y' v' w' t' d' : ℕ} {xs ys : List ℕ}
  {R H : ℕ → ℕ} {I J : Finset ℕ}

private theorem exponent_le {p b c x y : ℕ} (pos : 0 < p)
    (nd : b < c → ¬p ∣ x) (q : p^b*x=p^c*y) : c ≤ b := by
  by_contra! g
  obtain ⟨f,hf⟩ := Nat.exists_eq_add_of_le (show b+1 ≤ c from g)
  rw [hf,add_assoc,pow_add,mul_assoc] at q
  have e := Nat.eq_of_mul_eq_mul_left (pow_pos pos b) q
  apply nd g
  rw [e,pow_add,pow_one,mul_assoc]
  exact dvd_mul_right _ _

private theorem no_two (o : y%2=1) (j : ℕ) : ¬2 ∣ 3^j*y := by
  induction j with
  | zero => simp only [pow_zero,one_mul]; omega
  | succ j ih => rw [pow_succ',mul_assoc]; omega

/-- Uniqueness of the triple, even when a suffix is a multiple of 3
after the initial halvings. -/
theorem Tail.injective (p : Tail k r a y v w) (q : Tail k r a' y' v' w')
    (eq : 2^s*(3^a'*y)=2^s'*(3^a*y')) :
    s=s' ∧ a=a' ∧ y=y' ∧ v=v' ∧ w=w' := by
  have e : s=s' := le_antisymm
    (exponent_le (by decide) (fun _ => no_two q.odd _) eq.symm)
    (exponent_le (by decide) (fun _ => no_two p.odd _) eq)
  subst s'
  have z := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) eq
  have f : a=a' := le_antisymm
    (exponent_le (by decide) (fun l => p.unit (by omega)) z)
    (exponent_le (by decide) (fun l => q.unit (by omega)) z.symm)
  subst a'
  have g := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3:ℕ)^a) z
  subst y'
  exact ⟨rfl,rfl,rfl,p.clock.unique q.clock⟩

/-- At most one distinct rational center survives. The tails and the
window can all be tested without knowing the actual start. -/
def Separated (L U B k r h : ℕ) : Prop :=
  ∀ ⦃s a y v w s' a' y' v' w'⦄,
    Match L U B k r h s a y v w → Match L U B k r h s' a' y' v' w' →
    2^s*(3^a'*y)=2^s'*(3^a*y')

theorem Separated.unique (sep : Separated L U B k r h)
    (p : Vote L U B k r h t d) (q : Vote L U B k r h t' d') :
    t=t' ∧ d=d' := by
  obtain ⟨_,_,_,_,_,f,rfl,rfl⟩ := p
  obtain ⟨_,_,_,_,_,g,rfl,rfl⟩ := q
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := f.small.injective g.small (sep f g)
  exact ⟨rfl,rfl⟩

/-- Disjoint bands with a certificate of separation at each precision. -/
structure Panel (I : Finset ℕ) (R H : ℕ → ℕ) (L U B k : ℕ) : Prop where
  start : ∀ i ∈ I, 1 < R i
  grows : ∀ i ∈ I, R i < H i
  apart : ∀ i ∈ I, ∀ j ∈ I, ∀ z, R i ≤ z → z < H i → R j ≤ z → z < H j → i=j
  sep : ∀ i ∈ I, Separated L U B k (R i) (H i)

theorem Panel.charge (p : Panel I R H L U B k) (sub : J ⊆ I)
    (g : ∀ i ∈ J, ¬ Free (R i) (H i) ys) : J.card ≤ ys.length := by
  have f : ∀ i ∈ J, ∃ z ∈ ys, R i ≤ z ∧ z < H i := by
    intro i hi
    by_contra! a
    exact g i hi (fun z hz => or_iff_not_imp_left.mpr fun h => a z hz (le_of_not_gt h))
  choose! z hz lo hi using f
  apply le_trans _ ys.toFinset_card_le
  apply card_le_card_of_injOn z
  · exact fun i a => List.mem_toFinset.mpr (hz i a)
  intro i a j b e
  exact p.apart i (sub a) j (sub b) (z i) (lo i a) (hi i a)
    (e.symm ▸ lo j b) (e.symm ▸ hi j b)

noncomputable def votes (I : Finset ℕ) (R H : ℕ → ℕ)
    (L U B k t d : ℕ) : ℕ :=
  (I.filter fun i => Vote L U B k (R i) (H i) t d).card

/-- The true count gets all but at most one vote per possible interfering
start. Every different answer receives at most that many votes. -/
theorem Panel.margin (p : Panel I R H L U B k) (c : Chain x xs t d)
    (hk : xs.length ≤ k) (lo : L ≤ 2^u*x) (hi : 2^u*x ≤ U) (bd : d ≤ B)
    (cover : ∀ i ∈ I, Free (R i) (H i) ys → Free (R i) (H i) xs) :
    I.card ≤ votes I R H L U B k (u+t) d + ys.length ∧
    ∀ t' d', ys.length < votes I R H L U B k t' d' → t'=u+t ∧ d'=d := by
  have ok (i : ℕ) (l : i ∈ I) (g : Free (R i) (H i) ys) :
      Vote L U B k (R i) (H i) (u+t) d :=
    c.vote hk (p.start i l) (cover i l g) lo hi bd
  constructor
  · unfold votes
    let F := fun i => Vote L U B k (R i) (H i) (u+t) d
    have r : (I.filter fun i => ¬ F i).card ≤ ys.length := by
      apply p.charge (filter_subset _ _)
      intro i h g
      obtain ⟨a,b⟩ := mem_filter.mp h
      exact b (ok i a g)
    have h := card_filter_add_card_filter_not (s:=I) F
    exact le_trans h.ge (Nat.add_le_add_left r _)
  intro t' d' high
  by_contra f
  apply high.not_ge
  apply p.charge (filter_subset _ _)
  intro i h g
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact f ((p.sep i a).unique b (ok i a g))

end ConjectureLab.Collatz.PrefixRuns
