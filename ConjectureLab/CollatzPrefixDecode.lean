module

public import ConjectureLab.CollatzPrefixVotes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The high bits determine the clocks on every promised completion

A finite certificate on the high bits alone covers all lower-bit
completions with a prescribed bound on the number of odd runs.
The two versions use 2k-1 and 2k bands respectively.
-/

@[expose] public section
namespace ConjectureLab.Collatz.PrefixRuns

open Finset Delays

variable {L U B k d t x u W j t' d' : ℕ}
  {xs : List ℕ} {R H : ℕ → ℕ} {I : Finset ℕ}

private theorem Chain.outside (c : Chain x xs t d) (hx : ∀ i ∈ I, H i ≤ x) :
    ∀ i ∈ I, Free (R i) (H i) xs.tail → Free (R i) (H i) xs := by
  cases c with
  | done => exact fun _ _ f => f
  | step _ _ =>
    intro i a f z hz
    rcases List.mem_cons.mp hz with rfl|l
    · exact Or.inr (hx _ a)
    exact f _ l

/-- On an odd start the first run lies above every band. -/
theorem Panel.odd (p : Panel I R H L U B k) (cnt : I.card+1=2*k)
    (high : ∀ i ∈ I, H i ≤ L) (c : Chain x xs t d) (hk : xs.length ≤ k)
    (lo : L ≤ x) (hi : x ≤ U) (bd : d ≤ B) :
    k ≤ votes I R H L U B k t' d' ↔ t'=t ∧ d'=d := by
  have r := p.margin (u:=0) c hk (by simpa) (by simpa) bd
    (c.outside (fun i a => (high i a).trans lo))
  simp only [zero_add] at r
  have g : xs.tail.length < k := by rw [List.length_tail]; omega
  constructor
  · exact fun f => r.2 _ _ (g.trans_le f)
  rintro ⟨rfl,rfl⟩
  have := r.1
  omega

/-- If the odd part fits in the high word, every omitted bit is zero. -/
theorem short_part (lo : 2^j*W ≤ 2^u*x) (hi : 2^u*x < 2^j*(W+1))
    (small : x < 2*W) : j ≤ u ∧ W=2^(u-j)*x := by
  have a : j ≤ u := by
    by_contra! b
    have l := Nat.mul_le_mul_right W (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show u+1 ≤ j from b))
    rw [pow_succ,mul_assoc] at l
    exact (Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos u)).not_ge (l.trans lo)
  have e : 2^u*x = 2^j*(2^(u-j)*x) := by
    rw [← mul_assoc, ← pow_add,Nat.add_sub_of_le a]
  rw [e] at lo hi
  have h := Nat.le_of_mul_le_mul_left lo (Nat.two_pow_pos _)
  have g := Nat.lt_of_mul_lt_mul_left hi
  exact ⟨a,by omega⟩

/-- The tie test refers only to the high word W. Its complete clock
can be computed by the run identities on this small input. -/
def Answer (I : Finset ℕ) (R H : ℕ → ℕ) (B k W j t d : ℕ) : Prop :=
  let V := votes I R H (2^j*W) (2^j*(W+1)) B k
  k < V t d ∨ ((∀ s a, V s a ≤ k) ∧ ∃ v, Clock W v d ∧ t=j+v)

theorem Panel.decode (p : Panel I R H (2^j*W) (2^j*(W+1)) B k)
    (cnt : I.card=2*k) (pos : 0 < k)
    (high : ∀ i ∈ I, H i ≤ 2*W) (c : Chain x xs t d) (hk : xs.length ≤ k)
    (lo : 2^j*W ≤ 2^u*x) (hi : 2^u*x < 2^j*(W+1)) (bd : d ≤ B) :
    Answer I R H B k W j t' d' ↔ t'=u+t ∧ d'=d := by
  let V := votes I R H (2^j*W) (2^j*(W+1)) B k
  have win : ∀ s a, k < V s a → s=u+t ∧ a=d := by
    have m := p.margin c hk lo hi.le bd (ys:=xs) (fun _ _ f => f)
    exact fun s a h => m.2 _ _ (hk.trans_lt h)
  have tie (no : ∀ s a, V s a ≤ k) :
      ∃ v, Clock W v d ∧ u+t=j+v := by
    have small : x < 2*W := by
      by_contra! h
      have e := (p.margin c hk lo hi.le bd
        (c.outside (fun i a => (high i a).trans h))).1
      have z := no (u+t) d
      unfold V at z
      rw [List.length_tail] at e
      omega
    obtain ⟨l,r⟩ := short_part lo hi small
    exact ⟨u-j+t,by rw [r]; exact pad_clock c.clock _,by omega⟩
  constructor
  · rintro (a|⟨no,v,q,rfl⟩)
    · exact win _ _ a
    obtain ⟨z,g,f⟩ := tie no
    obtain ⟨rfl,rfl⟩ := q.unique g
    exact ⟨f.symm,rfl⟩
  rintro ⟨rfl,rfl⟩
  by_cases q : ∀ s a, V s a ≤ k
  · exact Or.inr ⟨q,tie q⟩
  push Not at q
  obtain ⟨s,a,h⟩ := q
  obtain ⟨rfl,rfl⟩ := win s a h
  exact Or.inl h

/-- All completions of a prefix satisfying the promise share the two
clocks. No convergence assertion is made for other completions. -/
theorem Panel.common (p : Panel I R H (2^j*W) (2^j*(W+1)) B k)
    (cnt : I.card=2*k) (pos : 0 < k) (high : ∀ i ∈ I, H i ≤ 2*W)
    {x' u' : ℕ} {ys : List ℕ}
    (c : Chain x xs t d) (h : xs.length ≤ k) (lo : 2^j*W ≤ 2^u*x)
    (hi : 2^u*x < 2^j*(W+1)) (b : d ≤ B)
    (c' : Chain x' ys t' d') (h' : ys.length ≤ k) (lo' : 2^j*W ≤ 2^u'*x')
    (hi' : 2^u'*x' < 2^j*(W+1)) (b' : d' ≤ B) :
    u+t=u'+t' ∧ d=d' :=
  (p.decode cnt pos high c' h' lo' hi' b').mp
    ((p.decode cnt pos high c h lo hi b).mpr ⟨rfl,rfl⟩)

end ConjectureLab.Collatz.PrefixRuns
