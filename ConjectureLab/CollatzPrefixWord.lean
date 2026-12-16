module

public import ConjectureLab.CollatzPrefixDecode
public import ConjectureLab.CollatzMeetings
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity

/-!
# A decoder stated directly for the parity runs of the first visit

A first visit ends in an even step unless the word is empty. Thus
counting odd-to-even transitions up to it counts all its odd runs.
No factorization or partition of the word is given to the decoder.
-/

@[expose] public section
namespace ConjectureLab.Collatz.PrefixRuns

open Delays Partners

variable {x y t d a b u q k j W n t' d' : ℕ} {xs : List ℕ}
  {I : Finset ℕ} {R H : ℕ → ℕ}

/-- Count run ends in the first t shortcut inputs. -/
def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => (if x%2=1 ∧ shortcut x%2=0 then 1 else 0) + count t (shortcut x)

theorem count_halves (x u t : ℕ) : count (u+t) (2^u*x) = count t x := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.succ_add,pow_succ',mul_assoc,count]
    simp [show ∀ v, shortcut (2*v)=v by intro v; simp [shortcut],ih]

private theorem three_odd (h : q%2=1) (a : ℕ) : (3^a*q)%2=1 := by
  induction a with
  | zero => simpa
  | succ a ih => rw [pow_succ',mul_assoc]; omega

private theorem run_count (h : x+1=2^(a+1)*q) (e : q%2=1) (t : ℕ) :
    count (a+1+t) x = 1 + count t (3^(a+1)*q-1) := by
  induction a generalizing x q with
  | zero =>
    rw [pow_one] at h
    have m : shortcut x = 3*q-1 := by simp [shortcut,show x%2≠0 by omega]; omega
    rw [Nat.succ_add, Nat.zero_add,count,m,pow_one,ite_eq_left (by omega)]
  | succ a ih =>
    rw [pow_succ',mul_assoc] at h
    have g : x%2=1 := by omega
    have m : shortcut x+1=2^(a+1)*(3*q) := by
      rw [mul_left_comm]
      simp [shortcut,g]
      omega
    have p : shortcut x%2=1 := by
      have := m
      rw [pow_succ',mul_assoc] at this
      omega
    rw [Nat.succ_add,count,ite_eq_right (by omega),zero_add,ih m (by omega),pow_succ 3 (a+1),
      mul_assoc]

theorem Block.count_eq (e : Block x a b y) (t : ℕ) :
    count (a+b+t) x = 1 + count t y := by
  obtain ⟨q,m,h⟩ := e.share
  have o : q%2=1 := by
    by_contra! z
    have r : 2 ∣ 3^a*q := dvd_mul_of_dvd_right (by omega : 2 ∣ q) _
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.zeros.ne'
    rw [pow_succ',mul_assoc] at h
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.ones.ne'
  rw [Nat.add_assoc,run_count m o,← h,Nat.add_sub_cancel,count_halves]

theorem Chain.count_eq (c : Chain x xs t d) : count t x = xs.length := by
  induction c with
  | done => rfl
  | step e _ ih => rw [e.count_eq,ih,List.length_cons,Nat.add_comm]

theorem Block.end_eq (e : Block x a b y) :
    orbit shortcut (a+b) x = y := by
  obtain ⟨q,m,h⟩ := e.share
  have g := shortcut_odd_run (show 2^a ∣ x+1 from ⟨q,m⟩)
  rw [m,mul_left_comm (3^a),← h] at g
  have f := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) g
  rw [shortcut_orbit_add,Nat.add_right_cancel f]
  exact (halves b y).1

theorem next_block (gt : 1 < x) (o : x%2=1) :
    ∃ a b y, Block x a b y ∧ y%2=1 := by
  obtain ⟨a,q,p,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show x+1≠0 by omega) 2 (by decide)
  have l : 0 < a := by
    by_contra! f
    rw [show a=0 by omega,pow_zero,one_mul] at h
    omega
  have g := three_odd (by omega : q%2=1) a
  have m : 1 < 3^a*q := by
    have r := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ a from l)
    rw [pow_one] at r
    exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (by omega : 0 < q))
  obtain ⟨b,y,w,hb⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show 3^a*q-1≠0 by omega) 2 (by decide)
  have e : 0 < b := by
    by_contra! f
    rw [show b=0 by omega,pow_zero,one_mul] at hb
    omega
  exact ⟨a,b,y,⟨gt,l,e,q,h,by omega⟩,by omega⟩

private theorem suffix_clock (c : Clock x t d) (h : orbit shortcut u x = y) :
    ∃ v w, Clock y v w := by
  have p := shortcut_positive c.pos u
  rw [h] at p
  exact exists_clock p (reachesOne_of_shortcut_meeting (n:=y) (k:=0) h.symm
    ⟨t+d,c.first.2.1⟩)

theorem odd_chain (c : Clock x t d) (o : x%2=1) : ∃ xs, Chain x xs t d := by
  induction t using Nat.strong_induction_on generalizing x d with
  | ind t ih =>
    by_cases e : x=1
    · subst x
      obtain ⟨rfl,rfl⟩ := c.unique (Clock.mk (by decide : 0 < 1) (by rfl : orbit grow 0 1 = 2^0)
        (by simp))
      exact ⟨[],.done⟩
    obtain ⟨a,b,y,f,g⟩ := next_block (by omega : 1 < x) o
    obtain ⟨v,w,h⟩ := suffix_clock c f.end_eq
    obtain ⟨l,r⟩ := c.unique (f.clock h)
    have := f.ones
    obtain ⟨xs,z⟩ := ih v (by omega) h g
    rw [l,r]
    exact ⟨_,.step f z⟩

/-- The run promise is exactly the existence of a short arithmetic
description, including the case of pure initial halvings. -/
theorem count_iff :
    Clock x t d ∧ count t x ≤ k ↔
      ∃ u y xs v, x=2^u*y ∧ t=u+v ∧ Chain y xs v d ∧ xs.length ≤ k := by
  constructor
  · rintro ⟨c,r⟩
    obtain ⟨u,y,o,g⟩ := Nat.exists_eq_pow_mul_and_not_dvd c.pos.ne' 2 (by decide)
    subst x
    obtain ⟨v,w,h⟩ := suffix_clock c (halves u y).1
    obtain ⟨rfl,rfl⟩ := c.unique (pad_clock h u)
    obtain ⟨xs,p⟩ := odd_chain h (by omega)
    rw [count_halves,p.count_eq] at r
    exact ⟨u,y,xs,v,rfl,rfl,p,r⟩
  rintro ⟨u,y,xs,v,rfl,rfl,p,r⟩
  exact ⟨pad_clock p.clock u,by rwa [count_halves,p.count_eq]⟩

/-- The answer predicate depends only on the prefix and the panel.
The true clock is recovered from every successful completion with
at most k odd runs. -/
theorem Panel.first (p : Panel I R H (2^j*W) (2^j*(W+1)) (2^k*n) k)
    (cnt : I.card=2*k) (pos : 0 < k) (high : ∀ i ∈ I, H i ≤ 2*W)
    (lo : 2^j*W ≤ x) (hi : x < 2^j*(W+1)) (size : x < 2^n)
    (c : Clock x t d) (few : count t x ≤ k) :
    Answer I R H (2^k*n) k W j t' d' ↔ t'=t ∧ d'=d := by
  obtain ⟨u,y,zs,v,rfl,rfl,h,r⟩ := count_iff.mp ⟨c,few⟩
  have := h.bound size r
  exact p.decode cnt pos high h r lo hi (by omega)

/-- With oddness promised, at most k-1 bands can be bad. -/
theorem Panel.first_odd (p : Panel I R H (2^j*W) (2^j*(W+1)) (2^k*n) k)
    (cnt : I.card+1=2*k) (high : ∀ i ∈ I, H i ≤ 2^j*W)
    (lo : 2^j*W ≤ x) (hi : x < 2^j*(W+1)) (size : x < 2^n)
    (c : Clock x t d) (few : count t x ≤ k) (o : x%2=1) :
    k ≤ votes I R H (2^j*W) (2^j*(W+1)) (2^k*n) k t' d' ↔ t'=t ∧ d'=d := by
  obtain ⟨zs,h⟩ := odd_chain c o
  rw [h.count_eq] at few
  have := h.bound (u:=0) (by simpa using size : 2^0*x < 2^n) few
  exact p.odd cnt high h few lo hi.le (by omega)

end ConjectureLab.Collatz.PrefixRuns
