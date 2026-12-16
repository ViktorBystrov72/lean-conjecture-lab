module

public import ConjectureLab.CollatzDelayInverse
public import ConjectureLab.CollatzDelayPositions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First visits by whole odd runs

An algebraic description specifies the successive odd starts. It needs
two identities per run and no trajectory beyond the final one.
-/

@[expose] public section
namespace ConjectureLab.Collatz.PrefixRuns

open Delays Partners

variable {x y z a b q t d k n u : ℕ} {xs : List ℕ}

/-- The equations for an odd run followed by the intervening halvings. -/
structure Block (x a b y : ℕ) : Prop where
  gt : 1 < x
  ones : 0 < a
  zeros : 0 < b
  share : ∃ q : ℕ, x+1 = 2^a*q ∧ 2^b*y+1 = 3^a*q

/-- Complete description from an odd start. The list holds the starts
of the nonempty runs and omits the terminal 1. -/
inductive Chain : ℕ → List ℕ → ℕ → ℕ → Prop where
  | done : Chain 1 [] 0 0
  | step {x a b y t d : ℕ} {xs : List ℕ} (e : Block x a b y)
      (tail : Chain y xs t d) : Chain x (x::xs) (a+b+t) (a+d)

theorem Block.odd (e : Block x a b y) : x%2=1 := by
  obtain ⟨q,h,_⟩ := e.share
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.ones.ne'
  rw [pow_succ',mul_assoc] at h
  omega

theorem Chain.odd (c : Chain x xs t d) : x%2=1 := by
  cases c with
  | done => rfl
  | step e _ => exact e.odd

theorem Chain.pos (c : Chain x xs t d) : 0 < x := by have := c.odd; omega

theorem pad_clock (c : Clock y t d) (u : ℕ) :
    Clock (2^u*y) (u+t) d := by
  refine ⟨Nat.mul_pos (Nat.two_pow_pos _) c.pos,?_,?_⟩
  · rw [grow_scale,c.hit,pow_add]
  intro j l s e
  rw [grow_scale] at e
  obtain ⟨v,h⟩ := cancel_power e
  exact c.earlier j l v h

private theorem climb (c : Clock y t d) (p : 1 < x)
    (v : x+1=2^a*q) (w : y+1=3^a*q) : Clock x (a+t) (a+d) := by
  induction a generalizing x q with
  | zero =>
    simp only [pow_zero,one_mul] at v w
    simpa [show x=y by omega] using c
  | succ a ih =>
    rw [pow_succ',mul_assoc] at v w
    let z := (3*x+1)/2
    have h : z+1=2^a*(3*q) := by
      rw [mul_left_comm]
      unfold z
      omega
    have j : y+1=3^a*(3*q) := by rw [mul_left_comm,w]
    have f := ih (x:=z) (by unfold z; omega) h j
    have g := f.prepend (x:=x) (g:=1) p (by omega) (by unfold z; omega)
    rwa [show a.succ+t=1+(a+t) by omega,show a.succ+d=a+d+1 by omega]

theorem Block.clock (e : Block x a b y) (c : Clock y t d) :
    Clock x (a+b+t) (a+d) := by
  obtain ⟨q,h,l⟩ := e.share
  rw [Nat.add_assoc]
  exact climb (pad_clock c b) e.gt h l

theorem Chain.clock (c : Chain x xs t d) : Clock x t d := by
  induction c with
  | done => exact ⟨by decide,rfl,by simp⟩
  | step e _ ih => exact e.clock ih

theorem Chain.arrival (c : Chain x xs t d) (u : ℕ) :
    Arrival (2^u*x) (u+t+d) := (pad_clock c.clock u).first.2

theorem Block.unit (e : Block x a b y) : ¬3 ∣ y := by
  obtain ⟨q,_,h⟩ := e.share
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.ones.ne'
  rw [pow_succ',mul_assoc] at h
  intro k
  have : 3 ∣ 2^b*y := dvd_mul_of_dvd_right k _
  omega

/-- Multiplicative form of the per-run error bound. -/
theorem Block.bracket (e : Block x a b y) :
    3^a*x ≤ 2^(a+b)*y ∧ 2^(a+b)*y ≤ 3^a*(x+1) := by
  obtain ⟨q,h,l⟩ := e.share
  have w : 3^a*(x+1) = 2^(a+b)*y+2^a := by
    rw [h, mul_left_comm, ← l, pow_add]
    ring
  have f : 2^a ≤ (3:ℕ)^a := Nat.pow_le_pow_left (by decide) _
  rw [mul_add,mul_one] at w ⊢
  have := Nat.two_pow_pos a
  omega

theorem Block.size (e : Block x a b y) (hx : x < 2^n) :
    a ≤ n ∧ y < 2^(2*n) := by
  obtain ⟨q,h,l⟩ := e.share
  have pq : 0 < q := Nat.pos_of_ne_zero (by intro r; rw [r,mul_zero] at h; omega)
  have r : 2^a ≤ (2:ℕ)^n := (Nat.le_mul_of_pos_right _ pq).trans (h ▸ hx)
  have a0 : a ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp r
  have s : 3^a ≤ (2:ℕ)^a * 2^a := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hi : 3^a*q ≤ 2^(2*n) := by
    rw [two_mul,pow_add]
    apply (Nat.mul_le_mul_right q s).trans
    rw [mul_assoc, ← h]
    exact Nat.mul_le_mul r hx
  have : y ≤ 2^b*y := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  omega

theorem Chain.odd_bound (c : Chain x xs t d) (hx : x < 2^n) :
    d+n ≤ 2^xs.length*n := by
  induction c generalizing n with
  | done => simp
  | step e _ ih =>
    obtain ⟨r,h⟩ := e.size hx
    have := ih h
    rw [List.length_cons,pow_succ,mul_assoc]
    omega

theorem Chain.bound (c : Chain x xs t d) (hx : 2^u*x < 2^n)
    (hk : xs.length ≤ k) : d+n ≤ 2^k*n := by
  have x0 : x < 2^n := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos u)).trans_lt hx
  exact (c.odd_bound x0).trans (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) hk))

end ConjectureLab.Collatz.PrefixRuns
