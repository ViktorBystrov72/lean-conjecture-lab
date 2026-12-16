module

public import ConjectureLab.CollatzDiagonalSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Rational base 2^b / 3^a -/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

open Partners Positions Delays

variable {x y z i j n w a b : ℕ}

/-- The quotient after removing the i least significant digits. -/
def cut (b a x i : ℕ) := orbit (fun r => (3^a*r)/2^b) i x

def digit (b a x i : ℕ) := (3^a*cut b a x i)%2^b

theorem cut_zero (b a x : ℕ) : cut b a x 0 = x := rfl

theorem cut_succ (b a x i : ℕ) :
    cut b a x (i+1) = (3^a*cut b a x i)/2^b := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih ((3^a*x)/2^b)

theorem cut_add (b a x i j : ℕ) :
    cut b a x (i+j) = cut b a (cut b a x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, cut_succ, ih, cut_succ b a (cut _ _ _ i)]

theorem digit_bound (b a x i : ℕ) : digit b a x i < 2^b :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem digit_eq (b a x i : ℕ) :
    3^a*cut b a x i = 2^b*cut b a x (i+1) + digit b a x i := by
  rw [digit,cut_succ,Nat.div_add_mod]

def permitted (b a d : ℕ) : Prop :=
  ∃ w, Pattern b a w ∧ 3^a+w+d = 2^b

theorem block_digit :
    block b a (x+1) (y+1) ↔ permitted b a (digit b a x 0) ∧ cut b a x 1 = y := by
  have f := digit_eq b a x 0
  rw [cut_zero,Nat.zero_add] at f
  constructor
  · rintro ⟨w,p,g,h⟩
    rw [Nat.mul_succ,Nat.mul_succ] at h
    let d := 2^b-(3^a+w)
    have v : 3^a+w+d=2^b := Nat.add_sub_of_le g
    have t : d < 2^b := by
      have : 0 < 3^a := by positivity
      omega
    have m : 3^a*x=2^b*y+d := by omega
    have u : digit b a x 0 = d := by
      rw [digit,cut_zero,m,Nat.mul_add_mod,Nat.mod_eq_of_lt t]
    refine ⟨⟨w,p,by rw [u,v]⟩,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b)
    omega
  rintro ⟨⟨w,p,h⟩,rfl⟩
  exact ⟨w,p,by omega,by rw [Nat.mul_succ,Nat.mul_succ]; omega⟩

theorem chain_digits :
    chain b a (x+1) n (y+1) ↔
    (∀ j < n, permitted b a (digit b a x j)) ∧ cut b a x n = y := by
  induction n generalizing y with
  | zero => simp [chain,cut_zero]
  | succ n ih =>
    constructor
    · rintro ⟨z,q,h⟩
      have p := (show 0 < orbit shortcut (b*n) (x+1) from
        shortcut_positive (Nat.succ_pos _) _)
      rw [q.path.1] at p
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
      obtain ⟨l,rfl⟩ := ih.mp q
      obtain ⟨t,u⟩ := block_digit.mp h
      rw [cut_add b a x n 1]
      rw [Nat.forall_lt_succ_right]
      exact ⟨⟨l,t⟩,u⟩
    rw [Nat.forall_lt_succ_right, cut_add b a x n 1]
    rintro ⟨⟨l,t⟩,u⟩
    exact ⟨_,ih.mpr ⟨l,rfl⟩,block_digit.mpr ⟨t,u⟩⟩

theorem rational_criterion (b a x n : ℕ) :
    success b a (x+1) n ↔
    (∀ j < n, permitted b a (digit b a x j)) ∧ cut b a x n = 3 :=
  (success_iff (Nat.succ_pos x)).trans chain_digits

end ConjectureLab.Collatz.Diagonal
