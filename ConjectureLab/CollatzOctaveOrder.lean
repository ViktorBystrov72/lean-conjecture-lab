module

public import ConjectureLab.CollatzOctaveGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A rank for the terminal point of a folded window

Cumulative division counts after adding the octave level form a
schedule. For a fixed length these schedules are ordered by their
backward differences. Earlier ranks cannot have substantially larger
terminal values, by a bound on the affine correction.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Octave

open Finset

def cut (m l : ℕ) (Y T : ℕ → ℕ) : Finset ℕ :=
  (range l).filter fun i => 1054*i+665*row m Y T l ≤ 1054*l+665*row m Y T i

def rank (m l : ℕ) (Y T : ℕ → ℕ) := (cut m l Y T).card

theorem rank_le (m l : ℕ) (Y T : ℕ → ℕ) : rank m l Y T ≤ l :=
  (card_filter_le _ _).trans (card_range l).le

variable {m i j l : ℕ} {Y T Z U : ℕ → ℕ}

namespace Block

variable (a : Block m l Y T) (b : Block m l Z U)

include a b in
theorem rank_lt (u : i ≤ l)
    (p : row m Z U l + row m Y T i < row m Y T l + row m Z U i) :
    rank m l Y T < rank m l Z U := by
  have v : i < l := lt_of_le_of_ne u (fun e => by rw [e] at p; omega)
  apply card_lt_card
  constructor
  · intro j hj
    obtain ⟨h,q⟩ := mem_filter.mp hj
    have t := (mem_range.mp h).le
    have g := a.grid u t
    have k := b.grid t u
    have diff : row m Y T j + row m Z U i ≤ row m Y T i + row m Z U j + 1 := by omega
    exact mem_filter.mpr ⟨h,by omega⟩
  intro f
  have g := a.grid u le_rfl
  have k := b.grid le_rfl u
  have z : i ∈ cut m l Z U := mem_filter.mpr ⟨mem_range.mpr v,by omega⟩
  have t := (mem_filter.mp (f z)).2
  omega

theorem order_of_rank
    (p : rank m l Y T < rank m l Z U) :
    ∃ i < l, row m Z U l + row m Y T i < row m Y T l + row m Z U i := by
  by_contra! h
  refine p.not_ge (card_le_card ?_)
  intro i hi
  obtain ⟨v,w⟩ := mem_filter.mp hi
  have t := h i (mem_range.mp v)
  exact mem_filter.mpr ⟨v,by omega⟩

include a b in
theorem same_schedule (p : rank m l Y T = rank m l Z U) :
    ∀ i ≤ l, row m Y T i = row m Z U i := by
  have d (i : ℕ) (u : i ≤ l) :
      row m Z U l + row m Y T i = row m Y T l + row m Z U i :=
    le_antisymm (le_of_not_gt (fun h => p.symm.not_lt (b.rank_lt a u h)))
      (le_of_not_gt (fun h => p.not_lt (a.rank_lt b u h)))
  have z := d 0 (Nat.zero_le _)
  rw [a.origin,b.origin,add_zero,add_zero] at z
  intro i hi
  have f := d i hi
  omega

private theorem affine (r₀ : Run Y T) (q : 2^71 ≤ m)
    (h : ∀ j, m ≤ Y j) (u : i ≤ 93) :
    3^i*Y 0 ≤ 2^(T i)*Y i ∧
    m*(2^(T i)*Y i) ≤ (m+i)*(3^i*Y 0) := by
  induction i with
  | zero => simp [r₀.zero]
  | succ i ih =>
    obtain ⟨f,g⟩ := ih (by omega)
    have s : T i < T (i+1) := r₀.inc (Nat.lt_succ_self i)
    have e : 2^(T (i+1))*Y (i+1) = 2^(T i)*(3*Y i+1) := by
      rw [r₀.edge i,← mul_assoc,← pow_add,Nat.add_sub_of_le s.le]
    rw [e,pow_succ]
    constructor
    · linarith only [f, Nat.zero_le (2^(T i))]
    have r : m+i ≤ 3*Y i := by have := h i; omega
    have w := Nat.mul_le_mul_left (2^(T i)) r
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m+i)
    linarith only [Nat.mul_le_mul_left (m+i+1) g,Nat.mul_le_mul_left m w]

include a

theorem suffix (u : i ≤ l) :
    3^(l-i)*m ≤ 2^(row m Y T l-row m Y T i)*Y l ∧
    m*(2^(row m Y T l-row m Y T i)*Y l) ≤ (m+l)*(3^(l-i)*(2*m)) := by
  obtain ⟨f,g⟩ := affine (a.run.shift i) a.base (fun j => a.above (i+j))
    ((Nat.sub_le l i).trans a.short)
  simp only [Nat.add_sub_of_le u,add_zero] at f g
  obtain ⟨x,z⟩ := brackets a.pos (a.above i)
  have j := a.grid le_rfl u
  have mono : row m Y T i ≤ row m Y T l := by
    rcases u.eq_or_lt with rfl|t
    · exact le_rfl
    omega
  rw [a.end_row,row] at mono ⊢
  have d : T l-T i = level m (Y i) + (T l-(T i+level m (Y i))) := by omega
  rw [d,pow_add] at f g
  have p : 0 < 2^level m (Y i) := by positivity
  constructor
  · apply Nat.le_of_mul_le_mul_left _ p
    linarith only [f,Nat.mul_le_mul_left (3^(l-i)) x]
  apply Nat.le_of_mul_le_mul_left _ p
  have k := Nat.mul_le_mul (Nat.add_le_add_left (Nat.sub_le l i) m)
    (Nat.mul_le_mul_left (3^(l-i)) z.le)
  linarith only [g,k]

include b in
theorem ordered_terminal (p : rank m l Y T < rank m l Z U) :
    Y l ≤ Z l + 2*l := by
  obtain ⟨i,u,f⟩ := order_of_rank p
  have g := (a.suffix u.le).2
  have k := (b.suffix u.le).1
  let A := row m Y T l-row m Y T i
  let B := row m Z U l-row m Z U i
  have h : B+1 ≤ A := by
    have t := b.grid le_rfl u.le
    unfold A B
    omega
  have v := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (Y l)
    (Nat.pow_le_pow_right (by decide : 0 < 2) h))
  rw [pow_succ] at v
  have e := Nat.mul_le_mul_left (2*(m+l)) k
  have z := Nat.mul_le_mul_left (2^B*l) b.last.le
  have s := a.pos
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*m*2^B)
  change m*(2^A*Y l) ≤ (m+l)*(3^(l-i)*(2*m)) at g
  change 2*(m+l)*(3^(l-i)*m) ≤ 2*(m+l)*(2^B*Z l) at e
  linarith only [g,v,e,z]

end Block
end ConjectureLab.Collatz.Returns.Octave
