module

public import ConjectureLab.CollatzMidpointSections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The displacement set of a repeating finite-rank start

Every lap gives a finite description by parallel rays. Their
initial points lie in a bounded part of the two coordinate strips.
The bounds use the rank and the two parameters of the lap.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

def Seed (n p q t u : ℕ) : Prop := Match n t u ∧ (t < p ∨ u < q)

theorem seed_iff (h : Same (orbit grow q n) (2^p*n)) (pp : 0 < p) :
    Match n t u ↔ ∃ a b j, Seed n p q a b ∧ t = j*p+a ∧ u = j*q+b := by
  constructor
  · induction t using Nat.strong_induction_on generalizing u with
    | ind t ih =>
      intro m
      by_cases small : t < p ∨ u < q
      · exact ⟨_,_,0,⟨m,small⟩,by simp,by simp⟩
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p ≤ t)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q ≤ u)
      obtain ⟨a,b,s,f,rfl,rfl⟩ := ih i (by omega) ((lap_translate h).mp m)
      exact ⟨a,b,s+1,f,by rw [Nat.succ_mul]; omega,by rw [Nat.succ_mul]; omega⟩
  rintro ⟨a,b,j,f,rfl,rfl⟩
  exact (lap_translate_many h j).mpr f.1

theorem Seed.bounds (a : Seed n p q t u) (pn : 0 < n) (r : Rank n k) :
    t < p+k+4*q+2 ∧ u < p+k+q := by
  obtain ⟨c,d⟩ := a.1.bounds pn r
  have w := (worst_bounds u).2
  have s := a.2
  omega

theorem rays (h : Same (orbit grow q n) (2^p*n)) (pp : 0 < p)
    (pn : 0 < n) (r : Rank n k) :
    ∃ S : Finset (ℕ × ℕ),
      (∀ z ∈ S, z.1 < p+k+4*q+2 ∧ z.2 < p+k+q) ∧
      ∀ t u, Match n t u ↔ ∃ z ∈ S, ∃ j, t = j*p+z.1 ∧ u = j*q+z.2 := by
  classical
  let s := ((range (p+k+4*q+2)) ×ˢ (range (p+k+q))).filter
    fun z => Seed n p q z.1 z.2
  refine ⟨s,fun z hz => Seed.bounds (mem_filter.mp hz).2 pn r,fun t u => ?_⟩
  rw [seed_iff h pp]
  constructor
  · rintro ⟨a,b,j,f,l,g⟩
    obtain ⟨y,w⟩ := f.bounds pn r
    exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr y,mem_range.mpr w⟩,f⟩,j,l,g⟩
  rintro ⟨z,hz,j,l,g⟩
  exact ⟨_,_,j,(mem_filter.mp hz).2,l,g⟩

theorem strip (h : Same (orbit grow q n) (2^p*n)) (pp : 0 < p)
    (pn : 0 < n) (r : Rank n k) (m : Match n t u) :
    t*q ≤ u*p+(p+k+4*q+2)*q ∧ u*p ≤ t*q+(p+k+q)*p := by
  obtain ⟨a,b,j,f,rfl,rfl⟩ := (seed_iff h pp).mp m
  obtain ⟨x,y⟩ := f.bounds pn r
  have l := Nat.mul_le_mul_right q x.le
  have u := Nat.mul_le_mul_right p y.le
  rw [add_mul,add_mul (j*q),mul_right_comm j p]
  omega

theorem direction (h : Same (orbit grow q n) (2^p*n)) (pp : 0 < p)
    (pn : 0 < n) (r : Rank n k) (m : ∀ j, Match n (j*t) (j*u)) :
    t*q = u*p := by
  let N := (p+k+4*q+2)*q+(p+k+q)*p+1
  obtain ⟨a,b⟩ := strip h pp pn r (m N)
  rw [mul_assoc N t,mul_assoc N u] at a b
  rcases lt_trichotomy (t*q) (u*p) with l|l|l
  · have c := Nat.mul_le_mul_left N l
    rw [Nat.mul_succ] at c
    dsimp [N] at *
    omega
  · exact l
  have c := Nat.mul_le_mul_left N l
  rw [Nat.mul_succ] at c
  dsimp [N] at *
  omega

end
end Midpoints
end ConjectureLab.Collatz
