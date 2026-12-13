module

public import ConjectureLab.CollatzMixingDifferences
public import ConjectureLab.CollatzMixingAverages
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Distributions of exponents in short intervals

The sample retains multiplicities. Its base component is uniform
on a complete ternary block. Each added coordinate is multiplied
by a power of three before being added to the exponent.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

/-- Uniform indices. Distinct indices may have the same value. -/
structure Sample where
  Index : Type
  points : Finset Index
  has : points.Nonempty
  value : Index → ℕ

variable {b a t r s m i j : ℕ} {z : ℂ} {S : Sample}

def wave (S : Sample) (z : ℂ) := 𝔼 i ∈ S.points, z^(4^(S.value i))

structure Bound (S : Sample) (t b a m : ℕ) : Prop where
  length : ∀ i ∈ S.points, S.value i < t
  zero : ∀ {z : ℂ}, z^(3^(b+1))=1 → z^3 ≠ 1 → wave S z = 0
  small : ∀ {z : ℂ}, z^(3^(a+1))=1 → z^3 ≠ 1 → ‖wave S z‖ ≤ 2/3^m

def block (b : ℕ) : Sample :=
  ⟨ℕ,range (3^b),nonempty_range_iff.mpr (by positivity),id⟩

theorem base (b m : ℕ) : Bound (block b) (3^b) b b m where
  length _ h := mem_range.mp h
  zero e v := complete e v
  small e v := by
    have g : wave (block b) _ = 0 := complete e v
    rw [g,norm_zero]
    positivity

def smooth (S : Sample) (r s : ℕ) : Sample :=
  ⟨S.Index × ℕ,S.points ×ˢ range (3^s),
    S.has.product (nonempty_range_iff.mpr (by positivity)),
    fun x => S.value x.1+3^r*x.2⟩

theorem smoothed (S : Sample) (r s : ℕ) (z : ℂ) :
    wave (smooth S r s) z =
      𝔼 i ∈ S.points, 𝔼 j ∈ range (3^s), (z^(scale r j))^(4^(S.value i)) := by
  unfold wave smooth
  dsimp only
  rw [expect_product]
  apply expect_congr rfl
  intro i _
  apply expect_congr rfl
  intro j _
  dsimp only
  rw [pow_add 4, mul_comm, pow_mul,scale]

theorem low (p : Bound S t b a m) (e : z^(3^(b+1))=1) (v : z^3 ≠ 1) (r s : ℕ) :
    wave (smooth S r s) z = 0 := by
  rw [smoothed,expect_comm]
  apply expect_eq_zero
  intro j _
  obtain ⟨h,g⟩ := rotate e v (3^r*j)
  exact p.zero h g

theorem corr (p : Bound S t b a m) (e : z^(3^(a+r+1+1))=1)
    (h : z^(3^(r+s+1)) ≠ 1) (pi : i ∈ range (3^s)) (pj : j ∈ range (3^s)) (ne : i ≠ j) :
    ‖𝔼 k ∈ S.points, (z^(scale r i))^(4^(S.value k)) *
      conj ((z^(scale r j))^(4^(S.value k)))‖ ≤ 2/3^m := by
  obtain ⟨u,v⟩ := drop e h (mem_range.mp pi) (mem_range.mp pj) ne
  simpa only [wave,delta,mul_pow,map_pow] using p.small u v

theorem square_step (x : ℝ) (m : ℕ) (u : x^2 ≤ 1/3^(2*m) + 2/3^(2*m)) : x ≤ 2/3^m := by
  have g : 1/(3:ℝ)^(2*m) + 2/3^(2*m) ≤ (2/3^m)^2 := by
    rw [mul_comm 2 m,pow_mul]
    field_simp
    norm_num
  exact le_of_sq_le_sq (u.trans g) (by positivity)

theorem advance (p : Bound S t b a (2*m)) (k : r+2*m=b) :
    Bound (smooth S r (2*m)) (t+3^b) b (a+r+1) m where
  length i hi := by
    obtain ⟨x,y⟩ := mem_product.mp hi
    have h := Nat.mul_lt_mul_of_pos_left (mem_range.mp y) (by positivity : 0 < (3:ℕ)^r)
    rw [← pow_add,k] at h
    exact Nat.add_lt_add (p.length _ x) h
  zero e v := low p e v _ _
  small {z} e v := by
    by_cases h : z^(3^(b+1)) = 1
    · rw [low p h v,norm_zero]
      positivity
    rw [smoothed]
    apply square_step
    rw [← k] at h
    have unit := Complex.norm_eq_one_of_pow_eq_one e (by positivity)
    have g := differencing S.has (by positivity : 0 < (3:ℕ)^(2*m))
      (fun i j => (z^(scale r j))^(4^(S.value i))) (by positivity : 0 ≤ (2:ℝ)/3^(2*m))
      (by intros; rw [norm_pow,norm_pow,unit,one_pow,one_pow]) (fun _ hj _ => corr p e h hj)
    push_cast at g
    exact g

/-- The total loss of precision from k differencing steps is
(2^(k+1) - 2)m before accounting for the extra digit per step. -/
theorem sample (k b m : ℕ) (e : 2^k*m ≤ b) :
    ∃ a S, a+2^(k+1)*m=(k+1)*b+k+2*m ∧ Bound S ((k+1)*3^b) b a m := by
  induction k generalizing m with
  | zero => exact ⟨b,block b,by simp,by simpa using base b m⟩
  | succ k ih =>
    have h : 2^k*(2*m) ≤ b := by rw [← mul_assoc,← pow_succ]; exact e
    obtain ⟨a,S,q,g⟩ := ih _ h
    have w := Nat.le_mul_of_pos_left (2*m) (Nat.two_pow_pos k)
    have l : b-2*m+2*m=b := by omega
    refine ⟨a+(b-2*m)+1,smooth S (b-2*m) (2*m),?_,?_⟩
    · rw [pow_succ 2 (k+1)]
      linarith only [l,q]
    · rw [add_mul (k+1),one_mul]
      exact advance g l

end
end Mixing
end ConjectureLab.Collatz
