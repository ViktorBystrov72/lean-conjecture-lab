module

public import ConjectureLab.CollatzSparseHeightGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Counting dyadic indices without locating the exceptional intervals

The sole analytic input here is the interval conclusion of Theorem 1.2
of Evertse and Ferretti, for the three systems of forms used in
CollatzSparseHeightGrid. The values Q are indexed by positive integers R.
No effectivity assumption is made on the real interval endpoints.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open Finset Real

noncomputable section

variable {n R M : ℕ}

def parameter (R : ℕ) : ℝ := 2^(8*R)

def width (n : ℕ) : ℝ := 8192 * n * log (6*n)

def number (n : ℕ) : ℝ :=
  10^5 * 4^n * (n:ℝ)^10 * (8192*(n:ℝ))^2 * log (6*n*(8192*(n:ℝ)))

/-- Theorem 1.2 with reciprocal exponent 8192 n and the structured
exceptional space removed using (1.7) of the same paper. -/
def Intervals : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (o : Fin n) (w : Triple n), Admissible w →
    ∃ M : ℕ, (M:ℝ) ≤ number n ∧ ∃ q : Fin M → ℝ, (∀ i, 1 ≤ q i) ∧
      ∀ (R : ℕ), 0 < R → ∀ z : Fin n → ℤ, Nondegenerate z → Small o w R z →
        parameter R < (n:ℝ)^(8192*n) ∨
          ∃ i, q i ≤ parameter R ∧ parameter R < q i ^ width n

theorem number_bound (hn : 0 < n) (h : (M:ℝ) ≤ number n) :
    M ≤ 2^59 * 4^n * n^14 := by
  have u := log_le_sub_one_of_pos
    (by positivity : (0:ℝ) < 6*n*(8192*(n:ℝ)))
  have v : log (6*n*(8192*(n:ℝ))) ≤ 6*n*(8192*(n:ℝ)) := by linarith only [u]
  have a := mul_le_mul_of_nonneg_left v
    (by positivity : (0:ℝ) ≤ 10^5 * 4^n * (n:ℝ)^10 * (8192*(n:ℝ))^2)
  have b : (M:ℝ) ≤ 2^59 * 4^n * (n:ℝ)^14 := by
    refine (h.trans a).trans ?_
    have c := mul_nonneg (show (0:ℝ) ≤ 2^59-10^5*8192^3*6 by norm_num)
      (show (0:ℝ) ≤ 4^n*(n:ℝ)^14 by positivity)
    linarith only [c]
  exact_mod_cast b

theorem width_bound (hn : 0 < n) :
    width n ≤ ((49152*n^2 : ℕ) : ℝ) := by
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ) < 6*n)
  unfold width
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) n]

theorem initial_bound (h : parameter R < (n:ℝ)^(8192*n)) :
    Nat.log 2 R < 2^11*n^2 := by
  unfold parameter at h
  have a : (2:ℕ)^(8*R) < n^(8192*n) := by exact_mod_cast h
  have b := a.trans_le (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le _)
  rw [← pow_mul] at b
  have c := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp b
  exact (Nat.log_le_self 2 R).trans_lt (by nlinarith only [c,Nat.zero_le (n^2)])

theorem ratio_bound {q : ℝ} {r : ℕ} (hn : 0 < n) (pq : 1 ≤ q)
    (lo : q ≤ parameter r) (hi : parameter R < q ^ width n) :
    R < r*(49152*n^2) := by
  have a := hi.trans_le (rpow_le_rpow_of_exponent_le pq (width_bound hn))
  rw [rpow_natCast] at a
  have b := a.trans_le (pow_le_pow_left₀ (zero_le_one.trans pq) lo _)
  unfold parameter at b
  rw [← pow_mul, mul_assoc] at b
  have c : 8 * R < 8 * (r * (49152*n^2)) :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp b
  omega

/-- A multiplicative interval of ratio d meets at most d+1 scales. -/
theorem scale_strip {r d : ℕ} (pr : 0 < r) (lo : r ≤ R) (hi : R < r*d) :
    Nat.log 2 R ∈ (range (d+1)).image (Nat.log 2 r + ·) := by
  have lo' : Nat.log 2 r ≤ Nat.log 2 R := Nat.log_mono_right lo
  have h : R < 2^(Nat.log 2 r + 1 + d) := by
    rw [pow_add]
    exact hi.trans_le (Nat.mul_le_mul
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le Nat.lt_two_pow_self.le)
  have hi' := Nat.log_lt_of_lt_pow (show R ≠ 0 by omega) h
  exact mem_image.mpr ⟨Nat.log 2 R-Nat.log 2 r,mem_range.mpr (by omega),by omega⟩

theorem interval_count (hn : 0 < n) (q : ℝ) (pq : 1 ≤ q) :
    ∃ E : Finset ℕ, E.card ≤ 2^16*n^2 ∧
      ∀ R : ℕ, 0 < R → q ≤ parameter R → parameter R < q ^ width n →
        Nat.log 2 R ∈ E := by
  classical
  by_cases ex : ∃ r : ℕ, 0 < r ∧ q ≤ parameter r
  · let r := Nat.find ex
    have pr : 0 < r ∧ q ≤ parameter r := Nat.find_spec ex
    refine ⟨(range (49152*n^2+1)).image (Nat.log 2 r + ·),?_,?_⟩
    · have one : 1 ≤ n^2 := Nat.pow_pos hn
      exact card_image_le.trans ((card_range _).le.trans (by norm_num; omega))
    intro R pos lo hi
    exact scale_strip pr.1 (Nat.find_min' ex ⟨pos,lo⟩) (ratio_bound hn pq pr.2 hi)
  exact ⟨∅,by simp,fun R pos lo _ => (ex ⟨R,pos,lo⟩).elim⟩

theorem union_bound (hn : 0 < n) (bound : M ≤ 2^59 * 4^n * n^14)
    {E : Fin M → Finset ℕ} (count : ∀ i, (E i).card ≤ 2^16*n^2) :
    (range (2^11*n^2) ∪ univ.biUnion E).card ≤ 2^76*4^n*n^16 := by
  have h : (univ.biUnion E).card ≤ M * (2^16*n^2) := by
    refine card_biUnion_le.trans ?_
    have a := sum_le_sum (s:=univ) (fun i _ => count i)
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using a
  have b : 2^11*n^2 ≤ (2^59 * 4^n * n^14) * (2^16*n^2) :=
    (Nat.mul_le_mul_right _ (by norm_num : 2^11 ≤ 2^16)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  apply (card_union_le _ _).trans
  rw [card_range]
  exact (Nat.add_le_add b (h.trans (Nat.mul_le_mul_right _ bound))).trans_eq (by ring)

theorem Intervals.input (input : Intervals) : IntervalInput := by
  intro n hn o w ok
  have pn : 0 < n := by omega
  obtain ⟨M,mm,q,pq,cover⟩ := input n hn o w ok
  choose E count hit using fun i => interval_count pn (q i) (pq i)
  refine ⟨_,union_bound pn (number_bound pn mm) count,?_⟩
  intro R pos z nz small
  rcases cover R pos z nz small with h|⟨i,lo,hi⟩
  · exact mem_union_left _ (mem_range.mpr (initial_bound h))
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hit i R pos lo hi⟩)

end
end ConjectureLab.Collatz.Sparse.HeightGrid
