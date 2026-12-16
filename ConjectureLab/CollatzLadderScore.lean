module

public import ConjectureLab.CollatzOctavePopulation
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A charge bound with a penalty above twice a common floor

Use the ranks of the logarithms after dividing out the physical octave
levels. Each input above twice the floor costs at least 1/4 of reciprocal
mass. Periodic summation uses full windows even at the end of a lap.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Ladder

noncomputable section
open Finset Real Octave

variable {Y T : ℕ → ℕ} {m y n d : ℕ}

def marked (m y : ℕ) : ℝ := 3*m*charge y + (flag m y:ℝ)/4

def compressed (m y : ℕ) : ℝ := (y:ℝ)/2^level m y

theorem compressed_bounds (p : 0 < m) (q : m ≤ y) :
    (m:ℝ) ≤ compressed m y ∧ compressed m y < 2*m := by
  obtain ⟨a,b⟩ := brackets p q
  unfold compressed
  constructor
  · rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast a
  rw [div_lt_iff₀ (by positivity),mul_comm (2*(m:ℝ))]
  exact_mod_cast b

theorem marked_bound (p : 10000 ≤ m) (q : m ≤ y) :
    compressed m y * marked m y ≤ m := by
  have a := charge_bounds (p.trans q)
  have b := mul_le_mul_of_nonneg_left a.2.2 (Nat.cast_nonneg (α:=ℝ) m)
  have u : 0 < m := by omega
  unfold marked flag
  split
  · rename_i e
    rw [compressed,e,pow_zero,div_one,Nat.cast_zero]
    linarith only [b]
  rename_i e
  have h := compressed_bounds u q
  have v : 2*compressed m y ≤ y := by
    have w : (2:ℝ) ≤ 2^level m y :=
      by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ level m y)
    have z := mul_le_mul_of_nonneg_right w ((Nat.cast_nonneg _).trans h.1)
    unfold compressed at z ⊢
    rwa [mul_div_cancel₀ _ (by positivity : (2:ℝ)^level m y ≠ 0)] at z
  have z := mul_le_mul_of_nonneg_right v
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) a.1)
  rw [Nat.cast_one]
  linarith only [h.2,b,z]

theorem gridded (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0)) (m : ℕ) :
    Gridded (fun i => log (compressed m (Y i))) := by
  have loc (i : ℕ) (p : i < 665) :
      log (Y 0) + point m Y T i*pitch ≤ log (compressed m (Y i)) ∧
      log (compressed m (Y i)) ≤ log (Y 0) + point m Y T i*pitch + 1/10000 := by
    have a : High (2^71) (Y 0) (T i+i) := fun j _ => h j
    have b := a.index_bound (r.follow i).2 p
    rw [(r.follow i).1] at b
    have v : 0 < Y i := by have := r.odd i; omega
    rw [compressed,log_div (by positivity) (by positivity),log_pow]
    unfold point row
    push_cast
    unfold pitch at *
    constructor <;> linarith only [b.1,b.2]
  refine ⟨point m Y T,fun _ u _ v => point_unique u v,?_⟩
  intro i u j v
  linarith only [(loc i u).1,(loc j v).2]

private theorem series :
    ∑ i ∈ range 665, exp (-pitch)^i ≤ 665*(7222/10000)*(9999/10000) := by
  have e := geom_sum_mul (exp (-pitch)) 665
  have a : exp (-pitch)^665 = 1/2 := by
    rw [← exp_nat_mul,show ((665:ℕ):ℝ)*(-pitch) = -log 2 by unfold pitch; push_cast; ring,
      exp_neg,exp_log (by norm_num),one_div]
  rw [a] at e
  have p : 1.00104232 * exp (-pitch) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [pitch_bounds.1,add_one_le_exp pitch]
  have l := mul_le_mul_of_nonneg_left p
    (show 0 ≤ ∑ i ∈ range 665, exp (-pitch)^i from sum_nonneg fun _ _ => by positivity)
  linarith only [l,e]

private theorem term (p : 10000 ≤ m) (q : m ≤ y)
    (l : (d:ℝ)*pitch ≤ log (compressed m y) - log m + 1/10000) :
    9999/10000*marked m y ≤ exp (-pitch)^d := by
  have z : 0 < m := by omega
  have f : (0:ℝ) < compressed m y :=
    (Nat.cast_pos.mpr z).trans_le (compressed_bounds z q).1
  have v := exp_le_exp.mpr (show -(1/10000) + log m ≤
      log (compressed m y) + d*(-pitch) by linarith only [l])
  rw [exp_add,exp_add,exp_log (by positivity),exp_log f,exp_nat_mul] at v
  have t : (9999:ℝ)/10000 ≤ exp (-(1/10000)) := by
    linarith only [add_one_le_exp (-(1/10000))]
  have a := mul_le_mul_of_nonneg_left (marked_bound p q) (by norm_num : (0:ℝ) ≤ 9999/10000)
  apply le_of_mul_le_mul_left _ f
  linarith only [a,(mul_le_mul_of_nonneg_right t (Nat.cast_nonneg m)).trans v]

theorem block (r : Run Y T) (h : ∀ k, m ≤ orbit step k (Y 0)) (p : 2^71 ≤ m) :
    ∑ i ∈ range 665, marked m (Y i) ≤ 665*(7222/10000) := by
  have b (i : ℕ) : m ≤ Y i := by rw [← (r.follow i).1]; exact h _
  obtain ⟨j,_,f,u,v⟩ := (gridded r (fun k => p.trans (h k)) m).order
  have z : 0 < m := by omega
  have e := log_le_log (Nat.cast_pos.mpr z) (compressed_bounds z (b j)).1
  have w (i : ℕ) (l : i ∈ range 665) :
      9999/10000*marked m (Y i) ≤ exp (-pitch)^(f i) := by
    apply term (by omega) (b i)
    linarith only [e,u i (mem_range.mp l)]
  have a := sum_le_sum w
  rw [← mul_sum,v (fun i => exp (-pitch)^i)] at a
  linarith only [a,series]

theorem period_sum {A : Type*} [AddCancelCommMonoid A] (s : Function.Periodic Y n)
    (F : ℕ → A) (j : ℕ) :
    ∑ i ∈ range n, F (Y (i+j)) = ∑ i ∈ range n, F (Y i) := by
  have d : ∑ i ∈ range (n+j), F (Y i) = ∑ i ∈ range (j+n), F (Y i) := by
    rw [Nat.add_comm n j]
  rw [sum_range_add,sum_range_add] at d
  have e (i : ℕ) : Y (i+n) = Y i := s i
  simp only [Nat.add_comm n,e,Nat.add_comm j] at d
  rw [add_comm] at d
  exact (add_left_cancel d).symm

theorem cycle_score (r : Run Y T) (h : ∀ k, m ≤ orbit step k (Y 0)) (p : 2^71 ≤ m)
    (s : Function.Periodic Y n) :
    3*m*(∑ i ∈ range n, charge (Y i)) + (Octave.count m Y n:ℝ)/4 ≤ n*(7222/10000) := by
  have a (i : ℕ) (_ : i ∈ range n) :
      ∑ j ∈ range 665, marked m (Y (i+j)) ≤ 665*(7222/10000) := by
    apply block (r.shift i) _ p
    intro k
    rw [add_zero,← (r.follow i).1,← travel]
    exact h _
  have d := sum_le_sum a
  rw [sum_comm] at d
  simp only [period_sum s (marked m),sum_const,card_range,nsmul_eq_mul] at d
  simp only [marked,sum_add_distrib,← mul_sum,← sum_div,← Nat.cast_sum] at d
  unfold Octave.count
  push_cast only [Nat.cast_ofNat] at d
  linarith only [d]

end
end ConjectureLab.Collatz.Returns.Ladder
