module

public import ConjectureLab.CollatzDigitDeterminant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One residue per coordinate along a short route

The two integer coordinates from the determinant calculation give
a bound proportional to the length of a basis vector divided by the
modulus. This gain is needed for a relative error on a single cell.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real LogTwoThree
open scoped Classical
noncomputable section

variable {p q d e Z a W b n m P H : ℕ}

def cell (L : Test) (m r u : ℕ) : Test :=
  fun t d => L t d ∧ t%m=r ∧ d%m=u

def quota (Z m : ℕ) : ℕ := (3*Z/m+1)*3

theorem quota_mul (u : m ≤ Z) : quota Z m*m ≤ 12*Z := by
  have e := Nat.div_mul_le_self (3*Z) m
  unfold quota
  linarith only [e,u]

theorem LongRow.budget (z : LongRow Z a W b n m) (hm : 0 < m) (l : P ≤ 2*m*Z)
    (L : Test) (r u : ℕ) : Budget (cell L m r u) P (quota Z m) := by
  intro t d
  let F := (range (P+1)).filter fun i => cell L m r u (t+i) (d+odds i)
  refine ⟨F,?_,fun i v g => mem_filter.mpr ⟨mem_range.mpr (by omega),g⟩⟩
  have w : 0 < Z := hm.trans_le z.large
  have f : quota Z m = ((range (3*Z/m+1)) ×ˢ range 3).card := by
    rw [card_product,card_range,card_range,quota]
  rw [f]
  apply card_le_card_of_injOn (fun i => (index Z a i/m,i/(Z*m)))
  · intro i h
    have v := mem_range.mp (mem_filter.mp h).1
    have c : i ≤ 2*m*Z := by omega
    have g : index Z a i/m ≤ 3*Z/m := Nat.div_le_div_right (z.index_bounds c).2
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le g),mem_range.mpr ?_⟩
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < Z*m)).mpr
    exact c.trans_lt (by nlinarith only [Nat.mul_pos w hm])
  intro i h j g y
  obtain ⟨l₁,_,s,t₁⟩ := mem_filter.mp h
  obtain ⟨l₂,_,v,t₂⟩ := mem_filter.mp g
  have i₀ := mem_range.mp l₁
  have j₀ := mem_range.mp l₂
  have x : t+i ≡ t+j [MOD m] := s.trans v.symm
  have y₁ : d+odds i ≡ d+odds j [MOD m] := t₁.trans t₂.symm
  exact z.unique (by omega) (by omega) (x.add_left_cancel' _) (y₁.add_left_cancel' _)
    (congrArg Prod.fst y) (congrArg Prod.snd y)

theorem Pair.long (z : Pair p d q e) (l : n*|diff p d| ≤ 1) (r : n*|diff q e| ≤ 1)
    (v : 4*m ≤ n) :
    ∃ a W b, LongRow (max p q) a W b n m := by
  have w : (p:ℝ)*e=q*(d:ℝ)+1 := by exact_mod_cast z.det
  have g : q*|diff p d|+p*|diff q e| = log 3 := by
    rw [abs_of_pos z.left,abs_of_neg z.right]
    unfold diff
    linear_combination log 3 * w
  have f : (n:ℝ) ≤ p+(q:ℝ) := by
    have y : 1 ≤ log 3 := by linarith only [log_three_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) n),
      congrArg (fun x : ℝ => n*x) g,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) q),
      mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) p)]
  have c : n ≤ p+q := by exact_mod_cast f
  rcases le_total p q with h|h
  · rw [max_eq_right h]
    exact ⟨e,p,d,by omega,Or.inr z.det,r,v⟩
  rw [max_eq_left h]
  exact ⟨d,q,e,by omega,Or.inl z.det,l,v⟩

private theorem error_estimate (z : Pair p d q e)
    (l : n*|diff p d| ≤ 1) (r : n*|diff q e| ≤ 1)
    {x y : ℝ} (lx : 0 ≤ x) (ux : x ≤ m) (ly : 0 ≤ y) (uy : y ≤ m) :
    -(m:ℝ) ≤ n*(x*diff p d+y*diff q e) ∧ n*(x*diff p d+y*diff q e) ≤ m := by
  rw [abs_of_pos z.left] at l
  rw [abs_of_neg z.right] at r
  have a := mul_le_mul_of_nonneg_left l lx
  have b := mul_le_mul_of_nonneg_left r ly
  have c := mul_nonneg (show 0 ≤ x*n by positivity) z.left.le
  have d := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ y*n by positivity) z.right.le
  constructor <;> linarith only [ux,uy,a,b,c,d]

/-- Use the left end of a small positive interval of log errors.
Nonnegativity makes the destination no larger than the source. -/
theorem prescribed (hm : 0 < m) (v : 4*m ≤ n) (h : Accuracy n H) (i j : ℕ) :
    ∃ P R : ℕ, P ≡ i [MOD m] ∧ odds P ≡ j [MOD m] ∧
      n*diff P (odds P) ≤ 2*m ∧ R*m ≤ 12*H ∧
      ∀ L r u, Budget (cell L m r u) P R := by
  have hn : 0 < n := by omega
  obtain ⟨p,d,q,e,z,w,t,l,r⟩ := small_basis hn h
  obtain ⟨a,W,b,c⟩ := z.long l r v
  let A := ((m:ℝ)/n)/log 2
  have l₂ : 0 < log 2 := log_pos (by norm_num)
  have b₀ : 0 ≤ A := by unfold A; positivity
  have f : A*log 2 = (m:ℝ)/n := div_mul_cancel₀ _ l₂.ne'
  have w₀ : 4*(m:ℝ) ≤ n := by exact_mod_cast v
  have s : A < 1 := by
    unfold A
    rw [div_lt_iff₀ l₂,div_lt_iff₀ (by positivity)]
    linarith only [w₀,mul_lt_mul_of_pos_right log_two_gt_d9 (by positivity : 0 < (n:ℝ))]
  obtain ⟨P,Q,x,y,I,J,lx,ux,ly,uy,hP,hQ⟩ := z.offset hm b₀ (le_refl 0) i j
  have cap : P ≤ 2*m*max p q := by
    have a : x*p ≤ m*(max p q:ℕ) := mul_le_mul ux
      (by exact_mod_cast le_max_left p q) (by positivity) (by positivity)
    have a' : y*q ≤ m*(max p q:ℕ) := mul_le_mul uy
      (by exact_mod_cast le_max_right p q) (by positivity) (by positivity)
    have y₀ : (P:ℝ) < 2*m*(max p q:ℕ)+1 := by linarith only [hP,s,a,a']
    exact Nat.le_of_lt_succ (by exact_mod_cast y₀)
  have g : diff P Q = (m:ℝ)/n + (x*diff p d+y*diff q e) := by
    unfold diff
    rw [hP,hQ,← f]
    ring
  have o : (n:ℝ)*((m:ℝ)/n) = m := mul_div_cancel₀ _ (by positivity)
  obtain ⟨low,high⟩ := error_estimate z l r lx ux ly uy
  have z₁ : 0 ≤ diff P Q := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (n:ℝ))
    rw [g]
    linarith only [o,low]
  have z₂ : n*diff P Q ≤ 2*m := by rw [g]; linarith only [o,high]
  have z₃ : diff P Q < log 3 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ n)
    linarith only [z₂,w₀,mul_lt_mul_of_pos_left log_three_gt_d9 (by positivity : 0 < (n:ℝ))]
  obtain rfl := (odds_of_error z₁ z₃).symm
  exact ⟨P,quota (max p q) m,I,J,z₂,
    (quota_mul c.large).trans (Nat.mul_le_mul_left _ (max_le w t)), c.budget hm cap⟩

end
end ConjectureLab.Collatz.ClockLaw
