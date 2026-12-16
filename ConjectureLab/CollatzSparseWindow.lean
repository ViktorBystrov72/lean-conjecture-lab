module

public import ConjectureLab.CollatzSparseMinimumResidue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reusing a two-run certificate away from the absolute minimum

At each cut only the common floor survives. A certified row
bounds both the odd count and the next height for two pairs.
Rows can be concatenated with any bound on the remaining pairs.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open HeightIncrements

section

variable {x y t i j d a b c k n p z m B D N C L : ℕ}

theorem of_height_le (v : h y ≤ n) : y < 2^n := by
  have u := (div_le_iff₀ HeightGrid.log_two_pos).mp v
  rw [← Real.log_pow] at u
  have l := (Real.log_le_log_iff (by positivity) (by positivity)) |>.mp u
  exact_mod_cast (show (y:ℝ)+1 ≤ 2^n from l)

theorem TwoRuns.at_floor (w : Piece x a c) (zeros : 0 < c)
    (px : 0 < x) (large : 200 ≤ orbit shortcut (a+c) x)
    (bound : 2^m ≤ orbit shortcut (a+c) x) (low : L ≤ x) (small : x < 2^n)
    (d : 2^b ∣ orbit shortcut (a+c) x + 1)
    (test : check n m C L B=true) : a+b ≤ B := by
  let W := 2^(B+1+C)
  unfold check at test
  dsimp only at test
  rw [Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨bn,cap,inv⟩,pass⟩ := test
  obtain ⟨an,len⟩ := w.first_zeros px zeros large small bound
  have cc : c ≤ C := by omega
  have wide : 2^(B+1+c) ∣ W := pow_dvd_pow 2 (by omega)
  by_contra! long
  have u := congruence w d long (Nat.two_pow_pos _) wide inv
  have h : x+1 < 2^(B+1+c) := (show x+1 ≤ 2^n from small).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have eq : residue W B a c = x+1 := Nat.mod_eq_of_modEq u.symm h
  have v1 := through_ok (j:=a) (n:=n+1) pass (Nat.lt_succ_of_le an)
  have v := through_ok (j:=c-1) (n:=C) v1 (by omega)
  rw [Nat.sub_add_cancel zeros,decide_eq_true_eq,eq] at v
  omega

structure Window (m n B N : ℕ) : Prop where
  bits : n ≤ B
  step : ∀ ⦃x t d : ℕ⦄, Path 2 d x t → (∀ s ≤ t, 2^m ≤ orbit shortcut s x) →
    x < 2^n → oddSteps t x ≤ B ∧ (0 < d → orbit shortcut t x < 2^N)

theorem Path.from_floor (w : Path 2 d x t) (floor : ∀ s ≤ t, 2^m ≤ orbit shortcut s x)
    (large : 200 ≤ 2^m) (small : x < 2^n)
    (test : TwoRuns.check n m C (2^m) B=true) : oddSteps t x ≤ B := by
  have low : 2^m ≤ x := floor 0 (by omega)
  cases w with
  | @step _ c _ u b _ pre link last =>
    cases pre with
    | @step _ _ _ _ a _ front _ first =>
      cases front
      simp only [orbit,Nat.zero_add] at first last floor ⊢
      rw [oddSteps_add,first.odds,last.odds]
      have y := floor (a+c) (by omega)
      exact TwoRuns.at_floor first (link (by decide)) (by omega)
        (large.trans y) y low small last.divides test

def windowTest (m n C B N : ℕ) : Bool :=
  decide (200 ≤ 2^m ∧ n ≤ B ∧ 200*n+117*B ≤ 200*N+396) &&
    TwoRuns.check n m C (2^m) B

theorem Window.checked (test : windowTest m n C B N=true) : Window m n B N := by
  rw [windowTest,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨big,nb,next⟩,check⟩ := test
  refine ⟨nb,?_⟩
  intro x t d w floor small
  have odds := w.from_floor floor big small check
  refine ⟨odds,fun last => of_height_le ?_⟩
  have h := w.two_height last (fun s le => big.trans (floor s le))
  have u : (oddSteps t x:ℝ) ≤ B := by exact_mod_cast odds
  have v : 200*(n:ℝ)+117*B ≤ 200*N+396 := by exact_mod_cast next
  linarith only [u,v,h,height_le small]

/-- A uniform bound with a height restriction on the source
and a common floor on every visited value. -/
def Allowance (m n k D : ℕ) : Prop :=
  ∀ ⦃x i t d : ℕ⦄, Path i d x t → (∀ s ≤ t, 2^m ≤ orbit shortcut s x) →
    x < 2^n → i ≤ k → oddSteps t x ≤ D

theorem Allowance.elementary (m n k : ℕ) : Allowance m n k (geometricCap n k) := by
  intro x i t d w floor size few
  have px : 0 < x := (Nat.two_pow_pos _).trans_le (floor 0 (by omega))
  exact w.geometric_cap px size few

theorem Allowance.le (e : Allowance m n k D) (up : D ≤ B) : Allowance m n k B := by
  intro x i t d w floor size few
  exact (e w floor size few).trans up

theorem Window.prepend (w : Window m n B N) (tail : Allowance m N k D) :
    Allowance m n (k+2) (B+D) := by
  intro x i t d path floor size few
  have px : 0 < x := (Nat.two_pow_pos _).trans_le (floor 0 (by omega))
  rcases lt_or_ge i 2 with short|long
  · have g := path.geometric px size
    have le := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 46/29) (show i ≤ 1 by omega)
    rw [pow_one] at le
    have b := mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 29*n)
    have lt : oddSteps t x ≤ n := by
      exact_mod_cast (show (oddSteps t x:ℝ) ≤ n by linarith only [b,g])
    exact (lt.trans w.bits).trans (Nat.le_add_right _ _)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le long
  obtain ⟨u,v,c,rfl,pre,link,rest⟩ := path.linked
  have ran := w.step pre (fun s le => floor s (by omega)) size
  rw [oddSteps_add]
  refine Nat.add_le_add ran.1 ?_
  rcases Nat.eq_zero_or_pos j with rfl|pj
  · cases rest
    exact Nat.zero_le _
  exact tail rest (fun s le => by
    rw [← shortcut_orbit_add]
    exact floor _ (by omega)) (ran.2 (link (by decide) pj)) (by omega)

theorem Minimum.allowance (e : Minimum z p) (few : ABC.valleys p z ≤ k)
    (low : 2^m ≤ z) (size : z < 2^n) (a : Allowance m n k D) :
    oddSteps p z ≤ D := by
  obtain ⟨d,path⟩ := Path.of_word z p
  exact a path (fun s le => low.trans (e.least s le)) size (e.pairs.le.trans few)

def allowanceTest (m n k D : ℕ) : Bool :=
  decide (200 ≤ 2^m ∧
    200*(117*n)*(317^k-200^k)+117*198*k*200^k <
      117*117*(D+1)*200^k+200*198*(317^k-200^k))

theorem Allowance.amortized (test : allowanceTest m n k D=true) : Allowance m n k D := by
  rw [allowanceTest,decide_eq_true_eq] at test
  intro x i t d path floor small few
  have hy : (2:ℝ) ≤ h x := by
    have y0 : 200 ≤ x := test.1.trans (floor 0 (by omega))
    have e := length_cost (l:=0) (x:=x) (t:=2) (by norm_num; omega)
    norm_num at e
    exact e
  have v := mul_le_mul (show 200*(117*h x-198) ≤ 200*(117*(n:ℝ)-198) by
      linarith only [height_le small])
    (sub_le_sub (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 317/200) few) (le_refl 1))
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 317/200)))
    (by linarith only [height_le small,hy])
  have ik : (i:ℝ) ≤ k := by exact_mod_cast few
  have r : 117*117*(oddSteps t x:ℝ) ≤
      200*(117*(n:ℝ)-198)*((317/200:ℝ)^k-1)+117*198*k := by
    linarith only [v,ik,(path.amortized (fun s le => test.1.trans (floor s le))).2]
  rw [div_pow,div_sub_one (by positivity),← mul_div_assoc,div_add' _ _ _ (by positivity),
    le_div_iff₀ (by positivity)] at r
  have a : 200^k ≤ (317:ℕ)^k := Nat.pow_le_pow_left (by decide) _
  have b :
      117*117*oddSteps t x*200^k+200*198*(317^k-200^k) ≤
        200*(117*n)*(317^k-200^k)+117*198*k*200^k := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast [Nat.cast_sub a]
    linarith only [r]
  by_contra! bad
  exact (b.trans_lt test.2).not_ge (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bad)) _)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
