module

public import ConjectureLab.CollatzSparseMinimumDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bound on all odd steps from a bound on the first two runs

The numerical test clears the geometric progression's denominator.
The parameter k counts the pairs allowed after the first two.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open HeightIncrements

section

variable {x y t i j d a b c k n p z m B D : ℕ}

def TwoLimit (x B : ℕ) : Prop :=
  ∀ ⦃a c b : ℕ⦄, Piece x a c → 0 < c → x ≤ orbit shortcut (a+c) x →
    2^b ∣ orbit shortcut (a+c) x + 1 → a+b ≤ B

theorem Path.two_limit (w : Path 2 d x t) (limit : TwoLimit x B)
    (floor : ∀ s ≤ t, x ≤ orbit shortcut s x) :
    oddSteps t x ≤ B := by
  cases w with
  | @step _ c _ u b _ pre link last =>
    cases pre with
    | @step _ _ _ _ a _ front _ first =>
      cases front
      simp only [orbit,Nat.zero_add] at first last ⊢
      rw [oddSteps_add,first.odds,last.odds]
      exact limit first (link (by decide)) (floor _ (by omega)) last.divides

theorem Path.two_height (w : Path 2 d x t) (last : 0 < d)
    (floor : ∀ s ≤ t, 200 ≤ orbit shortcut s x) :
    200*h (orbit shortcut t x)+396 ≤ 200*h x+117*(oddSteps t x:ℝ) := by
  cases w with
  | @step _ c _ u b _ pre link high =>
    cases pre with
    | @step _ _ _ _ a _ front _ low =>
      cases front
      simp only [orbit,Nat.zero_add] at low high floor ⊢
      have q := floor _ le_rfl
      rw [shortcut_orbit_add] at q
      rw [shortcut_orbit_add,oddSteps_add,low.odds,high.odds,Nat.cast_add]
      have cm : (1:ℝ) ≤ c := by exact_mod_cast link (by decide)
      have dm : (1:ℝ) ≤ d := by exact_mod_cast last
      linarith only [low.drop (link (by decide)) (floor _ (by omega)),high.drop last q,cm,dm]

def prefixFit (n B k D : ℕ) : Bool := decide (
  n ≤ D ∧ B ≤ D ∧
  (117*200*n+117*117*B)*317^k+(117*198*(k+2)+39600)*200^k <
    (117*117*(D+1)+117*200*n)*200^k+(117*396+39600)*317^k)

theorem Path.tail_cap (w : Path i d y t) (floor : ∀ s ≤ t, 200 ≤ orbit shortcut s y)
    (height : 200*h y+396 ≤ 200*(n:ℝ)+117*B)
    (few : i ≤ k) (fit : prefixFit n B k D = true) :
    B+oddSteps t y ≤ D := by
  rw [prefixFit,decide_eq_true_eq] at fit
  have hy : (2:ℝ) ≤ h y := by
    have y0 : 200 ≤ y := floor 0 (Nat.zero_le _)
    have e := length_cost (l:=0) (x:=y) (t:=2) (by norm_num; omega)
    norm_num at e
    exact e
  have v := mul_le_mul (show 200*(117*h y-198) ≤
      (117*200*(n:ℝ)+117*117*B)-(117*396+39600) by linarith only [height])
    (sub_le_sub (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 317/200) few) (le_refl 1))
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 317/200)))
    (by linarith only [height,hy])
  have ik : (i:ℝ) ≤ k := by exact_mod_cast few
  have r : 117*117*((B:ℝ)+oddSteps t y)+117*200*n ≤
      (117*200*(n:ℝ)+117*117*B-(117*396+39600))*(317/200:ℝ)^k+
      (117*198*((k:ℝ)+2)+39600) := by
    linarith only [v,ik,(w.amortized floor).2]
  rw [div_pow,← mul_div_assoc,div_add' _ _ _ (by positivity),le_div_iff₀ (by positivity)] at r
  have bound :
      (117*117*(B+oddSteps t y)+117*200*n)*200^k+(117*396+39600)*317^k ≤
        (117*200*n+117*117*B)*317^k+(117*198*(k+2)+39600)*200^k := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith only [r]
  by_contra! bad
  exact (bound.trans_lt fit.2.2).not_ge (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ bad) _)) _)

theorem Minimum.prefix_cap (e : Minimum z p) (few : ABC.valleys p z ≤ k+2)
    (large : 200 ≤ z) (small : z < 2^n)
    (limit : TwoLimit z B) (fit : prefixFit n B k D = true) :
    oddSteps p z ≤ D := by
  obtain ⟨d,path⟩ := Path.of_word z p
  have h := e.pairs.le.trans few
  rcases lt_or_ge (count z p) 2 with short|long
  · have g := path.geometric e.pos small
    have le := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 46/29)
      (show count z p ≤ 1 by omega)
    rw [pow_one] at le
    have b := mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 29*n)
    rw [prefixFit,decide_eq_true_eq] at fit
    apply le_trans _ fit.1
    exact_mod_cast (show (oddSteps p z:ℝ) ≤ n by linarith only [b,g])
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le long
  rw [eq] at path
  obtain ⟨u,v,c,rfl,pre,link,tail⟩ := path.linked
  have sum := pre.two_limit limit (fun s le => e.least s (by omega))
  rw [oddSteps_add]
  rcases Nat.eq_zero_or_pos j with rfl|pj
  · cases tail
    rw [prefixFit,decide_eq_true_eq] at fit
    exact sum.trans fit.2.1
  have head := pre.two_height (link (by decide) pj)
    (fun s le => large.trans (e.least s (by omega)))
  exact (Nat.add_le_add_right sum _).trans (tail.tail_cap (fun s le => by
    rw [← shortcut_orbit_add]
    exact large.trans (e.least _ (by omega))) (by
      have sb : (oddSteps u z:ℝ) ≤ B := by exact_mod_cast sum
      linarith only [height_le small,head,sb]) (by omega) fit)

variable {A H X R l : ℕ}

def costTest (A H k m D R X : ℕ) (F : Farey) :=
  F.checks A H k D &&
    decide (X ≤ 2^m ∧ 1000*H*(R*2^m+(k-R)*X) ≤ X*2^m*F.numerator A H)

/-- A row using any separate proof of an upper bound on the odd count.
It suffices to bound the number of low sources from above. -/
theorem Minimum.mass_cap (e : Minimum z p) (few : ABC.valleys p z ≤ k)
    (ratio : Ratio A H) (pos : 0 < X) (low : X ≤ z) (c : Mass z m z p l j)
    (le : l+j ≤ k) (b : l ≤ R) (odds : oddSteps p z ≤ D)
    (F : Farey) (test : costTest A H k m D R X F = true) :
    False := by
  rw [costTest,Bool.and_eq_true,decide_eq_true_eq] at test
  have g := e.row_bound few ratio test.1 odds
  have w : 1000*H*(l*2^m+j*X) ≤ X*2^m*F.numerator A H := by
    apply le_trans _ test.2.2
    apply Nat.mul_le_mul_left
    have t := Nat.mul_le_mul_right X (show l+j ≤ R+(k-R) by omega)
    have u := Nat.mul_le_mul_left (R-l) test.2.1
    have l1 := congrArg (fun y => y*X) (Nat.sub_add_cancel b)
    have l2 := congrArg (fun y => y*2^m) (Nat.sub_add_cancel b)
    linarith only [u,t,l1,l2]
  have v : 1000*H*(l*2^m+j*z) ≤ z*2^m*F.numerator A H := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have t := Nat.mul_le_mul_left z w
    have u := Nat.mul_le_mul_left (1000*H*(l*2^m)) low
    linarith only [t,u]
  have zpos := e.pos
  have r : 1000*(H:ℝ)*(l*2^m+j*z) ≤ z*2^m*F.numerator A H := by exact_mod_cast v
  linarith only [r,mul_lt_mul_of_pos_left g (show (0:ℝ)<z*2^m by positivity),
    mul_le_mul_of_nonneg_left (e.mass_cost c) (show (0:ℝ) ≤ 1000*H by positivity)]

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
