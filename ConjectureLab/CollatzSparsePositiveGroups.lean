module

public import ConjectureLab.CollatzSparsePositiveCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Grouping positive pairs and cutting at a low vertex

There is no length threshold. The potential consists of height and
elapsed time only. A cut can be made at a pair boundary without
increasing the height of the vertex used in the estimate.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open HeightIncrements

noncomputable section

variable {E : Finset ℕ} {k m d t s x y i j g p r : ℕ}

theorem one_le_h (px : 0 < x) : 1 ≤ h x := by
  have u : 2^(1:ℕ) ≤ 3^(0:ℕ)*(x+1) := by norm_num; omega
  simpa using length_cost u

theorem zero_join (close : x ≤ 2*y) (py : 0 < y) (s : ℕ) : V 0 s x ≤ 2 * V 0 s y := by
  unfold V
  rw [Nat.cast_zero]
  linarith only [h_join close,one_le_h py,Nat.cast_nonneg (α:=ℝ) s]

namespace BadScales

theorem step (f : BadScales m E) (s : ℕ) (size : k ≤ m) (px : 0 < x)
    (e : Path k d x t) :
    V 0 (s+t) (orbit shortcut t x) * weight E m s ≤
      (7/4) * V 0 s x * weight E m (s+t) := by
  have wn : 0 ≤ weight E m s := le_trans zero_le_one (weight_one _ _ _)
  have vn := V_nonneg 0 s x
  rcases le_or_gt (V 0 (s+t) (orbit shortcut t x)) ((7/4) * V 0 s x) with sm|big
  · exact mul_le_mul sm (weight_mono E m (Nat.le_add_right _ _)) wn (by positivity)
  have lt : V 0 s x < (t:ℝ) := by linarith only [big,V_segment 0 s x t]
  have pace : s < 2048*t := by
    unfold V at lt
    rw [Nat.cast_zero] at lt
    exact_mod_cast (show (s:ℝ) < 2048*t by linarith only [lt,h_nonneg x])
  have mem : Nat.log 2 t ∈ E := by
    apply f size px e
    unfold V at big
    rw [Nat.cast_add,Nat.cast_zero] at big
    linarith only [big,Nat.cast_nonneg (α:=ℝ) s]
  have cap := (e.growth px s).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) size) vn)
  calc
    _ ≤ (2:ℝ)^m * V 0 s x * weight E m s := mul_le_mul_of_nonneg_right cap wn
    _ = V 0 s x * (2^m * weight E m s) := by ring
    _ ≤ V 0 s x * weight E m (s+t) :=
      mul_le_mul_of_nonneg_left (weight_grow mem pace m) vn
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [vn])
      (le_trans zero_le_one (weight_one _ _ _))

theorem iterate (f : BadScales m E) (g : ℕ) (size : k ≤ m*g)
    (px : 0 < x) (e : Path k d x t) (s : ℕ) :
    V 0 (s+t) (orbit shortcut t x) * weight E m s ≤
      (7/4)^g * V 0 s x * weight E m (s+t) := by
  induction g generalizing k d x t s with
  | zero =>
    rw [Nat.mul_zero] at size
    obtain rfl := Nat.eq_zero_of_le_zero size
    cases e
    simp [orbit]
  | succ g ih =>
    rw [Nat.mul_succ] at size
    obtain ⟨i,hi,j,hj,rfl⟩ : ∃ i ≤ m, ∃ j ≤ m*g, k=i+j :=
      ⟨min k m,by omega,k-min k m,by omega,by omega⟩
    obtain ⟨a,b,c,rfl,front,tail⟩ := e.split
    have u := f.step s hi px front
    have v := ih hj (shortcut_positive px a) tail (s+a)
    rw [shortcut_orbit_add,← add_assoc s a b,pow_succ]
    exact combine (lt_of_lt_of_le zero_lt_one (weight_one _ _ _))
      (le_trans zero_le_one (weight_one _ _ _)) (by positivity)
      (le_trans zero_le_one (weight_one _ _ _)) u v

theorem forward (f : BadScales m E) (card : E.card ≤ scales m)
    (g : ℕ) (size : k ≤ m*g) (px : 0 < x) (e : Path k d x t) :
    1 + (t:ℝ)/h x ≤ 2^12 * HeightIncrements.factor m g (scales m) := by
  have h₀ := one_le_h px
  have u := f.iterate g size px e 0
  have hi := unweight (V_nonneg _ _ _)
    (mul_nonneg (by positivity) (V_nonneg _ _ _)) card u
  have time : (t:ℝ) ≤ 2048 * HeightIncrements.factor m g (scales m) * h x := by
    unfold V at hi
    rw [zero_add,Nat.cast_zero,zero_div,add_zero] at hi
    unfold HeightIncrements.factor
    linarith only [hi,h_nonneg (orbit shortcut t x)]
  have ratio := (div_le_iff₀ (zero_lt_one.trans_le h₀)).mpr time
  linarith only [ratio,factor_one m g (scales m)]

/-- Process the suffix first. The potential clock continues through
the join, so exceptional scales are counted only once. -/
theorem joined (f : BadScales m E) (card : E.card ≤ scales m)
    (pm : 0 < m) (g : ℕ) (size : i+j ≤ m*g)
    (px : 0 < x) (front : Path i d x s) {c : ℕ}
    (back : Path j c (orbit shortcut s x) (t-s))
    (le : s ≤ t) (close : x ≤ 2*orbit shortcut t x) :
    (t:ℝ) ≤ 4096 * HeightIncrements.factor m (g+1) (scales m) * h (orbit shortcut s x) := by
  obtain ⟨u,v,iu,jv,uv⟩ := split_groups pm size
  have mid := zero_join close (shortcut_positive px _) (t-s)
  have part₂ := f.iterate v jv (shortcut_positive px s) back 0
  rw [zero_add,← shortcut_orbit_add,Nat.add_sub_of_le le] at part₂
  have part₁ := f.iterate u iu px front (t-s)
  have joint : V 0 (t-s) x * weight E m 0 ≤
      (2 * (7/4)^v) * V 0 0 (orbit shortcut s x) * weight E m (t-s) := by
    calc
      _ ≤ 2 * V 0 (t-s) (orbit shortcut t x) * weight E m 0 :=
        mul_le_mul_of_nonneg_right mid (zero_le_one.trans (weight_one _ _ _))
      _ = 2 * (V 0 (t-s) (orbit shortcut t x) * weight E m 0) := by ring
      _ ≤ 2 * ((7/4)^v * V 0 0 (orbit shortcut s x) * weight E m (t-s)) :=
        mul_le_mul_of_nonneg_left part₂ (by norm_num)
      _ = _ := by ring
  have both := combine (lt_of_lt_of_le zero_lt_one (weight_one _ _ _))
    (zero_le_one.trans (weight_one _ _ _)) (by positivity)
    (zero_le_one.trans (weight_one _ _ _)) joint part₁
  have h₀ := V_nonneg 0 0 (orbit shortcut s x)
  have hi := unweight (V_nonneg _ _ _) (mul_nonneg (by positivity) h₀) card both
  rw [Nat.sub_add_cancel le] at hi
  have spent : (t:ℝ) ≤ 2048 * V 0 t (orbit shortcut s x) := by
    unfold V
    rw [Nat.cast_zero]
    linarith only [h_nonneg (orbit shortcut s x)]
  refine (spent.trans (mul_le_mul_of_nonneg_left hi (by norm_num))).trans_eq ?_
  unfold V HeightIncrements.factor
  rw [Nat.cast_zero,zero_div,add_zero,← uv,pow_add]
  ring

theorem closed (f : BadScales m E) (card : E.card ≤ scales m)
    (pm : 0 < m) (g : ℕ) (size : k ≤ m*g)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Path k d x t) (le : s ≤ t)
    (low : orbit shortcut s x ≤ 16*p^16) (close : 2^r*x ≤ 2*orbit shortcut t x) :
    1 + (p:ℝ)/(5+16*bits p) ≤ 2^15 * HeightIncrements.factor m (g+1) (scales m) := by
  obtain ⟨u,ut,lo,i,j,c,ij,a,b⟩ := e.boundary le
  have time := f.joined card pm g (ij.le.trans size) px a b ut
    ((Nat.le_mul_of_pos_left x (Nat.two_pow_pos r)).trans close)
  let z := orbit shortcut u x
  have one : 1 ≤ h z := one_le_h (shortcut_positive px _)
  have den := zero_lt_one.trans_le one
  have cap : h z ≤ 5 + 16*bits p := small_height pp (lo.trans low)
  have end_h : h (orbit shortcut t x) ≤ h z + (2/3)*(t:ℝ) := by
    have h := h_segment (orbit shortcut u x) (t-u)
    rw [← shortcut_orbit_add,Nat.add_sub_of_le ut] at h
    have v : ((t-u:ℕ):ℝ) ≤ t := by exact_mod_cast Nat.sub_le t u
    exact h.trans (by unfold z; linarith only [v])
  have eq : (t:ℝ)+r=p := by exact_mod_cast len
  have place : (p:ℝ) ≤ 2*(h z + t) := by
    linarith only [tail_bits px close,end_h,eq,one,Nat.cast_nonneg (α:=ℝ) t]
  have ratio := (div_le_iff₀ den).mpr time
  calc
    _ ≤ 1 + (p:ℝ)/h z :=
      add_le_add_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _) den cap) _
    _ ≤ 1 + (2*(h z + t))/h z :=
      add_le_add_right (div_le_div_of_nonneg_right place den.le) _
    _ = 3 + 2*((t:ℝ)/h z) := by
      rw [mul_div_assoc,add_div,div_self den.ne']
      ring
    _ ≤ _ := by linarith only [ratio,factor_one m (g+1) (scales m)]

theorem near (f : BadScales m E) (card : E.card ≤ scales m)
    (pm : 0 < m) (g : ℕ) (size : k ≤ m*g)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Path k d x t)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    1 + (p:ℝ)/(5+16*bits p) ≤ 2^15 * HeightIncrements.factor m (g+1) (scales m) := by
  rcases lt_or_gt_of_ne (Markers.powers_ne pp (oddSteps t x)) with lo|hi
  · have near : 32*p^15*(2^r*x) ≤ 32*p^15*orbit shortcut t x + 2^r*x :=
      le_of_not_gt (fun cut => fail (Or.inl ⟨lo,cut⟩))
    obtain ⟨i,lt,small⟩ := small_of_close px pp len lo near
    have close : 2^r*x ≤ 2*orbit shortcut t x := by
      have one : 1 ≤ p^15 := Nat.pow_pos pp
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*p^15 by positivity)
      nlinarith only [near,Nat.mul_le_mul_right (2^r*x) one,
        Nat.zero_le (p^15*(2^r*x))]
    exact f.closed card pm g size px pp len e lt.le small.le close
  exact False.elim (fail (Or.inr ⟨hi,increasing_separated px pp len hi⟩))

end BadScales

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
