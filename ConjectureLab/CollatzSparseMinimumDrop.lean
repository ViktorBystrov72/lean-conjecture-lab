module

public import ConjectureLab.CollatzSparseValley
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height loss at the even part of a pair

On a path above 200 we charge at least 99/100 of a bit
per even step of each pair. The constant 198/117 is the
fixed point of the affine height estimate for a pair.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open HeightIncrements

section

variable {x y t i j d a b c k n p z m : ℕ}

theorem gamma_close : (200:ℝ)*Real.log 3 < 317*Real.log 2 := by
  have v := Real.log_lt_log (by positivity) (show (3:ℝ)^200 < 2^317 by
    rw [show 317=158+159 by omega,pow_add]
    norm_num)
  rwa [Real.log_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at v

theorem Piece.drop (w : Piece x a c) (zeros : 0 < c)
    (large : 200 ≤ orbit shortcut (a+c) x) :
    200*h (orbit shortcut (a+c) x)+198*c ≤ 200*h x+117*a := by
  let y := orbit shortcut (a+c) x
  have py : 0 < y := lt_of_lt_of_le (by decide : 0<200) large
  have hxy : (2:ℝ)^(a+c)*y ≤ 3^a*((x:ℝ)+1) := by
    exact_mod_cast (show 2^(a+c)*y ≤ 3^a*(x+1) by
      rw [← w.formula,pow_add,mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have v := Real.log_le_log (by positivity) hxy
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Nat.cast_add] at v
  have r : (200:ℝ)*(Real.log ((y:ℝ)+1)-Real.log y) ≤ 1 := by
    simpa only [Nat.cast_ofNat] using log_unit (by decide : 0<200) large
  have low : (1:ℝ) ≤ c := by exact_mod_cast zeros
  have pay := mul_le_mul_of_nonneg_right low HeightGrid.log_two_pos.le
  have gain := mul_le_mul_of_nonneg_left gamma_close.le (Nat.cast_nonneg (α:=ℝ) a)
  change 200*h y+198*c ≤ _
  unfold h
  apply (mul_le_mul_iff_left₀ HeightGrid.log_two_pos).mp
  simp only [add_mul,mul_assoc,div_mul_cancel₀ _ HeightGrid.log_two_pos.ne']
  linarith only [v,r,pay,gain,Real.log_two_gt_d9]

theorem Piece.first_zeros (w : Piece x a c) (px : 0 < x) (zeros : 0 < c)
    (large : 200 ≤ orbit shortcut (a+c) x) (size : x < 2^n)
    (lower : 2^m ≤ orbit shortcut (a+c) x) :
    a ≤ n ∧ 200*m+198*c ≤ 317*n := by
  have h := (w.controls px).1.trans (height_le size)
  have hm : (m:ℝ) ≤ HeightIncrements.h (orbit shortcut (a+c) x) := by
    simpa using length_cost (l:=0) (t:=m) (x:=orbit shortcut (a+c) x)
      (by simpa using lower.trans (Nat.le_succ _))
  refine ⟨by exact_mod_cast h,?_⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  linarith only [hm,w.drop zeros large,h,height_le size]

theorem Path.amortized (path : Path i d x t)
    (floor : ∀ s ≤ t, 200 ≤ orbit shortcut s x) :
    ((0 < i → 0 < d) → 117*h (orbit shortcut t x) ≤
      (117*h x-198)*(317/200:ℝ)^i+198) ∧
    117*117*(oddSteps t x:ℝ) ≤
      200*(117*h x-198)*((317/200:ℝ)^i-1)+117*198*i := by
  induction path with
  | nil => simp [orbit,oddSteps]
  | @step i d x t a c front link w ih =>
    have prev := ih (fun s le => floor s (by omega))
    have ht := prev.1 link
    have big := floor t (Nat.le_add_right _ _)
    have bound := (w.controls (lt_of_lt_of_le (by decide : 0<200) big)).1
    rw [shortcut_orbit_add,oddSteps_add,w.odds,pow_succ]
    push_cast
    constructor
    · intro last
      have v := floor (t+(a+c)) le_rfl
      rw [shortcut_orbit_add] at v
      have cpos : (1:ℝ) ≤ c := by exact_mod_cast last (Nat.succ_pos _)
      linarith only [w.drop (last (Nat.succ_pos _)) v,ht,bound,cpos]
    linarith only [prev.2,ht,bound]

/-- A split that retains the positivity of the last zero run
in the left part whenever the right part contains another pair. -/
theorem Path.linked (path : Path (i+j) d x t) :
    ∃ u v c, t=u+v ∧ Path i c x u ∧ (0 < i → 0 < j → 0 < c) ∧
      Path j d (orbit shortcut u x) v := by
  induction j generalizing d t with
  | zero => exact ⟨t,0,d,rfl,path,by omega,.nil _ _⟩
  | succ j ih =>
    cases path with
    | @step _ g _ t b _ front link w =>
      rcases Nat.eq_zero_or_pos j with rfl|pj
      · exact ⟨t,b+d,g,rfl,front,fun h _ => link h,by
          simpa only [Nat.zero_add,orbit] using
            (Path.step (.nil 0 (orbit shortcut t x)) (by omega) w)⟩
      obtain ⟨u,v,c,rfl,lo,next,hi⟩ := ih front
      rw [shortcut_orbit_add] at w
      have endPath := step hi (fun h => link (h.trans_le (Nat.le_add_left j i))) w
      exact ⟨u,v+(b+d),c,add_assoc _ _ _,lo,fun h _ => next h pj,endPath⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
