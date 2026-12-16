module

public import ConjectureLab.CollatzSparseValleyFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of visits to a low range

Classify pair sources by whether they are below 2^n. Each low
source bounds the next height independently of the preceding
word. The high sources carry only a small logarithmic cost.
The same two counts enter the two inequalities.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open HeightIncrements LogTwoThree

section

variable {x y X n d t j l k i a b z p : ℕ}

theorem Piece.controls (w : Piece x b a) (px : 0 < x) :
    (b:ℝ) ≤ h x ∧ h (orbit shortcut (b+a) x) ≤ 46/29*h x := by
  have v : (b:ℝ) ≤ h x := by
    simpa using length_cost (l:=0) (x:=x) (t:=b)
      (by simpa using Nat.le_of_dvd (Nat.succ_pos _) w.divides)
  have r := height_ratio px (b+a)
  rw [w.odds] at r
  exact ⟨v,by linarith only [r,v]⟩

structure Mass (X n x t l j : ℕ) : Prop where
  height : h (orbit shortcut t x) ≤ (n:ℝ)*(46/29)^(j+1)
  odds : 17*(oddSteps t x:ℝ)+46*n ≤ 17*l*n+46*n*(46/29:ℝ)^j
  cost : (X:ℝ)*2^n*(diff t (oddSteps t x) +
    Real.log (orbit shortcut t x)-Real.log x) ≤ (l:ℝ)*2^n+j*X

theorem Mass.start (X : ℕ) (small : x < 2^n) : Mass X n x 0 0 0 := by
  constructor
  · simp only [orbit]
    linarith only [height_le small,Nat.cast_nonneg (α:=ℝ) n]
  · simp [oddSteps]
  simp [orbit,oddSteps,diff]

theorem Mass.low (e : Mass X n x t l j) (px : 0 < x) (pos : 0 < X)
    (w : Piece (orbit shortcut t x) b a)
    (floor : X ≤ orbit shortcut t x) (small : orbit shortcut t x < 2^n) :
    Mass X n x (t+(b+a)) (l+1) j := by
  have u := height_le small
  obtain ⟨wb,wh⟩ := w.controls (shortcut_positive px t)
  constructor
  · rw [shortcut_orbit_add]
    have v := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 46/29) (show 1 ≤ j+1 by omega))
      (Nat.cast_nonneg (α:=ℝ) n)
    rw [pow_one] at v
    linarith only [wh,u,v]
  · rw [oddSteps_add,w.odds]
    push_cast
    linarith only [e.odds,wb,u]
  rw [shortcut_orbit_add,oddSteps_add,w.odds]
  have c := mul_le_mul_of_nonneg_left (w.log_charge pos floor)
    (by positivity : (0:ℝ) ≤ 2^n)
  have old := e.cost
  unfold diff at old c ⊢
  push_cast at c ⊢
  linarith only [old,c]

theorem Mass.high (e : Mass X n x t l j) (px : 0 < x)
    (w : Piece (orbit shortcut t x) b a) (large : 2^n ≤ orbit shortcut t x) :
    Mass X n x (t+(b+a)) l (j+1) := by
  obtain ⟨wb,wh⟩ := w.controls (shortcut_positive px t)
  constructor
  · rw [shortcut_orbit_add,pow_succ]
    linarith only [e.height,wh]
  · rw [oddSteps_add,w.odds,pow_succ]
    push_cast
    have v := e.height
    rw [pow_succ] at v
    linarith only [e.odds,wb,v]
  rw [shortcut_orbit_add,oddSteps_add,w.odds]
  have c := mul_le_mul_of_nonneg_left (w.log_charge (Nat.two_pow_pos n) large)
    (Nat.cast_nonneg (α:=ℝ) X)
  have old := e.cost
  unfold diff at old c ⊢
  push_cast at c ⊢
  linarith only [old,c]

theorem Path.mass (path : Path i d x t) (pos : 0 < X)
    (floor : ∀ u ≤ t, X ≤ orbit shortcut u x) (small : x < 2^n) :
    ∃ l j, i = l+j ∧ (0 < i → 0 < l) ∧ Mass X n x t l j := by
  have px : 0 < x := pos.trans_le (floor 0 (Nat.zero_le _))
  induction path with
  | nil => exact ⟨0,0,rfl,id,Mass.start _ small⟩
  | @step i d x t b a front link w ih =>
    have low := floor t (Nat.le_add_right _ _)
    obtain ⟨l,j,num,early,e⟩ := ih (fun u h => floor _ (by omega)) small px
    rcases lt_or_ge (orbit shortcut t x) (2^n) with lt|ge
    · exact ⟨l+1,j,by omega,by omega,e.low px pos w low lt⟩
    have pi : 0 < i := by
      cases front with
      | nil => exact False.elim (ge.not_gt small)
      | step => omega
    exact ⟨l,j+1,by omega,fun _ => early pi,e.high px w ge⟩

theorem Mass.trade (i j : ℕ) :
    17*(i:ℝ)+46*(46/29:ℝ)^j ≤ 46*(46/29:ℝ)^(j+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc,pow_succ]
    push_cast
    linarith only [ih,one_le_pow₀ (n:=j+i) (by norm_num : (1:ℝ) ≤ 46/29)]

def splitCap (n k L : ℕ) := geometricCap n (k-L+1)+n*(L-1)

theorem Mass.bound (e : Mass X n x t l j) {L : ℕ}
    (lo : 0 < L) (left : L ≤ l) (few : l+j ≤ k) :
    oddSteps t x ≤ splitCap n k L := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le left
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero lo.ne'
  have u := mul_le_mul_of_nonneg_left (trade i j) (Nat.cast_nonneg (α:=ℝ) n)
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 46/29) (show j+i ≤ k-(r+1) by omega))
    (by positivity : (0:ℝ) ≤ 46*n)
  have a := e.odds
  push_cast at a
  have s : 17*(oddSteps t x:ℝ)+29*n ≤ 29*n*(46/29:ℝ)^(k-(r+1)+1)+17*n*r := by
    rw [pow_succ]
    linarith only [a,u,v]
  rw [div_pow,← mul_div_assoc,div_add' _ _ _ (by positivity),le_div_iff₀ (by positivity)] at s
  have c : (17*oddSteps t x+29*n)*29^(k-(r+1)+1) ≤
      29*n*46^(k-(r+1)+1)+(17*n*r)*29^(k-(r+1)+1) := by
    exact_mod_cast s
  rw [splitCap,Nat.succ_sub_one,← Nat.sub_le_iff_le_add]
  rcases le_or_gt (oddSteps t x) (n*r) with easy|hard
  · rw [Nat.sub_eq_zero_of_le easy]
    exact Nat.zero_le _
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 17*29^(k-(r+1)+1))).mpr
  apply Nat.le_sub_of_add_le
  have d := congrArg (fun a => a*(17*29^(k-(r+1)+1))) (Nat.sub_add_cancel hard.le)
  linarith only [c,d]

theorem Minimum.mass (e : Minimum z p) (few : ABC.valleys p z ≤ k)
    (pos : 0 < X) (floor : X ≤ z) (small : z < 2^n) :
    ∃ l j, 0 < l ∧ l+j ≤ k ∧ Mass X n z p l j := by
  obtain ⟨d,path⟩ := Path.of_word z p
  obtain ⟨l,j,eq,h,r⟩ := path.mass pos (fun i le => floor.trans (e.least i le)) small
  have a : 0 < count z p := by rw [count,ite_eq_right e.long.ne']; omega
  exact ⟨l,j,h a,eq.ge.trans (e.pairs.le.trans few),r⟩

theorem Minimum.mass_cost (e : Minimum z p) (c : Mass X n z p l j) :
    (X:ℝ)*2^n*diff p (oddSteps p z) ≤ (l:ℝ)*2^n+j*X := by
  have a := c.cost
  rwa [e.loop,add_sub_cancel_right] at a

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
