module

public import ConjectureLab.CollatzSparseScaleBands
public import ConjectureLab.CollatzSparseMinimumDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One bit of loss for a whole run of zeros

At an even-run endpoint y the replacement of log y by log (y+1)
costs at most one bit, regardless of the run length. This yields a
larger mesh for cumulative even counts and a smaller free multiplier.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

open Finset HeightIncrements

noncomputable section

variable {k n t d x a b m : ℕ}

/-- The threshold for all subsequent scale tests. -/
def Trigger (m : ℕ) (E : Finset ℕ) : Prop :=
  ∀ ⦃n d x t⦄, n ≤ m → 0 < x → Path n d x t →
    (17/10)*h x < h (orbit shortcut t x) + (t:ℝ)/2048 → Nat.log 2 t ∈ E

def rate : ℝ := bits (17/10)

theorem growth_lower : 0 < rate := by
  exact div_pos (Real.log_pos (by norm_num)) HeightGrid.log_two_pos

theorem growth_upper : rate ≤ 49/64 := by
  have a := bits_mono (by positivity) (show (17/10:ℝ)^64 ≤ 2^49 by norm_num)
  rw [bits_two,bits_pow,Nat.cast_ofNat,Nat.cast_ofNat] at a
  unfold rate
  linarith only [a]

theorem gamma_cap : gamma ≤ 317/200 := by
  apply (div_le_iff₀ HeightGrid.log_two_pos).mpr
  linarith only [gamma_close]

theorem whole_piece (w : Piece x b a) (px : 0 < x) :
    h (orbit shortcut (b+a) x) ≤ h x + gamma*b - ((b:ℝ)+a) + 1 := by
  let y := orbit shortcut (b+a) x
  have py : 0 < y := shortcut_positive px _
  have bnd : 2^(b+a)*(y+1) ≤ 2*(3^b*(x+1)) := by
    rw [pow_add,← w.formula]
    have hy := Nat.mul_le_mul_left (2^a) (show y+1 ≤ 2*y by omega)
    rw [mul_assoc,mul_left_comm 2 (2^b)]
    exact Nat.mul_le_mul_left _ (by linarith only [hy])
  have real : (2:ℝ)^(b+a)*((y:ℝ)+1) ≤ 2*(3^b*((x:ℝ)+1)) := by exact_mod_cast bnd
  have v := Real.log_le_log (by positivity) real
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_add] at v
  change h y ≤ _
  unfold h gamma
  apply (mul_le_mul_iff_left₀ HeightGrid.log_two_pos).mp
  simp only [add_mul,sub_mul,div_mul_cancel₀ _ HeightGrid.log_two_pos.ne']
  rw [mul_right_comm (Real.log 3 / Real.log 2),div_mul_cancel₀ _ HeightGrid.log_two_pos.ne']
  linarith only [v]

theorem whole_path (e : Path n d x t) (px : 0 < x) :
    h (orbit shortcut t x) ≤ h x + gamma*oddSteps t x - t + n := by
  induction e with
  | nil => simp [orbit,oddSteps]
  | @step i d x t b a front link w ih =>
    have step := whole_piece w (shortcut_positive px _)
    rw [shortcut_orbit_add,oddSteps_add,w.odds]
    push_cast
    linarith only [step,ih px]

theorem initial_gain (w : Piece x b a) (px : 0 < x) :
    h (orbit shortcut (b+a) x) + (↑(b+a:ℕ):ℝ)/2048 ≤ (17/10)*h x := by
  have u := h_counts px (b+a)
  rw [w.odds,Nat.cast_add] at u
  rw [Nat.cast_add]
  have bd := (w.controls px).1
  linarith only [u,bd,Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b,
    mul_le_mul_of_nonneg_right gamma_cap (Nat.cast_nonneg (α:=ℝ) b),
    mul_le_mul_of_nonneg_right gamma_lower.le (Nat.cast_nonneg (α:=ℝ) a)]

theorem large_dimension (e : Path n d x t) (px : 0 < x)
    (gain : (17/10)*h x < h (orbit shortcut t x) + (t:ℝ)/2048) : 2 ≤ n := by
  cases e with
  | nil =>
    simp only [orbit,Nat.cast_zero] at gain
    linarith only [gain,h_nonneg x]
  | @step k d x t b a front link w =>
    rcases Nat.eq_zero_or_pos k with rfl|pk
    · cases front
      simp only [Nat.zero_add,orbit] at gain w
      exact (gain.not_ge (initial_gain w px)).elim
    omega

def evenMesh (j : Profile) : ℝ := 27 * Mode.evenShare j / 19
def oddMesh (j : Profile) : ℝ := 5 * Mode.oddShare j / 49
def startCost (j : Profile) : ℝ :=
  1 - Mode.evenShare j - evenMesh j - gamma*oddMesh j - 1/1024

theorem even_pos (j : Profile) : 0 < evenMesh j :=
  div_pos (mul_pos (by norm_num) (Mode.even_pos _)) (by norm_num)

theorem odd_pos (j : Profile) : 0 < oddMesh j :=
  div_pos (mul_pos (by norm_num) (Mode.odd_pos _)) (by norm_num)

theorem start_cap (j : Profile) : startCost j ≤ 1 := by
  unfold startCost
  linarith only [Mode.even_pos j,even_pos j,mul_pos
    (show 0 < gamma by linarith only [gamma_lower]) (odd_pos j)]

theorem available {e o : ℕ} {j : Profile} (eq : e+o=t) (long : 2^14*n ≤ t)
    (fo : (o:ℝ) ≤ t * Mode.oddShare j) :
    (10/7)*(gamma*o-t+n+(t:ℝ)/2048) ≤ t * startCost j := by
  have et : (e:ℝ)+o=t := by exact_mod_cast eq
  have nt : (2:ℝ)^14*n ≤ t := by exact_mod_cast long
  have s : Mode.evenShare j + Mode.oddShare j = 1 + 1/4096 := by
    unfold Mode.evenShare Mode.oddShare
    ring
  have eRate : (1:ℝ)/400 ≤ 10/7-27/19 := by norm_num
  have oRate : (1:ℝ)/400 ≤ 1-10*(gamma-1)/7-5*gamma/49 := by linarith only [gamma_cap]
  have comp : 5*gamma/49 ≤ 1+27/19 := by linarith only [gamma_cap]
  have se := mul_le_mul_of_nonneg_right eRate (Nat.cast_nonneg (α:=ℝ) e)
  have so := mul_le_mul_of_nonneg_right oRate (Nat.cast_nonneg (α:=ℝ) o)
  have loss := mul_le_mul_of_nonneg_right comp (sub_nonneg.mpr fo)
  have sum := congrArg (fun r => (t:ℝ)*r) s
  unfold startCost evenMesh oddMesh
  linarith only [et,nt,se,so,loss,sum,Nat.cast_nonneg (α:=ℝ) t]

theorem active (e : Path n d x t) (px : 0 < x) (pt : 0 < t) (long : 2^14*n ≤ t)
    (gain : (17/10)*h x < h (orbit shortcut t x) + (t:ℝ)/2048) :
    ∃ j : Profile, ((t-oddSteps t x:ℕ):ℝ) ≤ t * Mode.evenShare j ∧
      (oddSteps t x:ℝ) ≤ t * Mode.oddShare j ∧ h x < t * startCost j := by
  have eq := Nat.sub_add_cancel (oddSteps_le t x)
  obtain ⟨j,fe,fo⟩ := Mode.shares pt eq
  exact ⟨j,fe,fo,by linarith only [whole_path e px,gain,available eq long fo]⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale
