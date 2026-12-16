module

public import ConjectureLab.CollatzSparseHeightSelection
public import ConjectureLab.CollatzSparseHeightIncrements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Height gain controls the grid precision

On an even input, the right endpoint of the unit interval decreases
by at least a factor of 3/2. On an odd input it increases by exactly
that factor. This determines how much rounding error can be allowed
in each of the two lists of exponents.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open Real Finset HeightIncrements

noncomputable section

variable {l K x t n R : ℕ}

theorem gamma_lower : 11/7 < gamma := by
  have a := log_lt_log (by positivity) (show (2:ℝ)^11 < 3^7 by norm_num)
  rw [log_pow,log_pow] at a
  norm_num at a
  exact (lt_div_iff₀ log_two_pos).mpr (by linarith only [a])

theorem gamma_upper : gamma < 27/17 := by
  have a := log_lt_log (by positivity) (show (3:ℝ)^17 < 2^27 by norm_num)
  rw [log_pow,log_pow] at a
  norm_num at a
  exact (div_lt_iff₀ log_two_pos).mpr (by linarith only [a])

theorem h_parity (px : 0 < x) :
    h (shortcut x) ≤ h x + (gamma-1)*(2*(oddSteps 1 x:ℝ)-1) := by
  unfold h
  apply (mul_le_mul_iff_left₀ log_two_pos).mp
  rw [add_mul,div_mul_cancel₀ _ log_two_pos.ne',div_mul_cancel₀ _ log_two_pos.ne']
  by_cases e : x%2=0
  · have a : (3:ℝ)*((shortcut x:ℝ)+1) ≤ 2*((x:ℝ)+1) := by
      exact_mod_cast (show 3*(shortcut x+1) ≤ 2*(x+1) by rw [shortcut,ite_eq_left e]; omega)
    have b := log_le_log (by positivity) a
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at b
    rw [show oddSteps 1 x=0 by simp [oddSteps,e],Nat.cast_zero]
    linarith only [b,gamma_log]
  have a : (2:ℝ)*((shortcut x:ℝ)+1) = 3*((x:ℝ)+1) := by
    exact_mod_cast (show 2*(shortcut x+1) = 3*(x+1) by rw [shortcut,ite_eq_right e]; omega)
  have b := congrArg Real.log a
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at b
  rw [show oddSteps 1 x=1 by simp [oddSteps,e],Nat.cast_one]
  linarith only [b,gamma_log]

theorem h_counts (px : 0 < x) (t : ℕ) :
    h (orbit shortcut t x) ≤ h x + (gamma-1)*(2*(oddSteps t x:ℝ)-t) := by
  induction t with
  | zero => simp [orbit,oddSteps]
  | succ t ih =>
    rw [shortcut_orbit_add,oddSteps_add,Nat.cast_add,Nat.cast_succ]
    exact (h_parity (shortcut_positive px t)).trans (by linarith only [ih])

/-- There are 4096 possible profiles for a retained start. The two
remaining profiles distinguish which count on a suffix is smaller. -/
abbrev Mode := Fin 4096 ⊕ Bool

namespace Mode

def evenShare (j : Fin 4096) : ℝ := ((j.val:ℝ)+1)/4096

def oddShare (j : Fin 4096) : ℝ := (4096-(j.val:ℝ))/4096

def eLim : Mode → ℝ
  | .inl j => evenShare j
  | .inr true => 1/2
  | .inr false => 1

def oLim : Mode → ℝ
  | .inl j => oddShare j
  | .inr true => 1
  | .inr false => 1/2

def a : Mode → ℝ
  | .inl j => 7*evenShare j/4
  | .inr _ => 3/8

def b : Mode → ℝ
  | .inl j => 2*oddShare j/15
  | .inr _ => 3/8

def c : Mode → ℝ
  | .inl j => 1-(a (.inl j)+gamma*b (.inl j)+5/2048)
  | .inr _ => 0

theorem even_pos (j : Fin 4096) : 0 < evenShare j := by
  unfold evenShare
  positivity

theorem odd_pos (j : Fin 4096) : 0 < oddShare j := by
  have a : (j.val:ℝ) < 4096 := by exact_mod_cast j.isLt
  unfold oddShare
  exact div_pos (sub_pos.mpr a) (by norm_num)

theorem a_pos (u : Mode) : 0 < a u := by
  cases u with
  | inl j => exact div_pos (mul_pos (by norm_num) (even_pos _)) (by norm_num)
  | inr j => norm_num [a]

theorem b_pos (u : Mode) : 0 < b u := by
  cases u with
  | inl j => exact div_pos (mul_pos (by norm_num) (odd_pos _)) (by norm_num)
  | inr j => norm_num [b]

theorem c_cap (u : Mode) : c u ≤ 1-5/2048 := by
  cases u with
  | inl j =>
    rw [c]
    have pg : 0 < gamma := by linarith only [gamma_lower]
    linarith only [a_pos (.inl j),mul_pos pg (b_pos (.inl j))]
  | inr j => norm_num [c]

theorem balance (u : Mode) :
    a u + gamma*b u + 1/2048 + c u - (1-1/2048) ≤ -(1/1024) := by
  cases u with
  | inl j => rw [c]; linarith
  | inr j => rw [a,b,c]; linarith only [gamma_upper]

theorem shares {e o : ℕ} (pt : 0 < t) (eq : e+o=t) :
    ∃ j : Fin 4096, (e:ℝ) ≤ t * evenShare j ∧ (o:ℝ) ≤ t * oddShare j := by
  let j := min 4095 (4096*e/t)
  have up : 4096*e ≤ (j+1)*t := by
    have a := (Nat.div_lt_iff_lt_mul pt).mp (Nat.lt_succ_self (4096*e/t))
    have b := Nat.mul_le_mul_left 4096 (show e ≤ t by omega)
    unfold j
    rcases le_total 4095 (4096*e/t) with h|h
    · rw [min_eq_left h]
      exact b
    rw [min_eq_right h]
    exact a.le
  have lo : j*t ≤ 4096*e :=
    (Nat.mul_le_mul_right t (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have h1 : (4096:ℝ)*e ≤ ((j:ℝ)+1)*t := by exact_mod_cast up
  have h2 : (j:ℝ)*t ≤ 4096*e := by exact_mod_cast lo
  have h3 : (e:ℝ)+o=t := by exact_mod_cast eq
  refine ⟨⟨j,by unfold j; omega⟩,?_,?_⟩
  · change (e:ℝ) ≤ t * (((j:ℝ)+1)/4096)
    linarith only [h1]
  change (o:ℝ) ≤ t * ((4096-(j:ℝ))/4096)
  linarith only [h2,h3]

theorem available {e o : ℕ} {j : Fin 4096} (eq : e+o=t)
    (fo : (o:ℝ) ≤ t * oddShare j) :
    (4/3)*((gamma-1)*(2*(o:ℝ)-t) + (t:ℝ)/2048) ≤ t * c (.inl j) := by
  have et : (e:ℝ)+o=t := by exact_mod_cast eq
  have s : evenShare j + oddShare j = 1 + 1/4096 := by
    unfold evenShare oddShare
    ring
  have h1 : (1:ℝ)/256 ≤ 1+4*(gamma-1)/3-7/4 := by linarith only [gamma_lower]
  have h2 : (1:ℝ)/256 ≤ 1-4*(gamma-1)/3-2*gamma/15 := by linarith only [gamma_upper]
  have h3 : 2*gamma/15 ≤ 7/4 := by linarith only [gamma_upper]
  have se := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) e)
  have so := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) o)
  have loss := mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr fo)
  have sum := congrArg (fun r => (t:ℝ)*r) s
  have eq' := congrArg (fun r => gamma*r) et
  rw [c,a,b]
  linarith only [et,se,so,loss,sum,eq',Nat.cast_nonneg (α:=ℝ) t]

theorem active (pt : 0 < t) (px : 0 < x)
    (gain : (7/4)*h x < h (orbit shortcut t x) + (t:ℝ)/2048) :
    ∃ j : Fin 4096, ((t-oddSteps t x:ℕ):ℝ) ≤ t * evenShare j ∧
      (oddSteps t x:ℝ) ≤ t * oddShare j ∧ h x < t * c (.inl j) := by
  have eq := Nat.sub_add_cancel (oddSteps_le t x)
  obtain ⟨j,fe,fo⟩ := shares pt eq
  exact ⟨j,fe,fo,by linarith only [h_counts px t,gain,available eq fo]⟩

end Mode

namespace Packet

variable (w : Packet K l x t n R)

structure Fits (u : Mode) : Prop where
  cost : 0 ≤ Mode.c u
  evens : ∀ i, (w.E i:ℝ) ≤ R * Mode.eLim u
  odds : ∀ i, (w.O i:ℝ) ≤ R * Mode.oLim u
  size : ∀ i, log |(w.C i:ℝ)| ≤
    R * log 2 * ((1/2048)/(n:ℝ) + (if i.val=0 then Mode.c u else 0))

theorem coeff_ne (i : Fin n) : w.C i ≠ 0 := by
  intro z
  exact w.good.coord i (by simp [entries,z])

theorem small_cost (i : Fin n) (c : (w.C i).natAbs ≤ 2^(5*K*l)) :
    log |(w.C i:ℝ)| ≤ (5:ℝ)*K*l*log 2 := by
  have a : |(w.C i:ℝ)| ≤ 2^(5*K*l) := by
    rw [← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast c
  have b := log_le_log (abs_pos.mpr (by exact_mod_cast w.coeff_ne i)) a
  rw [log_pow] at b
  push_cast at b
  exact b

theorem start_cost (i : Fin n) (c : (w.C i).natAbs ≤ 2^(5*K*l)*x) :
    log |(w.C i:ℝ)| ≤ (5:ℝ)*K*l*log 2 + h x * log 2 := by
  have a : |(w.C i:ℝ)| ≤ 2^(5*K*l)*((x:ℝ)+1) := by
    rw [← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast (c.trans (Nat.mul_le_mul_left _ (Nat.le_succ x)))
  have b := log_le_log (abs_pos.mpr (by exact_mod_cast w.coeff_ne i)) a
  rw [log_mul (by positivity) (by positivity),log_pow] at b
  push_cast at b
  rw [h,div_mul_cancel₀ _ log_two_pos.ne']
  exact b

include w in
theorem coeff_budget : (5:ℝ)*K*l*log 2 ≤ R * log 2 * ((1/2048)/(n:ℝ)) := by
  have a : (2048:ℝ)*n*(5*K*l) ≤ R := by exact_mod_cast w.allowance
  have npos : (0:ℝ) < n := by exact_mod_cast w.pos
  rw [← mul_div_assoc]
  apply (le_div_iff₀ npos).mpr
  linarith only [mul_le_mul_of_nonneg_right a log_two_pos.le]

theorem fits (px : 0 < x)
    (gain : (7/4)*h x < h (orbit shortcut t x) + (t:ℝ)/2048) :
    ∃ u : Mode, w.Fits u := by
  rcases w.source with ⟨eq,E,O,C⟩|C
  · have pt := w.rpos.trans_le w.upper
    obtain ⟨j,fe,fo,up⟩ := Mode.active pt px gain
    have cr := (h_nonneg x).trans_lt up
    have cc : 0 ≤ Mode.c (.inl j) := by
      by_contra! bad
      exact cr.not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg t) bad.le)
    refine ⟨.inl j,cc,?_,?_,?_⟩
    · intro i
      conv_rhs => rw [eq]
      exact le_trans (by exact_mod_cast E i) fe
    · intro i
      conv_rhs => rw [eq]
      exact le_trans (by exact_mod_cast O i) fo
    intro i
    have value := C i
    by_cases a : i.val=0
    · rw [ite_eq_left a] at value ⊢
      have b := mul_le_mul_of_nonneg_right up.le log_two_pos.le
      rw [← eq] at b
      exact (w.start_cost _ value).trans (by linarith only [b,w.coeff_budget])
    rw [ite_eq_right a,mul_one] at value
    rw [ite_eq_right a,add_zero]
    exact (w.small_cost _ value).trans w.coeff_budget
  have cheap (b : Bool) (i : Fin n) :
      log |(w.C i:ℝ)| ≤ R * log 2 *
        ((1/2048)/(n:ℝ) + (if i.val=0 then Mode.c (.inr b) else 0)) := by
    simp only [Mode.c,ite_self,add_zero]
    exact (w.small_cost i (C i)).trans w.coeff_budget
  by_cases a : ∀ i, 2*w.E i ≤ R
  · refine ⟨.inr true,le_rfl,?_,?_,cheap _⟩
    · intro i
      have size : (2:ℝ)*w.E i ≤ R := by exact_mod_cast a i
      rw [Mode.eLim]
      linarith only [size]
    intro i
    rw [Mode.oLim,mul_one]
    exact_mod_cast ((Nat.le_add_left _ _).trans (w.steps i) : w.O i ≤ R)
  push Not at a
  obtain ⟨j,large⟩ := a
  refine ⟨.inr false,le_rfl,?_,?_,cheap _⟩
  · intro i
    rw [Mode.eLim,mul_one]
    exact_mod_cast ((Nat.le_add_right _ _).trans (w.steps i) : w.E i ≤ R)
  intro i
  have size : 2*w.O i ≤ R := by
    rcases le_total i j with le|le
    · have := w.odd_mono le
      have := w.steps j
      omega
    have := w.even_mono le
    have := w.steps i
    omega
  have cap : (2:ℝ)*w.O i ≤ R := by exact_mod_cast size
  rw [Mode.oLim]
  linarith only [cap]

theorem Fits.dimension {u : Mode} (fit : w.Fits u) : 2 ≤ n := by
  by_contra! less
  have hn := w.pos
  obtain rfl : n=1 := by omega
  have d := w.divides
  obtain ⟨he,ho⟩ := w.start 0 rfl
  rw [Fin.sum_univ_one,entries,he,ho,Nat.add_zero,pow_zero,mul_one,Nat.sub_zero] at d
  have a := Int.natAbs_dvd_natAbs.mpr d
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,show Int.natAbs 2=2 by rfl,
    show Int.natAbs 3=3 by rfl] at a
  have co : Nat.Coprime (2^w.power) (3^w.U) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have lower := Nat.le_of_dvd (Int.natAbs_pos.mpr (w.coeff_ne 0)) (co.dvd_of_dvd_mul_right a)
  have b : (2:ℝ)^w.power ≤ |(w.C 0:ℝ)| := by
    rw [← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast lower
  have lb := log_le_log (by positivity) b
  rw [log_pow] at lb
  have up := fit.size 0
  rw [ite_eq_left (by rfl),Nat.cast_one,div_one] at up
  have sv : (2047:ℝ)*R ≤ 2048*w.power := by exact_mod_cast w.saved
  have rpos : (0:ℝ)<R := by exact_mod_cast w.rpos
  have lpos := mul_pos rpos log_two_pos
  linarith only [up,lb,mul_le_mul_of_nonneg_right sv log_two_pos.le,lpos,
    mul_le_mul_of_nonneg_left (Mode.c_cap u) lpos.le]

end Packet

end
end ConjectureLab.Collatz.Sparse.HeightGrid
