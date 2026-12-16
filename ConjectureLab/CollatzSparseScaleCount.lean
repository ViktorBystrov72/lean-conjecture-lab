module

public import ConjectureLab.CollatzSparseScaleLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single exceptional set for long and short words

A geometric sum in the dimension retains the power m^16 in the
fixed-system count. All the short words use one initial interval,
independent of the individual dimension and the starting state.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

open Finset HeightIncrements

noncomputable section

variable {n d m x t : ℕ}

def Rounded (pn : 0 < n) (j : Profile) (t : ℕ) : Prop :=
  ∃ p ∈ catalog n, Applicable (grid pn j p) t

theorem profiled (input : IntervalInput) (pn : 0 < n) (j : Profile) :
    Covered (Rounded pn j) (2^76*357^n*n^16) := by
  have a := Covered.join (P:=fun p => Applicable (grid pn j p)) (catalog n)
    (fun p => fixed input _)
  refine a.of_imp ?_ (fun _ h => h)
  calc
    _ = 2^76*((catalog n).card*4^n)*n^16 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (catalog_card n))

def Long (n t : ℕ) : Prop := 2^14*n ≤ t ∧
  ∃ d x, 0 < x ∧ Path n d x t ∧ (17/10)*h x < h (orbit shortcut t x)+(t:ℝ)/2048

def unitCost (n : ℕ) := 2^88*357^n*n^16

theorem dimension (input : IntervalInput) (pn : 0 < n) :
    Covered (Long n) (unitCost n) := by
  have f := Covered.join (P:=Rounded pn) univ (profiled input pn)
  refine f.of_imp ?_ ?_
  · rw [card_univ,Fintype.card_fin,unitCost]
    exact le_of_eq (by ring)
  rintro t ⟨long,d,x,px,path,gain⟩
  have pt : 0 < t := lt_of_lt_of_le (by positivity) long
  obtain ⟨T⟩ := path.expand pn
  obtain ⟨j,fe,fo,c⟩ := active path px pt long gain
  have fit : Fits n x t j := ⟨large_dimension path px gain,pt,fe,fo,c⟩
  exact ⟨j,mem_univ _,indices T j,fit.mem T,fit.valid T,pt,T.Z,T.nondeg,(fit.boxes T).small⟩

theorem unit_step (m : ℕ) : 2*unitCost m ≤ unitCost (m+1) := by
  unfold unitCost
  rw [pow_succ 357]
  calc
    _ = 2^88*(357^m*2)*m^16 := by ring
    _ ≤ _ := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by decide))) (Nat.pow_le_pow_left
        (Nat.le_succ _) _)

theorem long_words (input : IntervalInput) (m : ℕ) :
    Covered (fun t => ∃ n ≤ m, 0 < n ∧ Long n t) (2*unitCost m) := by
  induction m with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    rintro _ ⟨n,le,p,_⟩
    omega
  | succ m ih =>
    obtain ⟨E,e,he⟩ := ih
    obtain ⟨F,f,hf⟩ := dimension input (Nat.succ_pos m)
    refine ⟨E ∪ F,(card_union_le _ _).trans ?_,?_⟩
    · rw [two_mul (unitCost (m+1))]
      exact Nat.add_le_add (e.trans (unit_step m)) f
    rintro t ⟨n,le,p,h⟩
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact mem_union_right _ (hf _ h)
    exact mem_union_left _ (he t ⟨n,Nat.le_of_lt_succ lt,p,h⟩)

def initial (m : ℕ) := 14+Nat.clog 2 m

theorem short_index (short : t < 2^14*m) (pt : 0 < t) :
    Nat.log 2 t ∈ range (initial m) := by
  have a : t < 2^initial m := by
    rw [initial,pow_add]
    exact short.trans_le (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) m))
  exact mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 pt.ne').trans_lt a))

def countLimit (m : ℕ) := 2*unitCost m + initial m

theorem fixed_cover (input : IntervalInput) (m : ℕ) :
    ∃ E : Finset ℕ, E.card ≤ countLimit m ∧ Trigger m E := by
  obtain ⟨E,e,he⟩ := long_words input m
  refine ⟨E ∪ range (initial m),(card_union_le _ _).trans (Nat.add_le_add e
    (card_range _).le),?_⟩
  intro n d x t le px path gain
  have dim := large_dimension path px gain
  rcases le_or_gt (2^14*n) t with long|short
  · exact mem_union_left _ (he t ⟨n,le,by omega,long,d,x,px,path,gain⟩)
  have pt : 0 < t := by
    by_contra! a
    obtain rfl := Nat.eq_zero_of_le_zero a
    simp only [orbit,Nat.cast_zero] at gain
    linarith only [gain,h_nonneg x]
  exact mem_union_right _ (short_index (short.trans_le (Nat.mul_le_mul_left _ le)) pt)

theorem Trigger.bad {E : Finset ℕ} (f : Trigger m E) : BadScales m E := by
  intro n d x t le px path gain
  exact f le px path (by linarith only [gain,h_nonneg x])

theorem count_cap (pm : 0 < m) : countLimit m ≤ 2^90*357^m*m^16 := by
  have step : Nat.clog 2 m ≤ m :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=m)).le
  have bd : 15*m ≤ unitCost m := Nat.mul_le_mul
    ((show 15 ≤ 2^88 by norm_num).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (Nat.le_self_pow (by decide : 16≠0) _)
  have eq : 2^90*357^m*m^16 = 4*unitCost m := by unfold unitCost; ring
  rw [eq,countLimit,initial]
  omega

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale
