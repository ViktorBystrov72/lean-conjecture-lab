module

public import ConjectureLab.Pack18.Direction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rational angular mesh with closed ends

The mesh indexes inequalities. A pose in a cell can have any real parameter
in that cell. In particular, a parameter on a mesh line may use either cell.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip
open Angle

def D : Nat := 1000000000
def N : Nat := 4822876000
theorem Dpos : 0 < (D:ℝ) := by norm_num [D]
theorem Dside : (D:ℝ)*U = N := by norm_num [D,N,U]

noncomputable def t (K i : Nat) := (i:ℝ)/K
def InBand (K i : Nat) (w : ℝ) : Prop := i < K ∧ w ∈ Set.Icc (t K i) (t K (i+1))
def adj (k e : Nat) : Bool := e == k || e == k+1

variable {K i j e : Nat} {w : ℝ}

theorem tnonneg (K i : Nat) : 0 ≤ t K i := by unfold t; positivity

theorem tle (h : 0 < K) (ij : i ≤ j) : t K i ≤ t K j := by
  unfold t
  exact div_le_div_of_nonneg_right (by exact_mod_cast ij) (by positivity)

theorem tlt (h : 0 < K) (ij : i < j) : t K i < t K j := by
  unfold t
  exact div_lt_div_of_pos_right (by exact_mod_cast ij) (by positivity)

theorem ttop (h : 0 < K) : t K K = 1 :=
  div_self (by positivity : (K:ℝ) ≠ 0)

theorem tstep (K i : Nat) : t K (i+1) - t K i = 1/(K:ℝ) := by
  unfold t
  push_cast
  ring

theorem tmid (K i : Nat) : t (2*K) (2*i+1) = (t K i+t K (i+1))/2 := by
  unfold t
  push_cast
  rw [div_mul_eq_div_div]
  ring

theorem InBand.band (h : InBand K i w) : Band (t K i) (t K (i+1)) w := by
  have hk : 0 < K := Nat.zero_lt_of_lt h.1
  exact ⟨tnonneg _ _,tlt hk (by omega),(tle hk h.1).trans (ttop hk).le,h.2⟩

theorem in_some_band (hk : 0 < K) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    ∃ i, InBand K i w := by
  have search (n : Nat) (h : t K n < w ∨ n=0) (cap : w ≤ t K (n+1)) (hn : n < K) :
      ∃ i, InBand K i w := by
    refine ⟨n,hn,?_,cap⟩
    rcases h with u|rfl
    · exact u.le
    · simpa [t] using hw.1
  have aux (m : Nat) (p : 0 < m) (hm : m ≤ K) (u : w ≤ t K m) :
      ∃ i, InBand K i w := by
    induction m with
    | zero => omega
    | succ n ih =>
      by_cases a : n=0
      · exact search n (.inr a) u hm
      rcases le_or_gt w (t K n) with b|b
      · exact ih (by omega) (by omega) b
      · exact search n (.inl b) u hm
  exact aux K hk le_rfl (hw.2.trans (ttop hk).ge)

def A (K e : Nat) : Nat := K*K-e*e
def B (K e : Nat) : Nat := 2*e*K
def Q (K e : Nat) : Nat := K*K+e*e

def nx (K e : Nat) : Nat → Int
  | 0 => A K e
  | 1 => -(B K e:Int)
  | 2 => -(A K e:Int)
  | _ => B K e

def ny (K e : Nat) : Nat → Int
  | 0 => B K e
  | 1 => A K e
  | 2 => -(B K e:Int)
  | _ => -(A K e:Int)

theorem qpos (hk : 0 < K) (e : Nat) : 0 < (Q K e:ℝ) := by
  unfold Q
  positivity

theorem c_exact (hk : 0 < K) (he : e ≤ K) :
    (Q K e:ℝ)*C (t K e) = A K e := by
  have le := Nat.mul_le_mul he he
  have pos : 0 < (K:ℝ) := by exact_mod_cast hk
  have pq : 0 < (K:ℝ)^2+e^2 := by positivity
  unfold Q A C t
  rw [Nat.cast_sub le]
  push_cast
  field_simp

theorem s_exact (hk : 0 < K) (e : Nat) :
    (Q K e:ℝ)*S (t K e) = B K e := by
  have pos : 0 < (K:ℝ) := by exact_mod_cast hk
  have pq : 0 < (K:ℝ)^2+e^2 := by positivity
  unfold Q B S t
  push_cast
  field_simp

theorem project (hk : 0 < K) (he : e ≤ K) (z : Nat) (x y : ℝ) :
    (nx K e z:ℝ)*x+(ny K e z:ℝ)*y = (Q K e:ℝ)*signed z (t K e) x y := by
  match z with
  | 0 | 1 | 2 | _+3 =>
    simp only [nx,ny,signed,u,v,Int.cast_natCast,Int.cast_neg,← c_exact hk he,← s_exact hk e]
    ring

noncomputable def discountK (K : Nat) : ℝ := 1-(1/(K:ℝ))^2/2
noncomputable def allowance (K j e : Nat) : ℝ :=
  if adj j e then discountK K else
    min (spread (t K e) (t K j)) (spread (t K e) (t K (j+1)))

theorem disc_eq (K i : Nat) : discount (t K i) (t K (i+1)) = discountK K := by
  rw [discount,tstep,discountK]

theorem allowance_le (K j e : Nat) :
    allowance K j e ≤ min (spread (t K e) (t K j)) (spread (t K e) (t K (j+1))) := by
  unfold allowance
  split
  · apply le_trans _ (le_min (one_le_spread _ _) (one_le_spread _ _))
    unfold discountK
    linarith only [sq_nonneg (1/(K:ℝ))]
  · exact le_rfl

theorem endpoint_choice {m x y : ℝ} (iok : InBand K i w) (jok : InBand K j m)
    (sep : (1+spread w m)/2 ≤ Angle.norm w x y) :
    ∃ e, adj i e ∧ (discountK K + allowance K j e)/2 ≤ Angle.norm (t K e) x y := by
  by_cases eq : i = j
  · subst j
    have h := overlapping_bands iok.band sep
    rw [disc_eq] at h
    rcases h with h|h
    · exact ⟨i,by simp [adj],by simp [allowance,adj]; linarith only [h]⟩
    · exact ⟨i+1,by simp [adj],by simp [allowance,adj]; linarith only [h]⟩
  have hk : 0 < K := Nat.zero_lt_of_lt iok.1
  have order : t K (i+1) ≤ t K j ∨ t K (j+1) ≤ t K i := by
    rcases lt_or_gt_of_ne eq with lt|gt
    · exact .inl (tle hk lt)
    · exact .inr (tle hk gt)
  have h := separated_bands iok.band jok.band order sep
  rw [disc_eq] at h
  rcases h with h|h
  · exact ⟨i,by simp [adj],by linarith only [h,allowance_le K j i]⟩
  · exact ⟨i+1,by simp [adj],by linarith only [h,allowance_le K j (i+1)]⟩

end ConjectureLab.Pack18.Clip
