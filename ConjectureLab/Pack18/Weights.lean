module

public import ConjectureLab.Pack18.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Integer lower and upper bounds used by the separating-axis tests -/
@[expose] public section
namespace ConjectureLab.Pack18.Clip
open Angle

def inner (K e : Nat) := D*Q K e*(2*K*K-1)/(4*K*K)

def width (K i : Nat) := D*Q (2*K) (2*i+1)*(K+1)/(2*K)+1

def wall (K e : Nat) := D*(A K e+B K e)/(2*Q K e)
def inset (K i : Nat) := min (wall K i) (wall K (i+1))

def diff (x y : Nat) := (x-y)+(y-x)

def numerator (K e j : Nat) :=
  A K e*A K j+B K e*B K j+diff (A K e*B K j) (B K e*A K j)

def reach (K e j : Nat) := D*numerator K e j/(2*Q K j)

def weight (K i e : Nat) :=
  if adj i e then inner K e else min (reach K e i) (reach K e (i+1))

variable {K i e j : Nat}

theorem floor_le (n d : Nat) (hd : 0 < (d:ℝ)) : ((n/d:Nat):ℝ) ≤ n/(d:ℝ) := by
  apply (le_div_iff₀ hd).mpr
  exact_mod_cast Nat.div_mul_le_self n d

theorem upper_floor (n d : Nat) (hd : 0 < (d:ℝ)) :
    (n:ℝ)/d ≤ ((n/d+1:Nat):ℝ) := by
  apply (div_le_iff₀ hd).mpr
  have h : 0 < d := by exact_mod_cast hd
  have b : n < n/d*d+d := Nat.lt_div_mul_add h
  have c : n ≤ (n/d+1)*d := b.le.trans (le_of_eq (by ring))
  exact_mod_cast c

theorem inner_le (hk : 0 < K) (e : Nat) :
    (inner K e:ℝ) ≤ (Q K e:ℝ)*D*discountK K/2 := by
  have pos : 0 < (K:ℝ) := by exact_mod_cast hk
  have h : 1 ≤ 2*K*K := Nat.succ_le_of_lt (by positivity)
  apply (floor_le _ _ (by positivity)).trans
  rw [Nat.cast_mul,Nat.cast_sub h]
  push_cast
  unfold discountK
  exact le_of_eq (by field_simp ; ring)

theorem width_le (hk : 0 < K) (i : Nat) :
    (Q (2*K) (2*i+1):ℝ)*D*(1+1/(K:ℝ))/2 ≤ (width K i:ℝ) := by
  have pos : 0 < (K:ℝ) := by exact_mod_cast hk
  unfold width
  apply le_trans _ (upper_floor _ _ (by positivity))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul (α:=ℝ) 2 K,Nat.cast_ofNat]
  exact le_of_eq (by field_simp)

theorem wall_le (hk : 0 < K) (he : e ≤ K) :
    (wall K e:ℝ) ≤ (D:ℝ)*(C (t K e)+S (t K e))/2 := by
  have q := qpos hk e
  unfold wall
  apply (floor_le _ _ (by push_cast; positivity)).trans
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,← c_exact hk he,← s_exact hk e,Nat.cast_ofNat]
  exact le_of_eq (by field_simp)

theorem inset_le {w : ℝ} (h : InBand K i w) :
    (inset K i:ℝ) ≤ (D:ℝ)*(C w+S w)/2 := by
  have hk := Nat.zero_lt_of_lt h.1
  have ha : (inset K i:ℝ) ≤ wall K i := by exact_mod_cast min_le_left _ _
  have hb : (inset K i:ℝ) ≤ wall K (i+1) := by exact_mod_cast min_le_right _ _
  have le := wall_minimum h.band
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le Dpos.le)
    (by norm_num : (0:ℝ) ≤ 2))
  rcases min_choice (C (t K i)+S (t K i)) (C (t K (i+1))+S (t K (i+1))) with h'|h'
  · rw [h']; exact ha.trans (wall_le hk h.1.le)
  · rw [h']; exact hb.trans (wall_le hk h.1)

theorem cast_diff (x y : Nat) : (diff x y:ℝ) = |(x:ℝ)-y| := by
  unfold diff
  rcases le_total x y with a|a
  · rw [Nat.sub_eq_zero_of_le a,zero_add,Nat.cast_sub a,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast a))]
    ring
  · rw [Nat.sub_eq_zero_of_le a,add_zero,Nat.cast_sub a,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast a))]

theorem support_exact (hk : 0 < K) (he : e ≤ K) (hj : j ≤ K) :
    (numerator K e j:ℝ) = (Q K e:ℝ)*Q K j*spread (t K e) (t K j) := by
  have ce := c_exact hk he
  have cj := c_exact hk hj
  have se := s_exact hk e
  have sj := s_exact hk j
  have nn := cosine_nonneg (show t K e ∈ Set.Icc (0:ℝ) 1 from
    ⟨tnonneg _ _,(tle hk he).trans (ttop hk).le⟩)
    (show t K j ∈ Set.Icc (0:ℝ) 1 from ⟨tnonneg _ _,(tle hk hj).trans (ttop hk).le⟩)
  simp only [numerator,Nat.cast_add,cast_diff,Nat.cast_mul,← ce,← cj,← se,← sj,
    spread,abs_of_nonneg nn,mul_add]
  have scale := mul_pos (qpos hk e) (qpos hk j)
  congr 1
  · unfold cosine
    ring
  · rw [← abs_of_pos scale,← abs_mul]
    unfold sine
    congr 1
    ring

theorem reach_le (hk : 0 < K) (he : e ≤ K) (hj : j ≤ K) :
    (reach K e j:ℝ) ≤ (Q K e:ℝ)*D*spread (t K e) (t K j)/2 := by
  have pos := qpos hk j
  unfold reach
  apply (floor_le _ _ (by push_cast; positivity)).trans
  rw [Nat.cast_mul,Nat.cast_mul,support_exact hk he hj,Nat.cast_ofNat]
  exact le_of_eq (by field_simp)

theorem weight_le (hi : i < K) (he : e ≤ K) :
    (weight K i e:ℝ) ≤ (Q K e:ℝ)*D*allowance K i e/2 := by
  have hk := Nat.zero_lt_of_lt hi
  unfold weight allowance
  split
  · exact inner_le hk e
  · have a := reach_le hk he hi.le
    have b := reach_le hk he (show i+1 ≤ K from hi)
    rw [Nat.cast_min]
    rcases min_choice (spread (t K e) (t K i)) (spread (t K e) (t K (i+1))) with h|h
    · rw [h]; exact (min_le_left _ _).trans a
    · rw [h]; exact (min_le_right _ _).trans b

end ConjectureLab.Pack18.Clip
