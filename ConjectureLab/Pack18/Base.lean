module

public import ConjectureLab.Pack18.Local
public import ConjectureLab.Pack18.Cuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Initial inequalities from the actual walls, the owned mark and the region -/
@[expose] public section
namespace ConjectureLab.Pack18.Clip
open Angle

def side (K i : Nat) : Nat → Raw
  | 0 => ⟨1,0,(N:Int)-inset K i⟩
  | 1 => ⟨0,1,(N:Int)-inset K i⟩
  | 2 => ⟨-1,0,-(inset K i:Int)⟩
  | _ => ⟨0,-1,-(inset K i:Int)⟩

def own (K i : Nat) (m : Mark) (z : Nat) : Raw :=
  (atMark (2*K) (2*i+1) z m).raise (width K i)

variable {K i : Nat} {L : ℝ} {p : Pose} {m : Mark}

theorem box_bound (small : L ≤ U) (hi : InBand K i p.t) {x : ℝ}
    (h : Within L p.extent x) :
    (inset K i:ℝ) ≤ D*x ∧ (D:ℝ)*x ≤ N-(inset K i:ℝ) := by
  have pos := Dpos
  have s := inset_le hi
  unfold Within margin Pose.extent at h
  obtain ⟨a,b⟩ := h
  have u := mul_le_mul_of_nonneg_left a pos.le
  have v := mul_le_mul_of_nonneg_left b pos.le
  have z := mul_le_mul_of_nonneg_left small pos.le
  constructor <;> linarith only [s,u,v,z,Dside]

theorem side_ok (small : L ≤ U) (hi : InBand K i p.t) (fit : Fits L p) (z : Nat) :
    (side K i z).eval (X p) (Y p) ≤ 0 := by
  have x := box_bound small hi fit.x
  have y := box_bound small hi fit.y
  match z with
  | 0 | 1 | 2 | _+3 =>
    simp only [side,Raw.eval,Int.cast_sub,Int.cast_one,Int.cast_zero,
      Int.cast_natCast,Int.cast_neg,X,Y]
    linarith only [x,y]

theorem own_ok (hi : InBand K i p.t) (h : Owns L p m) (z : Nat) :
    (own K i m z).eval (X p) (Y p) ≤ 0 := by
  have hk := Nat.zero_lt_of_lt hi.1
  have h2 : 2*i+1 ≤ 2*K := by have := hi.1; omega
  have ok : Angle.norm p.t (dx p m) (dy p m) ≤ 1/2 := by
    rw [reverse_dist]
    exact h.inside.trans (by norm_num)
  have u := (signed_le z _ _ _).trans (own_midpoint hi.band ok)
  rw [← tmid,tstep] at u
  have main : (atMark (2*K) (2*i+1) z m).eval (X p) (Y p) ≤ width K i := by
    have k2 : 0 < 2*K := by omega
    rw [mark_eval k2 h2]
    apply le_trans _ (width_le hk i)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left u (mul_pos (qpos k2 _) Dpos).le
  simp only [own,Raw.eval,Raw.raise,Int.cast_add,Int.cast_natCast] at main ⊢
  linarith only [main]

def coord (m : Mark) (c : Cut) : Option Raw :=
  let d : Int := if c.upper then 1 else -1
  match c.test with
  | .x j n => if m = j then some ⟨d,0,d*n*1000⟩ else none
  | .y j n => if m = j then some ⟨0,d,d*n*1000⟩ else none
  | _ => none

def misses (K i : Nat) (m : Mark) (c : Cut) : Bool :=
  match c.test with
  | .angle j n d =>
    m == j && 0 < d && (if c.upper then n*K < i*d else (i+1:Int)*d < n*K)
  | _ => false

theorem coord_ok {a : Mark → Pose} {c : Cut} {r : Raw} (k : coord m c = some r)
    (ok : c.Holds a) : r.eval (X (a m)) (Y (a m)) ≤ 0 := by
  rcases c with ⟨w,u⟩
  cases w <;> cases u <;> simp [coord,Cut.Holds,Test.val] at k ok
  all_goals obtain ⟨rfl,rfl⟩ := k
  all_goals simp only [Raw.eval,X,Y,D]; push_cast; linarith only [ok]

theorem misses_ok {a : Mark → Pose} {c : Cut} (hi : InBand K i (a m).t)
    (k : misses K i m c) (ok : c.Holds a) : False := by
  rcases c with ⟨w,u⟩
  have hk := Nat.zero_lt_of_lt hi.1
  have kpos : 0 < (K:ℝ) := by exact_mod_cast hk
  cases w with
  | x | y => simp [misses] at k
  | angle j n d =>
    cases u <;> simp only [misses,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      Bool.false_eq_true,↓reduceIte,Cut.Holds,Test.val] at k ok
    · obtain ⟨⟨rfl,hd⟩,bad⟩ := k
      have h : ((i:ℝ)+1)*d < (n:ℝ)*K := by exact_mod_cast bad
      have high := (le_div_iff₀ kpos).mp hi.2.2
      push_cast at high
      have pd : 0 < (d:ℝ) := by exact_mod_cast hd
      linarith only [h,mul_le_mul_of_nonneg_right high pd.le,
        mul_le_mul_of_nonneg_right ok kpos.le]
    · obtain ⟨⟨rfl,hd⟩,bad⟩ := k
      have h : (n:ℝ)*K < (i:ℝ)*d := by exact_mod_cast bad
      have low := (div_le_iff₀ kpos).mp hi.2.1
      have pd : 0 < (d:ℝ) := by exact_mod_cast hd
      linarith only [h,mul_le_mul_of_nonneg_right low pd.le,
        mul_le_mul_of_nonneg_right ok kpos.le]

end ConjectureLab.Pack18.Clip
