module

public import ConjectureLab.Pack18.Angle
public import ConjectureLab.Pack18.RackStrips
public import ConjectureLab.Pack18.RackData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The rack covers the continuum of admissible orientations and centers. -/
@[expose] public section
namespace ConjectureLab.Pack18.Rack
open Angle

theorem K_pos : (0:ℝ) < K := by norm_num [K]
theorem D_pos : (0:ℝ) < D := by norm_num [D]

noncomputable def slope (i : Nat) := (i:ℝ)/K
noncomputable def mid (a b : Nat) := ((a:ℝ)+b)/(2*K)
noncomputable def gap (a b : Nat) := ((b:ℝ)-a)/K

theorem slope_mono {a b : Nat} (lt : a < b) : slope a < slope b :=
  div_lt_div_of_pos_right (by exact_mod_cast lt) K_pos

theorem slope_nonneg (i : Nat) : 0 ≤ slope i :=
  div_nonneg (by positivity) K_pos.le

theorem mid_nonneg (a b : Nat) : 0 ≤ mid a b := by
  have := K_pos
  unfold mid
  positivity

theorem mid_dist {a b : Nat} {t : ℝ} (ht : t ∈ Set.Icc (slope a) (slope b)) :
    2*|t-mid a b| ≤ gap a b := by
  have h1 : mid a b = (slope a+slope b)/2 := by
    unfold mid slope
    ring
  have h2 : gap a b = slope b-slope a := by
    unfold gap slope
    ring
  rw [h1,h2]
  rcases le_total 0 (t-(slope a+slope b)/2) with pos | neg
  · rw [abs_of_nonneg pos]; linarith only [ht.2]
  · rw [abs_of_nonpos neg]; linarith only [ht.1]

noncomputable def reach (t : ℝ) := (D:ℝ)*(C t+S t)/2

theorem wall_endpoint {k w : Nat} (hk : k ≤ K) (cert : wall k w = true) :
    (w:ℝ) ≤ reach (slope k) := by
  have lt := K_pos
  have sq : k*k ≤ K*K := Nat.mul_le_mul hk hk
  simp only [wall,decide_eq_true_eq] at cert
  have h : 2*(w:ℝ)*((K:ℝ)*K+(k:ℝ)*k) ≤
      (D:ℝ)*((K:ℝ)*K-(k:ℝ)*k+2*k*K) := by
    have hc := Nat.cast_le (α:=ℝ) |>.mpr cert
    push_cast [Nat.cast_sub sq] at hc
    exact hc
  have form : reach (slope k) =
      (D:ℝ)*((K:ℝ)*K-(k:ℝ)*k+2*k*K)/(2*((K:ℝ)*K+(k:ℝ)*k)) := by
    unfold reach C S slope
    field_simp
  rw [form]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith only [h])

theorem wall_sound {a b w : Nat} {t : ℝ} (hab : a < b) (hb : b ≤ K)
    (left : wall a w = true) (right : wall b w = true)
    (ht : t ∈ Set.Icc (slope a) (slope b)) :
    (w:ℝ) ≤ reach t := by
  obtain ⟨l,r,hl,hr,hc,hs,one,_⟩ := interpolation (slope_nonneg a) (slope_mono hab) ht
  have low := wall_endpoint (hab.le.trans hb) left
  have high := wall_endpoint hb right
  have form : reach t = l * reach (slope a) + r * reach (slope b) := by
    unfold reach
    rw [hc,hs]
    ring
  rw [form]
  linarith only [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) w) one,
    mul_le_mul_of_nonneg_left low hl, mul_le_mul_of_nonneg_left high hr]

structure MidFrame (f : Frame) (a b : Nat) : Prop where
  posA : (0:ℝ) < f.A
  posB : (0:ℝ) < f.B
  posQ : (0:ℝ) < f.Q
  along : (f.A:ℝ) = f.Q*C (mid a b)
  perp : (f.B:ℝ) = f.Q*S (mid a b)

theorem frame_sound {a b : Nat} (w h : Nat) (hab : a < b) (hb : b ≤ K) :
    MidFrame (frame a b w h) a b := by
  have lt := K_pos
  have h0 : 0 < a+b := by omega
  have less : (a+b)*(a+b) < 4*K*K := by
    have lt' : a+b < 2*K := by omega
    have pos : 0 < 2*K := by omega
    calc
      _ < (2*K)*(2*K) := Nat.mul_self_lt_mul_self lt'
      _ = _ := by ring
  constructor
  · exact_mod_cast (Nat.sub_pos_of_lt less)
  · have hp : 0 < 4*K*(a+b) := Nat.mul_pos (by omega) h0
    exact_mod_cast hp
  · have hp : 0 < 4*K*K+(a+b)*(a+b) := by
      exact Nat.add_pos_left (Nat.zero_lt_of_lt less) _
    exact_mod_cast hp
  · simp only [frame, Nat.cast_sub less.le]
    push_cast
    unfold C mid
    field_simp
    ring
  · simp only [frame]
    push_cast
    unfold S mid
    field_simp
    ring

theorem MidFrame.circle {f : Frame} {a b : Nat} (hf : MidFrame f a b) :
    (f.A:ℝ)^2 + (f.B:ℝ)^2 = (f.Q:ℝ)^2 := by
  rw [hf.along,hf.perp]
  linear_combination (f.Q:ℝ)^2 * unit (mid a b)

theorem mx_bound : ∀ i : Fin 21, mx i ≤ N := by decide +kernel

def Marked (t x y : ℝ) : Prop :=
  ∃ i : Fin 21, |u t ((mx i:ℝ)-x) ((my i:ℝ)-y)| ≤ radius ∧
    |v t ((mx i:ℝ)-x) ((my i:ℝ)-y)| ≤ radius

theorem hit_sound {f : Frame} {a b : Nat} {x y t : ℝ}
    (hf : MidFrame f a b) (hab : a < b)
    (hh : f.h * (K + (b-a)) ≤ radius * f.Q * K)
    (ht : t ∈ Set.Icc (slope a) (slope b))
    (hit : Hit f (f.proj x y) (f.trans x y)) : Marked t x y := by
  obtain ⟨i,hi,hu,hv⟩ := hit
  have eqx : (f.u i:ℝ)-f.proj x y =
      f.Q*u (mid a b) ((mx i:ℝ)-x) ((my i:ℝ)-y) := by
    simp only [Frame.u,Frame.proj,u]
    push_cast
    rw [hf.along,hf.perp]
    ring
  have eqy : (f.v i:ℝ)-f.trans x y =
      f.Q*v (mid a b) ((mx i:ℝ)-x) ((my i:ℝ)-y) := by
    simp only [Frame.v,Frame.trans,v,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (mx_bound ⟨i,hi⟩)]
    rw [hf.along,hf.perp]
    ring
  rw [eqx,abs_mul,abs_of_pos hf.posQ,mul_comm] at hu
  rw [eqy,abs_mul,abs_of_pos hf.posQ,mul_comm] at hv
  have low := (slope_nonneg a).trans ht.1
  have hu' := (le_div_iff₀ hf.posQ).mpr hu
  have hv' := (le_div_iff₀ hf.posQ).mpr hv
  obtain ⟨h1,h2⟩ := frame_change low (mid_nonneg a b) (mid_dist ht) hu' hv'
  have bound : (1+gap a b)*((f.h:ℝ)/f.Q) ≤ radius := by
    have step := Nat.cast_le (α:=ℝ) |>.mpr hh
    push_cast [Nat.cast_sub hab.le] at step
    have := K_pos
    have := hf.posQ
    unfold gap
    field_simp
    linarith only [step]
  exact ⟨⟨i,hi⟩,h1.trans bound,h2.trans bound⟩

def Between (t x : ℝ) := reach t ≤ x ∧ x ≤ (N:ℝ) - reach t

theorem good_sound {a : Nat} {s : Slab} {t x y : ℝ}
    (ok : good a s = true) (ht : t ∈ Set.Icc (slope a) (slope s.last))
    (hx : Between t x) (hy : Between t y) : Marked t x y := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hab,hb⟩,hw⟩,left⟩,right⟩,hh⟩,cols⟩ := ok
  have w := wall_sound hab hb left right ht
  have hf := frame_sound s.w s.h hab hb
  have box (z : ℝ) (hz : Between t z) :
      z ∈ Set.Icc (s.w:ℝ) ((frame a s.last s.w s.h).cap:ℝ) := by
    exact ⟨w.trans hz.1,hz.2.trans ((sub_le_sub_left w _).trans_eq (Nat.cast_sub hw).symm)⟩
  exact hit_sound hf hab hh ht
    (from_box cols hf.posA hf.posB hw hf.circle (box x hx) (box y hy))

theorem check_sound {a : Nat} {ss : List Slab} {t x y : ℝ}
    (ok : check a ss = true) (ha : a < K)
    (ht : t ∈ Set.Icc (slope a) 1)
    (hx : Between t x) (hy : Between t y) : Marked t x y := by
  induction ss generalizing a with
  | nil =>
    simp only [check,beq_iff_eq] at ok
    exact False.elim (ha.ne ok)
  | cons s rest ih =>
    rw [check,Bool.and_eq_true] at ok
    by_cases split : t ≤ slope s.last
    · exact good_sound ok.1 ⟨ht.1,split⟩ hx hy
    · have lt : s.last < K := by
        by_contra! bad
        have hh : 1 ≤ slope s.last := (one_le_div K_pos).mpr (by exact_mod_cast bad)
        exact split (ht.2.trans hh)
      exact ih ok.2 lt ⟨(lt_of_not_ge split).le,ht.2⟩

/-- The accepted integer certificate gives a strict mark in every real pose. -/
theorem cover {t x y : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : Between t x) (hy : Between t y) : Marked t x y :=
  check_sound accepted (by decide) ⟨by simpa [slope] using ht.1,ht.2⟩ hx hy

end ConjectureLab.Pack18.Rack
