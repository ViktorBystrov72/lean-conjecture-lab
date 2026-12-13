module

public import ConjectureLab.Pack18.RackCheck
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Soundness of the strip check

All coordinates are measured in billionths. The first two wall pairs in
Window are obtained by inverting the frame. They permit the two ends of an
interval chain to be justified by different sides of the actual center box.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Rack

structure Window (f : Frame) (u v : ℝ) : Prop where
  posA : (0 : ℝ) < f.A
  posB : (0 : ℝ) < f.B
  minX : f.A*u + (f.B:ℝ)*f.B*N ≥ f.B*v + (f.Q:ℝ)*f.Q*f.w
  maxX : f.A*u + (f.B:ℝ)*f.B*N ≤ f.B*v + (f.Q:ℝ)*f.Q*f.cap
  minY : f.A*v + f.B*u ≥ (f.Q:ℝ)*f.Q*f.w + (f.A:ℝ)*f.B*N
  maxY : f.A*v + f.B*u ≤ (f.Q:ℝ)*f.Q*f.cap + (f.A:ℝ)*f.B*N
  minV : ((f.A:ℝ)+f.B)*f.w ≤ v
  maxV : v ≤ ((f.A:ℝ)+f.B)*f.cap

def Hit (f : Frame) (u v : ℝ) : Prop :=
  ∃ i : Nat, i < 21 ∧ |(f.u i : ℝ) - u| ≤ f.h ∧ |(f.v i : ℝ) - v| ≤ f.h

variable {f : Frame} {u v : ℝ} {l r i : Nat}

theorem below_sound (ok : below f l r i = true) (h : Window f u v)
    (hl : (l : ℝ) ≤ u) (hr : u ≤ r) : (f.v i : ℝ) ≤ v + f.h := by
  simp only [below, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (h0 | h0) | h0
  · have hh : (f.v i : ℝ) ≤ ((f.A : ℝ)+f.B)*f.w + f.h := by exact_mod_cast h0
    linarith only [hh,h.minV]
  · have hh : (f.B:ℝ)*f.v i + (f.Q:ℝ)*f.Q*f.cap ≤
        (f.A:ℝ)*l + (f.B:ℝ)*f.B*N + (f.B:ℝ)*f.h := by exact_mod_cast h0
    apply le_of_mul_le_mul_left _ h.posB
    linarith only [hh,h.maxX,mul_le_mul_of_nonneg_left hl h.posA.le]
  · have hh : (f.A:ℝ)*f.v i + (f.B:ℝ)*r ≤
        (f.Q:ℝ)*f.Q*f.w + (f.A:ℝ)*f.B*N + (f.A:ℝ)*f.h := by exact_mod_cast h0
    apply le_of_mul_le_mul_left _ h.posA
    linarith only [hh,h.minY,mul_le_mul_of_nonneg_left hr h.posB.le]

theorem above_sound (ok : above f l r i = true) (h : Window f u v)
    (hl : (l : ℝ) ≤ u) (hr : u ≤ r) : v ≤ (f.v i : ℝ) + f.h := by
  simp only [above, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (h0 | h0) | h0
  · have hh : ((f.A:ℝ)+f.B)*f.cap ≤ (f.v i : ℝ) + f.h := by exact_mod_cast h0
    exact h.maxV.trans hh
  · have hh : (f.A:ℝ)*r + (f.B:ℝ)*f.B*N ≤
        (f.B:ℝ)*(f.v i+(f.h:ℝ)) + (f.Q:ℝ)*f.Q*f.w := by exact_mod_cast h0
    apply le_of_mul_le_mul_left _ h.posB
    linarith only [hh,h.minX,mul_le_mul_of_nonneg_left hr h.posA.le]
  · have hh : (f.Q:ℝ)*f.Q*f.cap + (f.A:ℝ)*f.B*N ≤
        (f.A:ℝ)*(f.v i+(f.h:ℝ)) + (f.B:ℝ)*l := by exact_mod_cast h0
    apply le_of_mul_le_mul_left _ h.posA
    linarith only [hh,h.maxY,mul_le_mul_of_nonneg_left hl h.posB.le]

theorem across_sound (ok : across f l r i = true)
    (hl : (l : ℝ) ≤ u) (hr : u ≤ r) (low : (f.v i : ℝ) ≤ v + f.h)
    (high : v ≤ (f.v i : ℝ) + f.h) : Hit f u v := by
  simp only [across, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hi,a⟩,b⟩ := ok
  have ha : (f.u i:ℝ) ≤ (l:ℝ) + f.h := by exact_mod_cast a
  have hb : (r:ℝ) ≤ (f.u i:ℝ) + f.h := by exact_mod_cast b
  refine ⟨i,hi,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

theorem chain_sound {js : List Nat} (ok : chain f l r i js = true)
    (h : Window f u v) (hl : (l : ℝ) ≤ u) (hr : u ≤ r)
    (low : (f.v i : ℝ) ≤ v + f.h) : Hit f u v := by
  induction js generalizing i with
  | nil =>
    simp only [chain, Bool.and_eq_true] at ok
    exact across_sound ok.1 hl hr low (above_sound ok.2 h hl hr)
  | cons j rest ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases le_or_gt v ((f.v i : ℝ) + f.h) with hv | hv
    · exact across_sound ok.1.1 hl hr low hv
    · have step : (f.v j:ℝ) ≤ (f.v i:ℝ) + 2*f.h := by exact_mod_cast ok.1.2
      exact ih ok.2 (by linarith only [hv,step])

theorem strips_sound {cols : List Strip} (ok : strips f l cols = true)
    (h : Window f u v) (hl : (l : ℝ) ≤ u) (hr : u ≤ ((f.A:ℝ)+f.B)*f.cap) :
    Hit f u v := by
  induction cols generalizing l with
  | nil => simp [strips] at ok
  | cons s rest ih =>
    simp only [strips, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases le_or_gt u s.right with hu | hu
    · exact chain_sound ok.1.2 h hl hu (below_sound ok.1.1 h hl hu)
    · rcases ok.2 with done | more
      · have he : ((f.A:ℝ)+f.B)*f.cap ≤ s.right := by exact_mod_cast done
        exact False.elim (hu.not_ge (hr.trans he))
      · exact ih more hu.le

noncomputable def Frame.proj (f : Frame) (x y : ℝ) := f.A*x + f.B*y
noncomputable def Frame.trans (f : Frame) (x y : ℝ) := f.A*y + f.B*((N:ℝ)-x)

theorem from_box {x y : ℝ} {cols : List Strip}
    (ok : strips f ((f.A+f.B)*f.w) cols = true)
    (ha : (0:ℝ) < f.A) (hb : (0:ℝ) < f.B) (hw : f.w ≤ N)
    (hq : (f.A:ℝ)^2 + (f.B:ℝ)^2 = (f.Q:ℝ)^2)
    (hx : x ∈ Set.Icc (f.w:ℝ) (f.cap:ℝ)) (hy : y ∈ Set.Icc (f.w:ℝ) (f.cap:ℝ)) :
    Hit f (f.proj x y) (f.trans x y) := by
  have hc : (f.cap:ℝ) = (N:ℝ)-f.w := Nat.cast_sub hw
  have hnx : (N:ℝ)-x ∈ Set.Icc (f.w:ℝ) (f.cap:ℝ) :=
    ⟨by linarith only [hc,hx.2],by linarith only [hc,hx.1]⟩
  have bounds (a b : ℝ) (aa : a ∈ Set.Icc (f.w:ℝ) (f.cap:ℝ))
      (bb : b ∈ Set.Icc (f.w:ℝ) (f.cap:ℝ)) :
      ((f.A:ℝ)+f.B)*f.w ≤ f.A*a + f.B*b ∧ f.A*a + f.B*b ≤ ((f.A:ℝ)+f.B)*f.cap := by
    rw [add_mul,add_mul]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left aa.1 ha.le)
      (mul_le_mul_of_nonneg_left bb.1 hb.le),add_le_add
      (mul_le_mul_of_nonneg_left aa.2 ha.le) (mul_le_mul_of_nonneg_left bb.2 hb.le)⟩
  have ax : f.A * f.proj x y + (f.B:ℝ)*f.B*N =
      f.B * f.trans x y + (f.Q:ℝ)*f.Q*x := by
    unfold Frame.proj Frame.trans
    linear_combination x * hq
  have ay : f.A * f.trans x y + f.B * f.proj x y =
      (f.Q:ℝ)*f.Q*y + (f.A:ℝ)*f.B*N := by
    unfold Frame.proj Frame.trans
    linear_combination y * hq
  have nonneg : 0 ≤ (f.Q:ℝ)*f.Q := by positivity
  refine strips_sound (u := f.proj x y) ok ?_ ?_ (bounds x y hx hy).2
  · refine ⟨ha,hb,?_,?_,?_,?_,(bounds y _ hy hnx).1,(bounds y _ hy hnx).2⟩
    · rw [ax]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx.1 nonneg)
    · rw [ax]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx.2 nonneg)
    · rw [ay]; exact add_le_add (mul_le_mul_of_nonneg_left hy.1 nonneg) le_rfl
    · rw [ay]; exact add_le_add (mul_le_mul_of_nonneg_left hy.2 nonneg) le_rfl
  · push_cast
    exact (bounds x y hx hy).1

end ConjectureLab.Pack18.Rack
