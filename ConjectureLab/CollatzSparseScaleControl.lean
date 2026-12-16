module

public import ConjectureLab.CollatzSparseScaleCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Length estimates from a common set of exceptional dyadic indices

The same supply of levels applies across the join at a minimum.
No bound on the last exceptional index is assumed.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

open Finset HeightIncrements

noncomputable section

variable {E : Finset ℕ} {s x t p r m k N d g i j : ℕ} {A : ℝ}

/-- The parameter N m counts indices across all segment lengths,
numbers of pairs up to m and positive starting states. -/
def Cover (N : ℕ → ℕ) : Prop := ∀ m : ℕ, 0 < m →
  ∃ E : Finset ℕ, E.card ≤ N m ∧ Trigger m E

theorem _root_.ConjectureLab.Collatz.Sparse.HeightGrid.RationalIntervalTheorem.scale_cover
    (ef : RationalIntervalTheorem) : Cover countLimit := fun m _ => fixed_cover ef.intervals.input m

theorem estimate (bad : Trigger m E) (card : E.card ≤ N) (g : ℕ)
    (size : k ≤ m*g) (px : 0 < x) (e : Path k d x t) :
    (t:ℝ) ≤ 2048 * ((17/10)^g * 2^(14*N)) * h x := by
  have a := portions bad g size px e 0
  rw [zero_add,show V 0 0 x = h x by simp [V]] at a
  have c := a.bound (by positivity) (one_le_h px) card
  unfold V at c
  rw [Nat.cast_zero] at c
  linarith only [c,h_nonneg (orbit shortcut t x)]

theorem joined (bad : Trigger m E) (card : E.card ≤ N)
    (pm : 0 < m) (g : ℕ) (size : i+j ≤ m*g)
    (px : 0 < x) (front : Path i d x s) {c : ℕ}
    (back : Path j c (orbit shortcut s x) (t-s))
    (le : s ≤ t) (close : x ≤ 2*orbit shortcut t x) :
    (t:ℝ) ≤ 4096 * ((17/10)^(g+1) * 2^(14*N)) * h (orbit shortcut s x) := by
  obtain ⟨u,v,iu,jv,uv⟩ := split_groups pm size
  have mid := advance_of_le (E:=E) (by norm_num)
    (zero_join close (shortcut_positive px _) (t-s))
  have right := portions bad v jv (shortcut_positive px s) back 0
  rw [zero_add,← shortcut_orbit_add,Nat.add_sub_of_le le,
    show V 0 0 (orbit shortcut s x)=h (orbit shortcut s x) by simp [V]] at right
  have left := portions bad u iu px front (t-s)
  have both := (right.trans mid (by norm_num)).trans left (by positivity)
  have h := both.bound (by positivity) (one_le_h (shortcut_positive px _)) card
  rw [Nat.sub_add_cancel le,V,Nat.cast_zero] at h
  rw [← uv,pow_add]
  linarith only [h,h_nonneg (orbit shortcut s x)]

theorem multiplier_one (g N : ℕ) : (1:ℝ) ≤ (17/10)^g * 2^(14*N) :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))

theorem logarithm {v : ℝ} (pos : 0 < v) (c g N : ℕ)
    (le : v ≤ 2^c * ((17/10)^g * 2^(14*N))) :
    bits v ≤ c + g*rate + 14*N := by
  apply (bits_mono pos le).trans_eq
  rw [bits_product (by positivity) (by positivity),
    bits_product (by positivity) (by positivity),bits_two,bits_two,bits_pow]
  unfold rate
  push_cast
  ring

theorem forward_bound (bad : Trigger m E) (card : E.card ≤ N)
    (g : ℕ) (size : k ≤ m*g) (px : 0 < x) (e : Path k d x t) :
    forward x t ≤ 12 + g*rate + 14*N := by
  have pos := zero_lt_one.trans_le (one_le_h px)
  have time := estimate bad card g size px e
  have ratio := (div_le_iff₀ pos).mpr time
  unfold forward
  have q := logarithm (show 0 < 1+(t:ℝ)/h x by positivity) 12 g N
    (by linarith only [ratio,multiplier_one g N])
  simpa only [Nat.cast_ofNat] using q

theorem closed_bound (bad : Trigger m E) (card : E.card ≤ N)
    (pm : 0 < m) (g : ℕ) (size : k ≤ m*g)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Path k d x t) (le : s ≤ t)
    (low : orbit shortcut s x ≤ 16*p^16) (close : 2^r*x ≤ 2*orbit shortcut t x) :
    returning p ≤ 15 + ((g:ℝ)+1)*rate + 14*N := by
  obtain ⟨u,ut,lo,i,j,c,ij,a,b⟩ := e.boundary le
  have time := joined bad card pm g (ij.le.trans size) px a b ut
    ((Nat.le_mul_of_pos_left x (Nat.two_pow_pos r)).trans close)
  let z := orbit shortcut u x
  have one : 1 ≤ h z := one_le_h (shortcut_positive px _)
  have den := zero_lt_one.trans_le one
  have cap : h z ≤ 5 + 16*bits p := small_height pp (lo.trans low)
  have end_h : h (orbit shortcut t x) ≤ h z + (2/3)*(t:ℝ) := by
    have h := h_segment (orbit shortcut u x) (t-u)
    rw [← shortcut_orbit_add,Nat.add_sub_of_le ut] at h
    have v : ((t-u:ℕ):ℝ) ≤ t := by exact_mod_cast Nat.sub_le t u
    exact h.trans (by unfold z; linarith only [v])
  have eq : (t:ℝ)+r=p := by exact_mod_cast len
  have place : (p:ℝ) ≤ 2*(h z + t) := by
    linarith only [tail_bits px close,end_h,eq,one,Nat.cast_nonneg (α:=ℝ) t]
  have ratio := (div_le_iff₀ den).mpr time
  have value : 1 + (p:ℝ)/(5+16*bits p) ≤ 2^15 * ((17/10)^(g+1) * 2^(14*N)) := by
    calc
      _ ≤ 1 + (p:ℝ)/h z :=
        add_le_add_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _) den cap) _
      _ ≤ 1 + (2*(h z + t))/h z :=
        add_le_add_right (div_le_div_of_nonneg_right place den.le) _
      _ = 3 + 2*((t:ℝ)/h z) := by
        rw [mul_div_assoc,add_div,div_self den.ne']
        ring
      _ ≤ _ := by linarith only [ratio,multiplier_one (g+1) N]
  have hp := den.trans_le cap
  simpa only [returning,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using
    logarithm (by positivity) 15 (g+1) N value

theorem near_bound (bad : Trigger m E) (card : E.card ≤ N)
    (pm : 0 < m) (g : ℕ) (size : k ≤ m*g)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Path k d x t)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    returning p ≤ 15 + ((g:ℝ)+1)*rate + 14*N := by
  rcases lt_or_gt_of_ne (Markers.powers_ne pp (oddSteps t x)) with lo|hi
  · have near : 32*p^15*(2^r*x) ≤ 32*p^15*orbit shortcut t x + 2^r*x :=
      le_of_not_gt (fun cut => fail (Or.inl ⟨lo,cut⟩))
    obtain ⟨i,lt,small⟩ := small_of_close px pp len lo near
    have close : 2^r*x ≤ 2*orbit shortcut t x := by
      have one : 1 ≤ p^15 := Nat.pow_pos pp
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*p^15 by positivity)
      nlinarith only [near,Nat.mul_le_mul_right (2^r*x) one,
        Nat.zero_le (p^15*(2^r*x))]
    exact closed_bound bad card pm g size px pp len e lt.le small.le close
  exact False.elim (fail (Or.inr ⟨hi,increasing_separated px pp len hi⟩))

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale
