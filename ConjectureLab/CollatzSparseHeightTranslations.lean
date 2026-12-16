module

public import ConjectureLab.CollatzSparseBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Two bounded translations for a Collatz segment

The input and output shifts may differ. A nonzero translated input is
required. The one-sided lower bound on the output shift makes it possible
to adjoin a short word on either side at cost one unit per extra step.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse

section

variable {l L k m x t r p n s : ℕ}

def Translated (l x t : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ 3^l ∧ ∃ a b : ℤ,
    a.natAbs ≤ 3^l ∧ (d:ℤ) - 3^l ≤ b ∧ b ≤ 3^l ∧ (↑(d*x:ℕ):ℤ)+a ≠ 0 ∧
    (2:ℤ)^t * (↑(d*orbit shortcut t x:ℕ)+b) = 3^oddSteps t x * (↑(d*x:ℕ)+a)

inductive Description (l : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : Description l 0 x 0
  | step {k x t s : ℕ} (prev : Description l k x t)
      (next : Translated l (orbit shortcut t x) s) : Description l (k+1) x (t+s)

theorem Translated.weaken (h : Translated l x t) (le : l ≤ L) : Translated L x t := by
  obtain ⟨d,pd,bd,a,b,aa,lo,hi,nz,eq⟩ := h
  have cap : (3:ℕ)^l ≤ 3^L := Nat.pow_le_pow_right (by decide) le
  have c : (3:ℤ)^l ≤ 3^L := by exact_mod_cast cap
  exact ⟨d,pd,bd.trans cap,a,b,aa.trans cap,by omega,hi.trans c,nz,eq⟩

theorem Translated.zero (px : 0 < x) : Translated 0 x 0 :=
  ⟨1,by decide,by decide,0,0,by decide,by decide,by decide,
    by simp only [one_mul,add_zero]; positivity,by simp [orbit,oddSteps]⟩

theorem Translated.size (h : Translated l x t) : 2^t ≤ 3^l*(x+1) := by
  obtain ⟨d,_,bd,a,b,aa,_,_,nz,eq⟩ := h
  have dv : (2:ℤ)^t ∣ 3^oddSteps t x * (↑(d*x:ℕ)+a) := ⟨_,eq.symm⟩
  have v := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at v
  have u : 2^t ∣ (↑(d*x:ℕ)+a).natAbs :=
    ((show Nat.Coprime 2 3 by decide).pow_left t |>.pow_right (oddSteps t x)).dvd_of_dvd_mul_left v
  apply (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) u).trans
  rw [Nat.mul_succ]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_natCast]
  exact Nat.add_le_add (Nat.mul_le_mul_right x bd) aa

theorem Translated.clear (h : Translated l x t) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 3^l ∧ ∀ M : ℕ, 0 < M → d ∣ M →
      ∃ a b : ℤ, a.natAbs ≤ M*3^l ∧ b.natAbs ≤ M*3^l ∧ (↑(M*x:ℕ):ℤ)+a ≠ 0 ∧
        (2:ℤ)^t * (↑(M*orbit shortcut t x:ℕ)+b) =
          3^oddSteps t x * (↑(M*x:ℕ)+a) := by
  obtain ⟨d,pd,bd,a,b,aa,lo,hi,nz,eq⟩ := h
  refine ⟨d,pd,bd,?_⟩
  rintro _ pos ⟨c,rfl⟩
  have pc : 0 < c := Nat.pos_of_mul_pos_left pos
  have cap : c ≤ d*c := Nat.le_mul_of_pos_left _ pd
  have bb : b.natAbs ≤ 3^l := by
    have v : (↑(3^l:ℕ):ℤ) = (3:ℤ)^l := by push_cast; rfl
    omega
  have scale (u : ℕ) (z : ℤ) :
      (↑(d*c*u:ℕ):ℤ)+c*z = c*((↑(d*u:ℕ):ℤ)+z) := by push_cast; ring
  refine ⟨c*a,c*b,?_,?_,?_,?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul cap aa
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul cap bb
  · rw [scale]
    exact mul_ne_zero (by positivity) nz
  rw [scale,scale,mul_left_comm _ (c:ℤ),eq,mul_left_comm _ (c:ℤ)]

theorem intercept_cap (x p : ℕ) : intercept x p + 2^p ≤ 3^p := by
  have e := (shortcut_envelope p x).2
  rw [Nat.mul_succ,evaluate] at e
  omega

theorem translated_odd_count (e : Power x p n) :
    oddSteps (p*n) x = oddSteps p x * n := by
  induction n with
  | zero => simp [oddSteps]
  | succ n ih =>
    have u := (equal_coefficients (e n (Nat.lt_succ_self n))).1
    have f := ih (fun j lt => e j (lt.trans (Nat.lt_succ_self _)))
    rw [Nat.mul_succ,Nat.mul_succ,oddSteps_add,f,u.symm]

theorem Power.translate_moving (e : Power x p n) (pp : 0 < p)
    (mv : orbit shortcut p x ≠ x) : Translated p x (p*n) := by
  let D := (3:ℤ)^oddSteps p x-2^p
  have dn : D ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Markers.powers_ne pp (oddSteps p x))
  have pd : 0 < D.natAbs := Int.natAbs_pos.mpr dn
  have c := intercept_cap x p
  have cc : (intercept x p:ℤ)+2^p ≤ 3^p := by exact_mod_cast c
  have h3 : (3:ℤ)^oddSteps p x ≤ 3^p :=
    pow_le_pow_right₀ (by norm_num) (oddSteps_le _ _)
  have v3 : 0 ≤ (3:ℤ)^oddSteps p x := by positivity
  have v2 : 0 ≤ (2:ℤ)^p := by positivity
  have bound : (↑(3^p:ℕ):ℤ) = (3:ℤ)^p := by push_cast; rfl
  have bd : D.natAbs ≤ 3^p := by unfold D; omega
  obtain ⟨a,aa,lo,hi,eq⟩ : ∃ a : ℤ,
      a.natAbs ≤ 3^p ∧ (D.natAbs:ℤ)-3^p ≤ a ∧ a ≤ 3^p ∧
        D*a = D.natAbs * (intercept x p:ℤ) := by
    rcases lt_or_gt_of_ne dn with neg|pos
    · have da : (D.natAbs:ℤ) = -D := by omega
      refine ⟨-(intercept x p:ℤ),?_,?_,?_,?_⟩
      · rw [Int.natAbs_neg,Int.natAbs_natCast]; omega
      · rw [da]; unfold D; omega
      · omega
      rw [da]; ring
    have da : (D.natAbs:ℤ) = D := by omega
    refine ⟨(intercept x p:ℤ),?_,?_,?_,?_⟩
    · rw [Int.natAbs_natCast]; omega
    · omega
    · omega
    rw [da]
  refine ⟨D.natAbs,pd,bd,a,a,aa,lo,hi,moved_at pd mv eq,?_⟩
  rw [translated_odd_count e]
  exact e.translated_at eq

theorem Block.translated (e : Block l x t) (av : ¬Short l x t) : Translated l x t := by
  obtain ⟨p,n,pp,pl,pn,rfl,power⟩ := e
  have mv : orbit shortcut p x ≠ x := fun h => av
    ⟨0,p,pp,pl,by simpa only [zero_add] using Nat.le_mul_of_pos_right p pn,
      by rw [zero_add]; exact h⟩
  exact (power.translate_moving pp mv).weaken pl

theorem Blocks.describe (e : Blocks l k x t) (av : ¬Short l x t) :
    Description l k x t := by
  induction e with
  | nil => exact .nil _
  | @step k x t s prev next ih =>
    exact .step (ih fun h => av (h.extend (Nat.le_add_right _ _)))
      (next.translated fun h => av h.prepend)

theorem Description.split (e : Description l (k+m) x t) :
    ∃ s r, t = s+r ∧ Description l k x s ∧ Description l m (orbit shortcut s x) r := by
  induction m generalizing t with
  | zero => exact ⟨t,0,rfl,e,.nil _⟩
  | succ m ih =>
    cases e with
    | @step i x t r prev next =>
      obtain ⟨s,q,rfl,a,b⟩ := ih prev
      rw [shortcut_orbit_add] at next
      exact ⟨s,q+r,by omega,a,.step b next⟩

theorem Description.join {i j : ℕ} (a : Description l i x t)
    (b : Description l j (orbit shortcut t x) s) : Description l (i+j) x (t+s) := by
  generalize h : orbit shortcut t x = y at b
  induction b with
  | nil => exact a
  | @step j y u r prev next ih =>
    rw [← add_assoc t u r]
    apply Description.step (ih h)
    rwa [shortcut_orbit_add,h]

theorem integer_evaluate (x p : ℕ) :
    (2:ℤ)^p * orbit shortcut p x = 3^oddSteps p x * x + (intercept x p:ℤ) := by
  exact_mod_cast evaluate x p

theorem Translated.prepend (u : Translated l (orbit shortcut s x) t) :
    Translated (s+l) x (s+t) := by
  obtain ⟨d,pd,bd,a,b,aa,lo,hi,nz,eq⟩ := u
  let j := oddSteps s x
  let c : ℤ := intercept x s
  have le : 3^j ≤ (3:ℕ)^s := Nat.pow_le_pow_right (by decide) (oddSteps_le _ _)
  have lea : (3:ℤ)^j ≤ 3^s := by exact_mod_cast le

  let A : ℤ := d*c + 2^s*a
  have sh : (↑(3^j*d*x:ℕ):ℤ) + A = 2^s*((↑(d*orbit shortcut s x:ℕ):ℤ)+a) := by
    unfold A j c
    push_cast
    linear_combination -(d:ℤ) * integer_evaluate x s
  have na : A.natAbs ≤ 3^(s+l) := by
    unfold A c
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast]
    change d * intercept x s + 2^s * a.natAbs ≤ _
    rw [pow_add]
    apply (Nat.add_le_add (Nat.mul_le_mul_right _ bd) (Nat.mul_le_mul_left _ aa)).trans
    rw [mul_comm (3^l),← add_mul]
    exact Nat.mul_le_mul_right _ (intercept_cap _ _)
  refine ⟨3^j*d,by positivity,by rw [pow_add]; exact Nat.mul_le_mul le bd,
    A,3^j*b,na,?_,?_,?_,?_⟩
  · push_cast
    rw [pow_add]
    nlinarith only [mul_le_mul_of_nonneg_left lo (show 0 ≤ (3:ℤ)^j by positivity),
      mul_le_mul_of_nonneg_right lea (show 0 ≤ (3:ℤ)^l by positivity)]
  · rw [pow_add]
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans
      (mul_le_mul_of_nonneg_right lea (by positivity))
  · rw [sh]
    exact mul_ne_zero (by positivity) nz
  rw [sh,pow_add,oddSteps_add,pow_add,shortcut_orbit_add]
  unfold j
  push_cast at eq ⊢
  linear_combination (2:ℤ)^s*3^oddSteps s x * eq

theorem Translated.append (u : Translated l x t) (s : ℕ) :
    Translated (l+s) x (t+s) := by
  obtain ⟨d,pd,bd,a,b,aa,lo,hi,nz,eq⟩ := u
  let y := orbit shortcut t x
  let j := oddSteps s y
  let c : ℤ := intercept y s
  have ce : c+(2:ℤ)^s ≤ 3^s := by unfold c; exact_mod_cast intercept_cap y s
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have le : (3:ℤ)^j ≤ 3^s := pow_le_pow_right₀ (by norm_num) (oddSteps_le _ _)
  have dh : (d:ℤ) ≤ 3^l := by exact_mod_cast bd
  have tw : (2:ℕ)^s ≤ 3^s := Nat.pow_le_pow_left (by decide) _
  let B : ℤ := 3^j*b-d*c
  have sh : (↑(d*2^s*orbit shortcut (t+s) x:ℕ):ℤ) + B =
      3^j*((↑(d*y:ℕ):ℤ)+b) := by
    rw [shortcut_orbit_add]
    change (↑(d*2^s*orbit shortcut s y:ℕ):ℤ)+B = _
    unfold B j c
    push_cast
    linear_combination (d:ℤ)*integer_evaluate y s
  have st : (↑(d*2^s*x:ℕ):ℤ)+2^s*a = 2^s*((↑(d*x:ℕ):ℤ)+a) := by
    push_cast; ring
  refine ⟨d*2^s,by positivity,by rw [pow_add]; exact Nat.mul_le_mul bd tw,
    2^s*a,B,?_,?_,?_,?_,?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_pow,pow_add,mul_comm (3^l)]
    exact Nat.mul_le_mul tw aa
  · unfold B
    push_cast
    rw [pow_add]
    have u := mul_le_mul_of_nonneg_left lo (show 0 ≤ (3:ℤ)^j by positivity)
    have v := mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr dh)
    have w := mul_le_mul_of_nonneg_left ce (Nat.cast_nonneg (α:=ℤ) d)
    nlinarith only [u,v,w]
  · unfold B
    rw [pow_add]
    nlinarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ (3:ℤ)^j by positivity),
      mul_le_mul_of_nonneg_right le (show 0 ≤ (3:ℤ)^l by positivity),
      mul_nonneg (Nat.cast_nonneg (α:=ℤ) d) hc]
  · rw [st]
    exact mul_ne_zero (by positivity) nz
  rw [sh,st,pow_add,oddSteps_add,pow_add]
  unfold j y
  linear_combination (2:ℤ)^s*3^oddSteps s (orbit shortcut t x) * eq

/-- The unspent length of a translated segment satisfies the same size
bound, with the current value in place of the original source. -/
theorem Translated.remaining (u : Translated l x t) (le : s ≤ t) :
    2^(t-s) ≤ 3^l*(orbit shortcut s x+1) := by
  have low : x ≤ 2^s*orbit shortcut s x :=
    (Nat.le_mul_of_pos_left x (show 0 < 3^oddSteps s x by positivity)).trans
      (shortcut_envelope s x).1
  have cap : x+1 ≤ 2^s*(orbit shortcut s x+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add low (Nat.two_pow_pos s)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
  rw [← pow_add,Nat.add_sub_of_le le,mul_left_comm (2^s) (3^l)]
  exact u.size.trans (Nat.mul_le_mul_left _ cap)

/-- Move a cut forward to a genuine boundary, controlling the extra
length and preserving the original number of segments. -/
theorem Description.boundary (e : Description l k x t) (le : s ≤ t) :
    ∃ u, s ≤ u ∧ u ≤ t ∧ 2^(u-s) ≤ 3^l*(orbit shortcut s x+1) ∧
      ∃ i j, i+j=k ∧ Description l i x u ∧ Description l j (orbit shortcut u x) (t-u) := by
  induction e with
  | nil =>
    have eq : s=0 := by omega
    subst s
    refine ⟨0,le_rfl,le_rfl,?_,0,0,rfl,.nil _,.nil _⟩
    rw [Nat.sub_zero,pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | @step k x t r prev next ih =>
    rcases le_total s t with st|ts
    · obtain ⟨u,su,ut,size,i,j,eq,a,b⟩ := ih st
      refine ⟨u,su,by omega,size,i,j+1,by omega,a,?_⟩
      rw [show t+r-u=t-u+r by omega]
      exact .step b (by rwa [← shortcut_orbit_add,Nat.add_sub_of_le ut])
    refine ⟨t+r,le,le_rfl,?_,k+1,0,rfl,.step prev next,?_⟩
    · have h := next.remaining (show s-t ≤ r by omega)
      rwa [← shortcut_orbit_add,Nat.add_sub_of_le ts,show r-(s-t)=t+r-s by omega] at h
    rw [Nat.sub_self]
    exact .nil _

/-- Symmetric bounds also give a translated segment at one additional
unit of description length. -/
theorem translated_of_bounded {d : ℕ} {a b : ℤ}
    (pd : 0 < d) (bd : d ≤ 3^l) (aa : a.natAbs ≤ 3^l) (bb : b.natAbs ≤ 3^l)
    (nz : (↑(d*x:ℕ):ℤ)+a ≠ 0)
    (eq : (2:ℤ)^t * (↑(d*orbit shortcut t x:ℕ)+b) =
      3^oddSteps t x * (↑(d*x:ℕ)+a)) : Translated (l+1) x t := by
  have c : (↑(3^l:ℕ):ℤ) = (3:ℤ)^l := by push_cast; rfl
  refine ⟨d,pd,?_,a,b,?_,?_,?_,nz,eq⟩ <;> rw [pow_succ] <;> omega

end
end ConjectureLab.Collatz.Sparse
