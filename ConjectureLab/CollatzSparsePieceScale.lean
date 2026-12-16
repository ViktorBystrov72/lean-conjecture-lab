module

public import ConjectureLab.CollatzPeriodicJumps
public import ConjectureLab.CollatzSparseSeparation
public import ConjectureLab.CollatzCycleRowGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An explicit bound using the number of periodic pieces containing ones

Only a piece with an odd input can increase the logarithmic height.
Count such pieces, allowing a partial copy at the end of each one.
A cut at a minimum costs at most one piece, and none for constant runs.
-/

@[expose] public section
namespace ConjectureLab.Collatz.PieceScale

open Real Sparse Bernstein PeriodicJumps Finset

noncomputable section

variable {x l p t a b k j i s r : ℕ}

def alpha : ℝ := log 3 / log 2

def height (l x : ℕ) := (l:ℝ)*log 3 + log ((x:ℝ)+1)

private theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

private theorem log_increase : 0 < log 3 - log 2 :=
  sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))

theorem alpha_one : 1 ≤ alpha :=
  (one_le_div log_two_pos).mpr (log_le_log (by norm_num) (by norm_num))

theorem height_nonneg (l x : ℕ) : 0 ≤ height l x :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)))
    (log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) x]))

private theorem residual_size (x : ℕ) (pl : p ≤ l) :
    (residual (itinerary x) p x).natAbs ≤ 3^l*(x+1) := by
  have th : 3^oddSteps p x ≤ 3^l := Nat.pow_le_pow_right (by decide)
    ((oddSteps_le p x).trans pl)
  have tw : 2^p ≤ 3^l := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) p).trans
    (Nat.pow_le_pow_right (by decide) pl)
  have diff : ((3:ℤ)^oddSteps p x-2^p).natAbs ≤ 3^l := by
    have u : (3:ℤ)^oddSteps p x ≤ (↑(3^l : ℕ):ℤ) := by exact_mod_cast th
    have v : (2:ℤ)^p ≤ (↑(3^l : ℕ):ℤ) := by exact_mod_cast tw
    have pu : 0 ≤ (3:ℤ)^oddSteps p x := by positivity
    have pv : 0 ≤ (2:ℤ)^p := by positivity
    omega
  have c : offset (itinerary x) p ≤ 3^l :=
    (intercept_le x p).trans (Nat.pow_le_pow_right (by decide) pl)
  rw [PeriodicJumps.residual,ones_itinerary,mul_add,mul_one]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ diff) c

theorem piece_size (e : Piece l x t) (av : ¬Short l x t) :
    2^t ≤ 3^l*(x+1) := by
  obtain ⟨p,pp,pl,rep⟩ := e.period
  rcases le_total t p with le|le
  · exact ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) t).trans
      (Nat.pow_le_pow_right (by decide) (le.trans pl))).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have nz : residual (itinerary x) p x ≠ 0 := by
    intro h
    have eq : orbit shortcut p x = x := (fixed_iff (fun _ _ => rfl)).mp h
    exact av ⟨0,p,pp,pl,by omega,by rw [zero_add]; exact eq⟩
  have d := Int.natAbs_dvd_natAbs.mpr ((actual_period x p t).mpr rep)
  rw [Int.natAbs_pow] at d
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) d).trans (residual_size x pl)

theorem piece_log (e : Piece l x t) (av : ¬Short l x t) :
    (t:ℝ)*log 2 ≤ height l x := by
  have cap : (2:ℝ)^t ≤ 3^l*(x+1:ℝ) := by exact_mod_cast piece_size e av
  have h := log_le_log (by positivity) cap
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at h
  exact h

private theorem step_height (l x : ℕ) :
    height l (shortcut x) ≤ height l x + (log 3-log 2)*(oddSteps 1 x:ℝ) := by
  by_cases even : x%2 = 0
  · have u : (shortcut x:ℝ)+1 ≤ (x:ℝ)+1 := by
      exact_mod_cast (show shortcut x + 1 ≤ x+1 by rw [shortcut,ite_eq_left even]; omega)
    have h := log_le_log (by positivity) u
    rw [show oddSteps 1 x = 0 by simp [oddSteps,even], Nat.cast_zero,mul_zero,add_zero]
    exact add_le_add_right h _
  have e : (2:ℝ)*((shortcut x:ℝ)+1) = 3*((x:ℝ)+1) := by
    exact_mod_cast (show 2*(shortcut x+1) = 3*(x+1) by rw [shortcut,ite_eq_right even]; omega)
  have g := congrArg Real.log e
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at g
  rw [show oddSteps 1 x = 1 by simp [oddSteps,even],Nat.cast_one]
  unfold height
  linarith only [g]

theorem segment_height (l x t : ℕ) :
    height l (orbit shortcut t x) ≤ height l x + (log 3-log 2)*(oddSteps t x:ℝ) := by
  induction t with
  | zero => simp [orbit,oddSteps]
  | succ t ih =>
    rw [shortcut_orbit_add,oddSteps_add,Nat.cast_add]
    exact (step_height l (orbit shortcut t x)).trans (by linarith only [ih])

def tag (x t : ℕ) := if oddSteps t x = 0 then 0 else 1

inductive Marked (l : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : Marked l 0 x 0
  | step {x a b j : ℕ} (piece : Piece l x a)
      (tail : Marked l j (orbit shortcut a x) b) : Marked l (tag x a+j) x (a+b)

theorem count_pieces (c : Cover l k x t) : ∃ j ≤ k, Marked l j x t := by
  induction c with
  | nil => exact ⟨0,le_rfl,.nil _⟩
  | step piece tail ih =>
    obtain ⟨j,le,h⟩ := ih
    exact ⟨_,by unfold tag; split <;> omega,.step piece h⟩

theorem Marked.single (e : Piece l x t) : Marked l (tag x t) x t := by
  simpa only [Nat.add_zero] using Marked.step e (.nil _)

theorem piece_cost (e : Piece l x t) (av : ¬Short l x t) :
    (log 3-log 2)*(oddSteps t x:ℝ) ≤ (alpha^tag x t-1)*height l x := by
  by_cases zero : oddSteps t x = 0
  · simp [tag,zero]
  rw [tag, ite_eq_right zero,pow_one]
  have u := (mul_le_mul_of_nonneg_right
    (show (oddSteps t x:ℝ) ≤ t by exact_mod_cast oddSteps_le t x)
    log_two_pos.le).trans (piece_log e av)
  have g := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr alpha_one)
  have a : alpha*log 2 = log 3 := div_mul_cancel₀ _ log_two_pos.ne'
  nlinarith only [g,congrArg (fun z : ℝ => z * (oddSteps t x:ℝ)) a]

theorem Marked.cost (c : Marked l j x t) (av : ¬Short l x t) :
    (log 3-log 2)*(oddSteps t x:ℝ) ≤ (alpha^j-1)*height l x := by
  induction c with
  | nil => simp [oddSteps]
  | @step x a b j e tail ih =>
    have f := piece_cost e (fun h => av (h.extend (Nat.le_add_right _ _)))
    have g := ih (fun h => av h.prepend)
    have h : height l (orbit shortcut a x) ≤ alpha^tag x a * height l x := by
      linarith only [segment_height l x a,f]
    have bnd := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (one_le_pow₀ alpha_one (n:=j)))
    rw [oddSteps_add,Nat.cast_add,pow_add]
    linarith only [f,g,bnd]

theorem Marked.growth (c : Marked l j x t) (av : ¬Short l x t) :
    height l (orbit shortcut t x) ≤ alpha^j * height l x := by
  linarith only [segment_height l x t,c.cost av]

end
end ConjectureLab.Collatz.PieceScale

/-!
## Splitting at a minimum

In a constant run a true interior minimum is impossible.
For longer patterns we may have to charge both parts.
-/

namespace ConjectureLab.Collatz.PieceScale

open Real Sparse Bernstein PeriodicJumps Finset

noncomputable section

variable {x l p t a b k j i s r : ℕ}

def loss (l : ℕ) := if l = 1 then 0 else 1

private theorem interior_loss (px : 0 < x) (e : Piece l x a) (pos : 0 < s)
    (lt : s < a) (low : ∀ h ≤ a+b, orbit shortcut s x ≤ orbit shortcut h x) :
    loss l = 1 := by
  suffices ne : l ≠ 1 by simp [loss,ne]
  intro eq
  obtain ⟨p,pp,pl,rep⟩ := e.period
  rw [show p=1 by omega] at rep
  cases s with
  | zero => omega
  | succ n =>
    have prev := low n (by omega)
    rw [shortcut_orbit_add] at prev
    change shortcut (orbit shortcut n x) ≤ orbit shortcut n x at prev
    have before : orbit shortcut n x % 2 = 0 := by
      by_contra odd
      rw [shortcut,ite_eq_right odd] at prev
      omega
    have after : orbit shortcut (n+1) x % 2 ≠ 0 := by
      intro even
      have next := low (n+1+1) (by omega)
      rw [shortcut_orbit_add (n+1) 1] at next
      change orbit shortcut (n+1) x ≤ shortcut (orbit shortcut (n+1) x) at next
      rw [shortcut,ite_eq_left even] at next
      have hp := shortcut_positive px (n+1)
      omega
    have same := rep n lt
    simp [itinerary,before,after] at same

theorem Marked.cut_min (c : Marked l j x t) (px : 0 < x)
    (le : s ≤ t) (low : ∀ h ≤ t, orbit shortcut s x ≤ orbit shortcut h x) :
    ∃ i k, i+k ≤ j+loss l ∧ Marked l i x s ∧
      Marked l k (orbit shortcut s x) (t-s) := by
  induction c generalizing s with
  | nil =>
    rw [Nat.eq_zero_of_le_zero le]
    exact ⟨0,0,by omega,.nil _,.nil _⟩
  | @step x a b j e tail ih =>
    rcases Nat.eq_zero_or_pos s with rfl|pos
    · exact ⟨0,tag x a+j,by omega,.nil _,.step e tail⟩
    rcases lt_or_ge s a with lt|ge
    · have u := interior_loss px e pos lt low
      have front : Piece l x s := e.fragment (a:=0) pos (by omega)
      have rest := e.fragment (a:=s) (b:=a-s) (by omega) (by omega)
      have last : Marked l j (orbit shortcut (a-s) (orbit shortcut s x)) b := by
        rw [← shortcut_orbit_add,Nat.add_sub_of_le lt.le]
        exact tail
      have tags : tag x s + tag (orbit shortcut s x) (a-s) ≤ tag x a + 1 := by
        have z := oddSteps_add s (a-s) x
        rw [Nat.add_sub_of_le lt.le] at z
        unfold tag
        split <;> split <;> split <;> omega
      rw [show a+b-s=a-s+b by omega]
      exact ⟨_,_,by omega,Marked.single front,.step rest last⟩
    · have low' : ∀ h ≤ b, orbit shortcut (s-a) (orbit shortcut a x) ≤
          orbit shortcut h (orbit shortcut a x) := by
        intro h hh
        rw [← shortcut_orbit_add,← shortcut_orbit_add,Nat.add_sub_of_le ge]
        exact low _ (by omega)
      obtain ⟨i,k,sum,first,last⟩ := ih (shortcut_positive px a) (by omega) low'
      rw [← shortcut_orbit_add,Nat.add_sub_of_le ge,show b-(s-a)=a+b-s by omega] at last
      have beginPart := Marked.step e first
      rw [Nat.add_sub_of_le ge] at beginPart
      exact ⟨_,_,by omega,beginPart,last⟩

private theorem height_close {y : ℕ} (le : x ≤ 2*y) (l : ℕ) :
    height l x ≤ height l y + log 2 := by
  have f : (x:ℝ)+1 ≤ 2*((y:ℝ)+1) := by
    exact_mod_cast (show x+1 ≤ 2*(y+1) by omega)
  have g := log_le_log (by positivity) f
  rw [log_mul (by positivity) (by positivity)] at g
  unfold height
  linarith only [g]

theorem Marked.arcs (c : Marked l j x t) (px : 0 < x)
    (le : s ≤ t) (low : ∀ h ≤ t, orbit shortcut s x ≤ orbit shortcut h x)
    (close : x ≤ 2*orbit shortcut t x) (av : ¬Short l x t) :
    (log 3-log 2)*(oddSteps t x:ℝ) ≤
      (alpha^(j+loss l)-1)*(height l (orbit shortcut s x) + log 2) := by
  obtain ⟨i,k,total,first,last⟩ := c.cut_min px le low
  have no₂ : ¬Short l (orbit shortcut s x) (t-s) := by
    intro h
    have h' := h.prepend
    rw [Nat.add_sub_of_le le] at h'
    exact av h'
  have cost₁ := first.cost (fun h => av (h.extend le))
  have cost₂ := last.cost no₂
  have growth := last.growth no₂
  rw [← shortcut_orbit_add,Nat.add_sub_of_le le] at growth
  have size : height l x ≤ alpha^k * height l (orbit shortcut s x) + log 2 :=
    (height_close close l).trans (by linarith only [growth])
  have scale := mul_le_mul_of_nonneg_left size (sub_nonneg.mpr (one_le_pow₀ alpha_one (n:=i)))
  have order := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ alpha_one
    (Nat.le_add_right i k)) log_two_pos.le
  have add := oddSteps_add s (t-s) x
  rw [Nat.add_sub_of_le le] at add
  rw [add,Nat.cast_add]
  refine le_trans (b := (alpha^(i+k)-1)*(height l (orbit shortcut s x) + log 2)) ?_ ?_
  · rw [pow_add] at order ⊢
    linarith only [cost₁,cost₂,scale,order]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_le_pow_right₀ alpha_one total) _)
    (add_nonneg (height_nonneg _ _) log_two_pos.le)

end
end ConjectureLab.Collatz.PieceScale

/-!
## The explicit scale inequality

The expression is in natural logarithms throughout. Dividing both
sides by log 2 gives the bound in bits.
-/

namespace ConjectureLab.Collatz.PieceScale

open Real Sparse Bernstein PeriodicJumps Finset

noncomputable section

variable {x l p t j s r : ℕ}

theorem many_odd (len : t+r=p) (close : 2^r*x < 2*orbit shortcut t x) :
    p ≤ 2*oddSteps t x := by
  by_contra! big
  have g := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2*oddSteps t x+1 ≤ p by omega)
  have b := Nat.mul_le_mul_right x g
  rw [pow_succ,pow_mul,←len,pow_add] at b
  change 4^oddSteps t x * 2 * x ≤ 2^t*2^r*x at b
  have c := Nat.mul_lt_mul_of_pos_left close (Nat.two_pow_pos t)
  nlinarith only [b,c,CycleRows.slope_cap t x]

theorem low_height (l : ℕ) (pp : 0 < p) (low : x < 16*p^16) :
    height l x + log 2 ≤ 16*log p + (l:ℝ)*log 3 + 5*log 2 := by
  have z : (x:ℝ)+1 ≤ 2^4*(p:ℝ)^16 := by
    rw [show (2:ℝ)^4 = 16 by norm_num]
    exact_mod_cast (show x+1 ≤ 16*p^16 from low)
  have f := log_le_log (by positivity) z
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at f
  push_cast at f
  unfold height
  linarith only [f]

def allowance (l j p : ℕ) : ℝ :=
  2*(alpha^(j+loss l)-1)*(16*log p + (l:ℝ)*log 3 + 5*log 2)

theorem Marked.explicit (c : Marked l j x t) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (close : 2^r*x < 2*orbit shortcut t x)
    (low : ∃ i < t, orbit shortcut i x < 16*p^16) (av : ¬Short l x t) :
    (log 3-log 2)*p ≤ allowance l j p := by
  obtain ⟨i,it,h⟩ := low
  obtain ⟨s,mem,minimal⟩ := (range (t+1)).exists_min_image (fun w => orbit shortcut w x)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have le : s ≤ t := Nat.le_of_lt_succ (mem_range.mp mem)
  have small := (minimal i (mem_range.mpr (by omega))).trans_lt h
  have near := ((Nat.le_mul_of_pos_left x (Nat.two_pow_pos r)).trans_lt close).le
  have cost := c.arcs px le (fun i hi => minimal i (mem_range.mpr (by omega))) near av
  have den := mul_le_mul_of_nonneg_left (low_height l pp small)
    (sub_nonneg.mpr (one_le_pow₀ alpha_one (n:=j+loss l)))
  have cnt := mul_le_mul_of_nonneg_left
    (show (p:ℝ) ≤ 2*(oddSteps t x:ℝ) by exact_mod_cast many_odd len close) log_increase.le
  unfold allowance
  linarith only [cost,den,cnt]

end
end ConjectureLab.Collatz.PieceScale

/-!
## From failure of separation to an integer inequality

The estimates 3/2 ≤ alpha ≤ 8/5 allow a criterion that involves
only natural powers and the binary digit count of p.
-/

namespace ConjectureLab.Collatz.PieceScale

open Real Sparse PeriodicJumps

noncomputable section

variable {x l p t j r : ℕ}

theorem Marked.critical (c : Marked l j x t) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (av : ¬Short l x t)
    (bad : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    (log 3-log 2)*p ≤ allowance l j p := by
  rcases lt_or_gt_of_ne (Markers.powers_ne pp (oddSteps t x)) with lo|hi
  · have near : 32*p^15*(2^r*x) ≤ 32*p^15*orbit shortcut t x + 2^r*x :=
      le_of_not_gt (fun z => bad (Or.inl ⟨lo,z⟩))
    have close : 2^r*x < 2*orbit shortcut t x := by
      by_contra! b
      have u := Nat.mul_le_mul_left (16*p^15) b
      have a := Nat.le_mul_of_pos_left (2^r*x) (Nat.pow_pos pp : 0 < p^15)
      have z : 0 < 2^r*x := by positivity
      nlinarith only [near,u,a,z]
    exact c.explicit px pp len close (small_of_close px pp len lo near) av
  exact (bad (Or.inr ⟨hi,increasing_separated px pp len hi⟩)).elim

def bits (l p : ℕ) := 16*(Nat.log 2 p+1) + 2*l + 5

private theorem alpha_upper : 5*alpha ≤ 8 := by
  have z := log_le_log (by positivity) (by norm_num : (3:ℝ)^5 ≤ 2^8)
  rw [log_pow,log_pow] at z
  push_cast at z
  rw [alpha,← mul_div_assoc]
  exact (div_le_iff₀ log_two_pos).mpr z

private theorem log_lower : log 2 ≤ 2*(log 3-log 2) := by
  have z := log_le_log (by positivity) (by norm_num : (2:ℝ)^3 ≤ 3^2)
  rw [log_pow,log_pow] at z
  push_cast at z
  linarith only [z]

private theorem bit_cap (pp : 0 < p) (l : ℕ) :
    16*log p + (l:ℝ)*log 3 + 5*log 2 ≤ (bits l p:ℝ)*log 2 := by
  have q : (p:ℝ) ≤ 2^(Nat.log 2 p+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  have a := log_le_log (by positivity) q
  have b := log_le_log (by norm_num) (by norm_num : (3:ℝ) ≤ 2^2)
  rw [log_pow] at a b
  unfold bits
  push_cast at a b ⊢
  linarith only [a,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) l)]

theorem integer_bound (pp : 0 < p)
    (h : (log 3-log 2)*p ≤ allowance l j p) :
    5^(j+loss l)*p ≤ 4*8^(j+loss l)*bits l p := by
  let n := j+loss l
  have upper : allowance l j p ≤ 2*alpha^n*((bits l p:ℝ)*log 2) := by
    unfold allowance
    have a : 0 ≤ alpha^n-1 := sub_nonneg.mpr (one_le_pow₀ alpha_one)
    exact (mul_le_mul_of_nonneg_left (bit_cap pp l)
      (mul_nonneg (by norm_num) a)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1)) (by norm_num))
      (mul_nonneg (Nat.cast_nonneg _) log_two_pos.le))
  have bound : (p:ℝ) ≤ 4*alpha^n*(bits l p:ℝ) := by
    apply le_of_mul_le_mul_right _ log_two_pos
    linarith only [h.trans upper,mul_le_mul_of_nonneg_right log_lower
      (Nat.cast_nonneg (α:=ℝ) p)]
  have cap := pow_le_pow_left₀ (mul_nonneg (by norm_num)
    (zero_le_one.trans alpha_one)) alpha_upper n
  have conclusion : (5:ℝ)^n*p ≤ 4*8^n*(bits l p:ℝ) := by
    calc
      _ ≤ 5^n*(4*alpha^n*(bits l p:ℝ)) := mul_le_mul_of_nonneg_left bound (by positivity)
      _ = 4*(5*alpha)^n*(bits l p:ℝ) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left cap (by norm_num)) (Nat.cast_nonneg _)
  exact_mod_cast conclusion

theorem Marked.integer_separation (c : Marked l j x t)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p) (av : ¬Short l x t)
    (few : 4*8^(j+loss l)*bits l p < 5^(j+loss l)*p) :
    Separated p r x (orbit shortcut t x) (oddSteps t x) := by
  by_contra bad
  exact few.not_ge (integer_bound pp (c.critical px pp len av bad))

theorem Marked.large_separation (c : Marked l j x t)
    (large : 2*3^l < x) (pp : 0 < p) (len : t+r=p)
    (few : 4*8^(j+loss l)*bits l p < 5^(j+loss l)*p) :
    Separated p r x (orbit shortcut t x) (oddSteps t x) := by
  by_cases h : Short l x t
  · exact h.separated large pp len
  exact c.integer_separation (by omega) pp len h few

end
end ConjectureLab.Collatz.PieceScale

/-!
## Exact-power covers and the exceptional case

The integer test accepts an upper bound on the number of pieces.
At a long time a violation of separation by relative closeness
forces a period at the start, including for small initial inputs.
-/

namespace ConjectureLab.Collatz.PieceScale

open Sparse PeriodicJumps

variable {x l p t j k r a b : ℕ}

theorem fewer (le : a ≤ b) (few : 4*8^b*bits l p < 5^b*p) :
    4*8^a*bits l p < 5^a*p := by
  induction le with
  | refl => exact few
  | @step n _ ih =>
    apply ih
    rw [pow_succ,pow_succ] at few
    nlinarith only [few, Nat.zero_le (8^n*bits l p)]

theorem cover_separation (c : Cover l k x t) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (ok : ¬Short l x t ∨ 2*3^l < x)
    (few : 4*8^(k+loss l)*bits l p < 5^(k+loss l)*p) :
    Separated p r x (orbit shortcut t x) (oddSteps t x) := by
  obtain ⟨j,le,h⟩ := count_pieces c
  have g := fewer (Nat.add_le_add_right le (loss l)) few
  rcases ok with av|large
  · exact h.integer_separation px pp len av g
  exact h.large_separation large pp len g

theorem blocks_separation (e : Blocks l k x t) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (ok : ¬Short l x t ∨ 2*3^l < x)
    (few : 4*8^(k+loss l)*bits l p < 5^(k+loss l)*p) :
    Separated p r x (orbit shortcut t x) (oddSteps t x) :=
  cover_separation (cover_of_blocks e) px pp len ok few

theorem Marked.near_period (c : Marked l j x t)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (few : 4*8^(j+loss l)*bits l p < 5^(j+loss l)*p)
    (long : 2*3^l < 32*p^15) (near : DyadicNear p r x (orbit shortcut t x)) :
    orbit shortcut t x = 2^r*x ∧ ∃ q, 0 < q ∧ q ≤ l ∧ orbit shortcut q x = x := by
  have h : Short l x t := by
    by_contra av
    rcases c.integer_separation px pp len av few with b|b
    · exact b.2.not_ge near.1
    exact b.2.not_ge near.2
  have one : 1 ≤ p^15 := Nat.pow_pos pp
  have close : 2^r*x ≤ 2*orbit shortcut t x := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*p^15 by positivity)
    nlinarith only [near.1, Nat.mul_le_mul_right (2^r*x) one,
      Nat.zero_le (p^15*(2^r*x))]
  have small := (close.trans (Nat.mul_le_mul_left 2 (h.endpoint_bound px))).trans_lt long
  have eq : orbit shortcut t x = 2^r*x := by
    rcases lt_trichotomy (orbit shortcut t x) (2^r*x) with lt|eq|gt
    · nlinarith only [near.1,small,Nat.mul_le_mul_left (32*p^15) (Nat.succ_le_of_lt lt)]
    · exact eq
    nlinarith only [near.2,small,Nat.mul_le_mul_left (32*p^15) (Nat.succ_le_of_lt gt)]
  obtain ⟨q,pq,ql,back⟩ := h.tail_period
  rw [eq] at back
  refine ⟨eq,q,pq,ql,?_⟩
  rw [← orbit_shortcut_prepend_twos r q x, add_comm r q, shortcut_orbit_add,back]
  exact orbit_shortcut_prepend_twos r 0 x

theorem blocks_near_period (e : Blocks l k x t)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (few : 4*8^(k+loss l)*bits l p < 5^(k+loss l)*p)
    (long : 2*3^l < 32*p^15) (near : DyadicNear p r x (orbit shortcut t x)) :
    orbit shortcut t x = 2^r*x ∧ ∃ q, 0 < q ∧ q ≤ l ∧ orbit shortcut q x = x := by
  obtain ⟨j,le,h⟩ := count_pieces (cover_of_blocks e)
  exact h.near_period px pp len (fewer (Nat.add_le_add_right le _) few) long near

end ConjectureLab.Collatz.PieceScale
