module

public import ConjectureLab.CollatzSparseHeight
public import ConjectureLab.CollatzABCValleys
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Runs of ones followed by runs of zeros

The number of pairs is one plus the number of internal even-to-odd
edges for a nonempty input word. The last edge leading to the endpoint
is excluded. In particular the number of pairs is exactly the number
of nonempty runs of ones when the source is odd.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open HeightIncrements

noncomputable section

variable {x y a b d t s i j k : ℕ}

def runs (x t : ℕ) : ℕ :=
  if t = 0 then 0 else ABC.valleys (t-1) x + if x%2 = 0 then 0 else 1

def count (x t : ℕ) : ℕ :=
  if t = 0 then 0 else ABC.valleys (t-1) x + 1

theorem count_le (x t : ℕ) : count x t ≤ runs x t + 1 := by
  unfold count runs
  split_ifs <;> omega

theorem count_odd (o : x%2 ≠ 0) (t : ℕ) : count x t = runs x t := by
  simp [count,runs,o]

theorem count_next (x t : ℕ) : count x (t+2) = count x (t+1) +
    if orbit shortcut t x % 2 = 0 ∧ orbit shortcut (t+1) x % 2 ≠ 0 then 1 else 0 := by
  simp only [count,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
    show t+2-1=t+1 by omega,ABC.valleys_add t 1,ABC.valleys,shortcut_orbit_add]
  simp only [orbit,zero_add]
  rw [add_right_comm]
  congr 1

/-- A run of b ones followed by a run of a zeros. -/
inductive Piece (x : ℕ) : ℕ → ℕ → Prop
  | empty : Piece x 0 0
  | odd {b : ℕ} (front : Piece x b 0) (o : orbit shortcut b x % 2 ≠ 0) :
      Piece x (b+1) 0
  | even {a b : ℕ} (front : Piece x b a) (e : orbit shortcut (b+a) x % 2 = 0) :
      Piece x b (a+1)

namespace Piece

theorem odds (f : Piece x b a) : oddSteps (b+a) x = b := by
  induction f with
  | empty => rfl
  | odd _ o ih =>
    rw [Nat.add_zero,oddSteps_add]
    simp [oddSteps,o] at ih ⊢
    exact ih
  | even _ e ih =>
    rw [← Nat.add_assoc,oddSteps_add,ih]
    simp [oddSteps,e]

theorem formula (f : Piece x b a) :
    2^b*(2^a*orbit shortcut (b+a) x+1) = 3^b*(x+1) := by
  induction f with
  | empty => simp [orbit]
  | @odd b _ o ih =>
    have h : 2*(shortcut (orbit shortcut b x)+1) = 3*(orbit shortcut b x+1) := by
      rw [shortcut,ite_eq_right o]
      omega
    simp only [Nat.add_zero,pow_zero,one_mul] at ih ⊢
    rw [shortcut_orbit_add,pow_succ,pow_succ',mul_assoc]
    change 2^b*(2*(shortcut (orbit shortcut b x)+1)) = _
    rw [h,mul_left_comm,ih,mul_assoc]
  | @even a b _ e ih =>
    have h : 2*shortcut (orbit shortcut (b+a) x) = orbit shortcut (b+a) x := by
      rw [shortcut,ite_eq_left e]
      omega
    rw [← Nat.add_assoc,shortcut_orbit_add,pow_succ, mul_assoc (2^a)]
    change 2^b*(2^a*(2*shortcut (orbit shortcut (b+a) x))+1) = _
    rwa [h]

theorem divides (f : Piece x b a) : 2^b ∣ x+1 :=
  (((show Nat.Coprime 2 3 by decide).pow_left b).pow_right b).dvd_of_dvd_mul_left
    ⟨_,f.formula.symm⟩

theorem endpoints (f : Piece x b a) (hi : i ≤ b+a) :
    x ≤ orbit shortcut i x ∨
      (0 < a ∧ orbit shortcut (b+a) x ≤ orbit shortcut i x) := by
  induction f generalizing i with
  | empty =>
    obtain rfl : i=0 := by omega
    exact Or.inl le_rfl
  | @odd b _ o ih =>
    left
    have h (j : ℕ) (le : j ≤ b) : x ≤ orbit shortcut j x :=
      (ih le).resolve_right (fun a => (lt_irrefl 0) a.1)
    rcases le_or_gt i b with le|gt
    · exact h i le
    have u := h b le_rfl
    rw [show i=b+1 by omega,shortcut_orbit_add]
    change x ≤ shortcut (orbit shortcut b x)
    rw [shortcut,ite_eq_right o]
    omega
  | @even a b _ e ih =>
    rcases le_or_gt i (b+a) with le|gt
    · rcases ih le with lo|⟨_,lo⟩
      · exact Or.inl lo
      right
      refine ⟨Nat.succ_pos _,?_⟩
      rw [← add_assoc,shortcut_orbit_add]
      change shortcut (orbit shortcut (b+a) x) ≤ _
      rw [shortcut,ite_eq_left e]
      omega
    exact Or.inr ⟨Nat.succ_pos _,by rw [show i=b+(a+1) by omega]⟩

theorem gain (f : Piece x b a) (px : 0 < x) (s : ℕ) :
    V 0 (s+(b+a)) (orbit shortcut (b+a) x) ≤ (7/4)*V 0 s x := by
  have ub : (b:ℝ) ≤ h x := by
    simpa using length_cost (l:=0) (x:=x) (t:=b)
      (by simpa using Nat.le_of_dvd (Nat.succ_pos _) f.divides)
  have h := h_counts px (b+a)
  rw [f.odds,Nat.cast_add] at h
  unfold V
  push_cast
  linarith only [h,ub,Nat.cast_nonneg (α:=ℝ) s,
    mul_le_mul_of_nonneg_right gamma_upper.le (Nat.cast_nonneg (α:=ℝ) b),
    mul_le_mul_of_nonneg_right gamma_lower.le (Nat.cast_nonneg (α:=ℝ) a),
    Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b]

end Piece

/-- The parameter d records the number of final zeros. Every
non-final pair has a positive number of zeros. -/
inductive Path : ℕ → ℕ → ℕ → ℕ → Prop
  | nil (d x : ℕ) : Path 0 d x 0
  | step {k d x t b a : ℕ} (front : Path k d x t) (link : 0 < k → 0 < d)
      (f : Piece (orbit shortcut t x) b a) : Path (k+1) a x (t+(b+a))

namespace Path

theorem append_even (f : Path (k+1) d x t) (e : orbit shortcut t x % 2 = 0) :
    Path (k+1) (d+1) x (t+1) := by
  cases f with
  | @step _ _ _ _ _ _ front link w =>
    rw [shortcut_orbit_add] at e
    exact .step front link (.even w e)

theorem append_odd (f : Path (k+1) 0 x t) (o : orbit shortcut t x % 2 ≠ 0) :
    Path (k+1) 0 x (t+1) := by
  cases f with
  | @step _ _ _ _ _ _ front link w =>
    rw [shortcut_orbit_add,Nat.add_zero] at o
    have z := step front link (.odd w o)
    exact z

theorem nonempty (x t : ℕ) :
    ∃ d, Path (count x (t+1)) d x (t+1) ∧
      (0 < d ↔ orbit shortcut t x % 2 = 0) := by
  induction t with
  | zero =>
    have h : count x 1 = 1 := by simp [count,ABC.valleys]
    rw [h]
    by_cases e : x%2 = 0
    · exact ⟨1,.step (.nil 0 x) (by omega) (.even .empty e),by simp [orbit,e]⟩
    exact ⟨0,.step (.nil 0 x) (by omega) (.odd .empty e),by simp [orbit,e]⟩
  | succ t ih =>
    obtain ⟨d,front,last⟩ := ih
    rw [count_next]
    have cnt : count x (t+1) = ABC.valleys t x + 1 := by simp [count]
    rw [cnt] at front ⊢
    by_cases e : orbit shortcut (t+1) x % 2 = 0
    · rw [ite_eq_right (by simp [e]),Nat.add_zero]
      exact ⟨d+1,front.append_even e,by simp [e]⟩
    by_cases prev : orbit shortcut t x % 2 = 0
    · rw [ite_eq_left ⟨prev,e⟩]
      exact ⟨0,.step front (fun _ => last.mpr prev) (.odd .empty e),by simp [e]⟩
    rw [ite_eq_right (fun a => prev a.1),Nat.add_zero]
    have z : d=0 := by omega
    subst d
    exact ⟨0,front.append_odd e,by simp [e]⟩

theorem of_word (x t : ℕ) : ∃ d, Path (count x t) d x t := by
  cases t with
  | zero => exact ⟨0,.nil 0 x⟩
  | succ t =>
    obtain ⟨d,h,_⟩ := nonempty x t
    exact ⟨d,h⟩

theorem split (f : Path (i+j) d x t) :
    ∃ u v a, t=u+v ∧ Path i a x u ∧ Path j d (orbit shortcut u x) v := by
  induction j generalizing d t with
  | zero => exact ⟨t,0,d,rfl,f,.nil _ _⟩
  | succ j ih =>
    cases f with
    | @step _ g _ t b _ front link w =>
      obtain ⟨u,v,c,rfl,lo,hi⟩ := ih front
      rw [shortcut_orbit_add] at w
      have endPath := step hi (fun h => link (h.trans_le (Nat.le_add_left j i))) w
      exact ⟨u,v+(b+d),c,add_assoc _ _ _,lo,endPath⟩

theorem growth (f : Path k d x t) (px : 0 < x) (s : ℕ) :
    V 0 (s+t) (orbit shortcut t x) ≤ (2:ℝ)^k * V 0 s x := by
  induction f with
  | nil => simp [orbit]
  | @step k d x t b a front link w ih =>
    have h := w.gain (shortcut_positive px t) (s+t)
    have z := V_nonneg 0 (s+t) (orbit shortcut t x)
    rw [shortcut_orbit_add,← add_assoc,pow_succ']
    linarith only [h,z,ih px]

theorem many (f : Path k d x t) (px : 0 < x)
    (gain : (7/4)*h x < h (orbit shortcut t x) + (t:ℝ)/2048) : 2 ≤ k := by
  cases f with
  | nil =>
    simp only [orbit,Nat.cast_zero] at gain
    linarith only [gain,h_nonneg x]
  | @step k d x t b a front link w =>
    rcases Nat.eq_zero_or_pos k with rfl|pk
    · cases front
      simp only [Nat.zero_add] at gain
      have h := w.gain px 0
      simp only [V,Nat.zero_add,orbit,Nat.cast_zero,zero_div,add_zero] at h
      linarith only [gain,h]
    omega

theorem boundary (f : Path k d x t) (le : s ≤ t) :
    ∃ u ≤ t, orbit shortcut u x ≤ orbit shortcut s x ∧
      ∃ i j a, i+j=k ∧ Path i a x u ∧ Path j d (orbit shortcut u x) (t-u) := by
  induction f with
  | nil =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨0,le_rfl,le_rfl,0,0,0,rfl,.nil _ _,.nil _ _⟩
  | @step k d x t b a front link w ih =>
    rcases le_or_gt s t with st|ts
    · obtain ⟨u,ut,lo,i,j,c,eq,F,B⟩ := ih st
      refine ⟨u,by omega,lo,i,j+1,c,by omega,F,?_⟩
      rw [show t+(b+a)-u=t-u+(b+a) by omega]
      refine .step B (fun p => link (by omega)) ?_
      rwa [← shortcut_orbit_add,Nat.add_sub_of_le ut]
    have big := w.endpoints (i:=s-t) (by omega)
    rw [← shortcut_orbit_add,Nat.add_sub_of_le ts.le,← shortcut_orbit_add] at big
    rcases big with lo|⟨_,lo⟩
    · refine ⟨t,by omega,lo,k,1,d,rfl,front,?_⟩
      rw [Nat.add_sub_cancel_left]
      simpa only [Nat.zero_add,orbit] using
        (Path.step (.nil 0 (orbit shortcut t x)) (by omega) w)
    exact ⟨_,le_rfl,lo,k+1,0,a,rfl,.step front link w,by rw [Nat.sub_self]; exact .nil _ _⟩

end Path

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
