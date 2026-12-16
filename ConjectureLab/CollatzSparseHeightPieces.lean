module

public import ConjectureLab.CollatzSparseHeightTranslations
public import ConjectureLab.CollatzPeriodicJumps
public import ConjectureLab.CollatzSparsePrediction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact shifts for periodic fragments and stretches of correct guesses

The first and last full copies, taken at different phases, give the
two affine shifts with the same denominator. A last incomplete copy
therefore costs no extra description length.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse

open Finset

variable {k l x t u r p i s j : ℕ}

theorem Translated.single (u : Translated l x t) : Description l 1 x t := by
  simpa only [zero_add] using (Description.step (Description.nil x) u)

theorem Translated.short (px : 0 < x) (le : t ≤ l) : Translated l x t := by
  have a := (Translated.zero px).append t
  rw [zero_add] at a
  exact a.weaken le

theorem Description.pad (e : Description l k x t) (px : 0 < x) (le : k ≤ j) :
    Description l j x t := by
  induction j, le using Nat.le_induction with
  | base => exact e
  | succ j _ ih =>
    exact .step ih ((Translated.zero (shortcut_positive px t)).weaken (Nat.zero_le _))

/-- A signed common denominator with two small unsigned intercepts. -/
theorem from_intercepts {a b : ℕ} {D : ℤ}
    (dn : D ≠ 0) (hi : D ≤ 3^p) (lo : -(2:ℤ)^p ≤ D)
    (aa : a ≤ 3^p) (bb : b+2^p ≤ 3^p)
    (nz : D*x+a ≠ 0)
    (eq : (2:ℤ)^t * (D*orbit shortcut t x+b) = 3^oddSteps t x * (D*x+a)) :
    Translated p x t := by
  have v : (↑(3^p:ℕ):ℤ) = (3:ℤ)^p := by push_cast; rfl
  have v2 : (↑(2^p:ℕ):ℤ) = (2:ℤ)^p := by push_cast; rfl
  have pd : 0 < D.natAbs := Int.natAbs_pos.mpr dn
  have pos₂ : 0 ≤ (2:ℤ)^p := by positivity
  have bd : D.natAbs ≤ 3^p := by omega
  rcases lt_or_gt_of_ne dn with neg|pos
  · have da : (D.natAbs:ℤ) = -D := by omega
    refine ⟨D.natAbs,pd,bd,-(a:ℤ),-(b:ℤ),?_,?_,?_,?_,?_⟩
    · rwa [Int.natAbs_neg,Int.natAbs_natCast]
    · omega
    · omega
    · rw [Nat.cast_mul,da,neg_mul,← neg_add]
      exact neg_ne_zero.mpr nz
    rw [Nat.cast_mul,Nat.cast_mul,da,neg_mul,neg_mul,← neg_add,← neg_add,
      mul_neg,mul_neg,eq]
  have da : (D.natAbs:ℤ) = D := by omega
  refine ⟨D.natAbs,pd,bd,a,b,by rwa [Int.natAbs_natCast],by omega,by omega,?_,?_⟩
  · rwa [Nat.cast_mul,da]
  rwa [Nat.cast_mul,Nat.cast_mul,da]

/-- The current copy at each end may be in a different phase. -/
theorem Repeats.phases (h : Repeats p x (s+p)) (pp : 0 < p)
    (mv : orbit shortcut p x ≠ x) : Translated p x (s+p) := by
  let z := orbit shortcut s x
  let y := orbit shortcut (s+p) x
  let w := orbit shortcut p x
  let D := (3:ℤ)^oddSteps p x-2^p
  obtain ⟨same,off⟩ := equal_coefficients (x:=x) (y:=w) (p:=s) (by
    intro i lt
    unfold w
    rw [shift_bit,add_comm p i]
    exact h i (by omega))
  have count : oddSteps (s+p) x = oddSteps s x + oddSteps p x := by
    rw [add_comm s p,oddSteps_add,← same,add_comm]
  have last : oddSteps p z = oddSteps p x := by
    unfold z
    rw [oddSteps_add] at count
    omega
  have diff : (2:ℤ)^s * ((y:ℤ)-z) = 3^oddSteps s x * ((w:ℤ)-x) := by
    have a := integer_evaluate x s
    have b := integer_evaluate w s
    rw [← same,← off] at b
    have id : orbit shortcut s w = y := by
      unfold w y
      rw [← shortcut_orbit_add,add_comm p s]
    rw [id] at b
    change (2:ℤ)^s * z = _ at a
    linear_combination b - a
  have first : D*x+intercept x p = (2:ℤ)^p*((w:ℤ)-x) := by
    unfold D w
    linear_combination -(integer_evaluate x p)
  have final : D*y+intercept z p = (3:ℤ)^oddSteps p x*((y:ℤ)-z) := by
    have a := integer_evaluate z p
    have id : orbit shortcut p z = y := by unfold z y; rw [shortcut_orbit_add]
    rw [last,id] at a
    unfold D
    linear_combination -a
  have nz : D*x+intercept x p ≠ 0 := by
    rw [first]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (by exact_mod_cast mv))
  have eq : (2:ℤ)^(s+p)*(D*y+intercept z p) =
      3^oddSteps (s+p) x*(D*x+intercept x p) := by
    rw [final,first,count,pow_add,pow_add]
    linear_combination (2:ℤ)^p*3^oddSteps p x*diff
  have hi : (3:ℤ)^oddSteps p x ≤ 3^p :=
    pow_le_pow_right₀ (by norm_num) (oddSteps_le _ _)
  exact from_intercepts (sub_ne_zero.mpr (by exact_mod_cast Markers.powers_ne pp (oddSteps p x)))
    (sub_le_self _ (by positivity) |>.trans hi)
    (by linarith only [show 0 ≤ (3:ℤ)^oddSteps p x by positivity])
    (intercept_le _ _) (intercept_cap _ _) nz eq

theorem Repeats.describe (h : Repeats p x t) (pp : 0 < p) (pl : p ≤ l) (px : 0 < x)
    (av : ¬Short l x t) : Translated p x t := by
  rcases le_total t p with le|le
  · exact Translated.short px le
  have mv : orbit shortcut p x ≠ x := fun f =>
    av ⟨0,p,pp,pl,by rwa [zero_add],by rw [zero_add]; exact f⟩
  obtain ⟨s,eq⟩ := Nat.exists_eq_add_of_le le
  rw [eq,add_comm] at h ⊢
  exact h.phases pp mv

theorem describe_periodic (h : PeriodicJumps.Cover l k x t) (px : 0 < x)
    (av : ¬Short l x t) : Description l k x t := by
  induction h with
  | nil => exact .nil _
  | @step k x a b piece tail ih =>
    obtain ⟨p,pp,pl,rep⟩ := piece.period
    have front := (rep.describe pp pl px
      (fun h => av (h.extend (Nat.le_add_right _ _)))).weaken pl
    have rest := ih (shortcut_positive px a) fun h => av h.prepend
    rw [add_comm k 1]
    exact front.single.join rest


/-- Cut just before the last error, so that the error itself is
included in the following segment. -/
theorem describe_cuts (bad : ℕ → Finset ℕ) (px : 0 < x)
    (index : ∀ u i, i ∈ bad u → i < u)
    (smaller : ∀ u i, i ∈ bad u → (bad i).card < (bad u).card)
    (part : ∀ s u, s ≤ u → u ≤ t → (∀ i ∈ bad u, i ≤ s) →
      Translated l (orbit shortcut s x) (u-s)) :
    Description l ((bad t).card+1) x t := by
  suffices h : ∀ u ≤ t, Description l ((bad u).card+1) x u from h t le_rfl
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro le
    by_cases any : (bad u).Nonempty
    · let s := (bad u).max' any
      have mem : s ∈ bad u := max'_mem _ any
      have su := index u s mem
      have a := ih s su (su.le.trans le)
      have b := part s u su.le le (fun _ m => le_max' _ _ m)
      have c := a.step b
      rw [Nat.add_sub_of_le su.le] at c
      exact c.pad px (Nat.succ_le_succ (smaller _ _ mem))
    have d := part 0 u (Nat.zero_le _) le (fun i mem => (any ⟨i,mem⟩).elim)
    rw [Nat.sub_zero] at d
    exact d.single.pad px (Nat.succ_pos _)

theorem lag_description (pl : 0 < l) (px : 0 < x) (av : ¬Short l x t) :
    Description l ((breaks l x t).card+1) x t := by
  refine describe_cuts (breaks l x) px (fun _ _ m => (breaks_mem.mp m).1)
    (fun _ _ m => before_break m) ?_
  intro s u su ut good
  have h : ¬Short l (orbit shortcut s x) (u-s) := by
    intro a
    have b := a.prepend
    rw [Nat.add_sub_of_le su] at b
    exact av (b.extend ut)
  exact (suffix_repeats su good).describe pl le_rfl (shortcut_positive px s) h

variable {Q : Type} [Fintype Q]

theorem Predictor.clean (P : Predictor Q) (b : Q) (hi : Fintype.card Q ≤ l)
    (px : 0 < x) (av : ¬Short l (orbit shortcut s x) u)
    (good : ∀ i ∈ P.errors b x (s+u), i < s) :
    Translated l (orbit shortcut s x) u := by
  obtain ⟨i,p,pp,ip,h⟩ := machine_repeat P.correct (P.state b x s) hi
  have ps := shortcut_positive px s
  rcases le_total u i with le|le
  · exact Translated.short ps (by omega)
  have rep : Repeats p (orbit shortcut i (orbit shortcut s x)) (u-i) := by
    intro j lj
    rw [shift_bit _ i j,shift_bit _ i (j+p),P.read b good (by omega),P.read b good (by omega),h j]
  have free : ¬Short l (orbit shortcut i (orbit shortcut s x)) (u-i) := by
    intro a
    have c := a.prepend
    rw [Nat.add_sub_of_le le] at c
    exact av c
  have a := (rep.describe pp (by omega : p ≤ l) (shortcut_positive ps i) free).prepend
  rw [Nat.add_sub_of_le le] at a
  exact a.weaken ip

theorem Predictor.describe (P : Predictor Q) (b : Q) (hi : Fintype.card Q ≤ l)
    (px : 0 < x) (av : ¬Short l x t) :
    Description (l+1) ((P.errors b x t).card+1) x t := by
  refine describe_cuts (P.errors b x) px (fun _ _ m => ((P.errors_mem b).mp m).1) ?_ ?_
  · intro u i mem
    have iu := ((P.errors_mem b).mp mem).1
    apply card_lt_card
    constructor
    · intro j mj
      obtain ⟨v,e⟩ := (P.errors_mem b).mp mj
      exact (P.errors_mem b).mpr ⟨v.trans iu,e⟩
    intro sub
    exact (lt_irrefl i) ((P.errors_mem b).mp (sub mem)).1
  intro s u su ut good
  rcases eq_or_lt_of_le su with rfl|lt
  · rw [Nat.sub_self]
    exact (Translated.zero (shortcut_positive px _)).weaken (Nat.zero_le _)
  have free : ¬Short l (orbit shortcut (s+1) x) (u-(s+1)) := by
    intro a
    have c := a.prepend
    rw [Nat.add_sub_of_le lt] at c
    exact av (c.extend ut)
  have a := P.clean b hi px free (by
    rw [Nat.add_sub_of_le lt]
    exact fun i mi => Nat.lt_succ_of_le (good i mi))
  rw [shortcut_orbit_add] at a
  have c := a.prepend (s:=1) (x:=orbit shortcut s x)
  rwa [add_comm 1 l,show 1+(u-(s+1))=u-s by omega] at c

end ConjectureLab.Collatz.Sparse
