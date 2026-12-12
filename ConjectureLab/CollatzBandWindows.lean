module

public import ConjectureLab.CollatzPrefixBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzHighClocks

/-!
# A logarithmic clock count below odd height ratio nine

Split each dyadic shell of minima into r subintervals. Distinct
readings in the same subinterval would require an odd state above
the permitted band. At a high enough floor there is at most one
reading from all remaining shells combined.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Prefixes
open Finset

open Periods
variable {n p m M z q l L r a b h A : ℕ}

/-- For r positive the allowed ratio is 9r/(r+1). -/
def BandReading (a b r w : ℕ) : Prop :=
  ∃ n p m M, Lap n p ∧ 0 < m ∧ OddBand n p m M ∧
    (r+1)*M ≤ 9*r*m ∧ w = a*p+b*oddSteps p n

private theorem all_high (lap : Lap n p) (band : OddBand n p m M) :
    ∀ x ∈ vertices n p, m ≤ x := by
  obtain ⟨y, hy, lo⟩ := exists_min_image (vertices n p) id ⟨n,lap.start⟩
  have small (x : ℕ) (hx : x ∈ vertices n p) : y ≤ x := lo x hx
  have odd : y % 2 = 1 := by
    have cmp := small _ (lap.after hy)
    have := lap.vertex_pos hy
    rw [shortcut] at cmp
    split at cmp <;> omega
  exact fun _ hx => (band y hy odd).1.trans (small _ hx)

private def shell (m : ℕ) := Nat.log 2 m
private def box (r m : ℕ) := r*m / 2^shell m

private theorem box_bounds (hr : 0 < r) (hm : 0 < m) :
    r ≤ box r m ∧ box r m < 2*r := by
  have low : 2^shell m ≤ m := Nat.pow_log_le_self _ hm.ne'
  have high : m < 2^(shell m+1) := Nat.lt_pow_succ_log_self (by decide) m
  rw [pow_succ'] at high
  refine ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr (Nat.mul_le_mul_left _ low),
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_⟩
  rw [Nat.mul_assoc, Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left high hr

private theorem cap (ratio : (r+1)*M ≤ 9*r*m) (hl : 0 < l)
    (same : shell m = shell l) (eq : box r m = box r l) :
    M ≤ 9*l := by
  have low : 2^shell l ≤ l := Nat.pow_log_le_self _ hl.ne'
  unfold box at eq
  rw [same] at eq
  have lt := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^shell l)).mp
    (show r*m / 2^shell l < r*l / 2^shell l + 1 by omega)
  rw [Nat.add_mul, one_mul] at lt
  have step : r*m ≤ (r+1)*l := by
    rw [Nat.add_mul, one_mul]
    exact lt.le.trans (Nat.add_le_add (Nat.div_mul_le_self _ _) low)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
  rw [Nat.mul_left_comm (r+1)]
  rw [Nat.mul_assoc] at ratio
  exact ratio.trans (Nat.mul_le_mul_left _ step)

private theorem common_box (c : Lap n p) (d : Lap z q)
    (left : OddBand n p m M) (right : OddBand z q l L)
    (hm : 0 < m) (hl : 0 < l) (rm : (r+1)*M ≤ 9*r*m) (rl : (r+1)*L ≤ 9*r*l)
    (same : shell m = shell l) (eq : box r m = box r l) :
    p = q ∧ oddSteps p n = oddSteps q z := by
  have one := cap rm hl same eq
  have two := cap rl hm same.symm eq.symm
  have three := cap rm hm rfl rfl
  have four := cap rl hl rfl rfl
  apply common_clocks (m := min m l) (M := max M L) c d
  · intro x hx odd
    have := left x hx odd
    omega
  · intro x hx odd
    have := right x hx odd
    omega
  · omega


private def key (r h m : ℕ) :=
  if shell m < cutoff h then shell m * r + (box r m - r) else cutoff h * r

private theorem low_key (hr : 0 < r) (hm : 0 < m) (lt : shell m < cutoff h) :
    key r h m < cutoff h * r := by
  obtain ⟨_,hi⟩ := box_bounds hr hm
  have extra := Nat.mul_le_mul_right r lt
  rw [Nat.succ_mul] at extra
  rw [key, ite_eq_left lt]
  omega

private theorem key_same (hr : 0 < r) (hm : 0 < m) (hl : 0 < l)
    (eq : key r h m = key r h l) :
    (shell m = shell l ∧ box r m = box r l) ∨
    (2^cutoff h ≤ m ∧ 2^cutoff h ≤ l) := by
  by_cases sm : shell m < cutoff h
  · have sl : shell l < cutoff h := by
      by_contra nsl
      have lt := low_key hr hm sm
      rw [eq, key, ite_eq_right nsl] at lt
      exact (lt_irrefl _ lt)
    rw [key, key, ite_eq_left sm, ite_eq_left sl] at eq
    obtain ⟨lm,um⟩ := box_bounds hr hm
    obtain ⟨ll,ul⟩ := box_bounds hr hl
    have same : shell m = shell l := by
      rcases lt_trichotomy (shell m) (shell l) with lt | e | gt
      · have extra := Nat.mul_le_mul_right r lt
        rw [Nat.succ_mul] at extra
        omega
      · exact e
      have extra := Nat.mul_le_mul_right r gt
      rw [Nat.succ_mul] at extra
      omega
    rw [same] at eq
    exact .inl ⟨same, by omega⟩
  have sl : ¬shell l < cutoff h := by
    intro lt
    have bound := low_key hr hl lt
    rw [← eq, key, ite_eq_right sm] at bound
    exact (lt_irrefl _ bound)
  exact .inr ⟨(Nat.le_log_iff_pow_le (by decide) hm.ne').mp (le_of_not_gt sm),
    (Nat.le_log_iff_pow_le (by decide) hl.ne').mp (le_of_not_gt sl)⟩

/-- Count distinct readings in every translate of a window of size
2^h, with r dyadic boxes per shell of minima. The last 1 counts all
possible readings from the unbounded tail together. -/
theorem band_window (hr : 0 < r) (pos : 0 < a+b) (s : Finset ℕ)
    (hits : ∀ i ∈ s, A ≤ i ∧ i < A + 2^h ∧ BandReading a b r i) :
    s.card ≤ cutoff h * r + 1 := by
  have witness (i : ℕ) : ∃ m : ℕ, i ∈ s → 0 < m ∧ ∃ n p M, Lap n p ∧
      OddBand n p m M ∧ (r+1)*M ≤ 9*r*m ∧ i = a*p+b*oddSteps p n := by
    by_cases mem : i ∈ s
    · obtain ⟨n,p,m,M,c,hm,band,ratio,eq⟩ := (hits i mem).2.2
      exact ⟨m, fun _ => ⟨hm,n,p,M,c,band,ratio,eq⟩⟩
    exact ⟨0,fun hi => (mem hi).elim⟩
  choose floor data using witness
  let f := fun i => key r h (floor i)
  have inside : Set.MapsTo f ↑s ↑(range (cutoff h*r+1)) := by
    intro i mem
    apply mem_range.mpr
    by_cases lt : shell (floor i) < cutoff h
    · exact (low_key hr (data i mem).1 lt).trans (Nat.lt_succ_self _)
    unfold f
    rw [key, ite_eq_right lt]
    omega
  have inj : Set.InjOn f ↑s := by
    intro i hi j hj eq
    obtain ⟨hm,n,p,M,c,left,rm,wi⟩ := data i hi
    obtain ⟨hl,z,q,L,d,right,rl,wj⟩ := data j hj
    rcases key_same hr hm hl (h := h) eq with same | high
    · obtain ⟨samep,sameu⟩ := common_box c d left right hm hl rm rl same.1 same.2
      rw [wi,wj,sameu,samep]
    obtain ⟨li,ui,_⟩ := hits i hi
    obtain ⟨lj,uj,_⟩ := hits j hj
    exact high_clocks pos c d (fun x hx => high.1.trans (all_high c left x hx))
      (fun x hx => high.2.trans (all_high d right x hx)) wi wj (by omega) (by omega)
  simpa only [card_range] using card_le_card_of_injOn f inside inj

end Prefixes
end ConjectureLab.Collatz
