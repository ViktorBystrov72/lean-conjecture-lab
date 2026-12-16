module

public import ConjectureLab.CollatzSparseLiftConcentration
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The largest excess under a first-run cutoff

At the maximum permitted by the cutoff only the final first
length and a single intervening even step are possible.
One congruence in the width is necessary and sufficient.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

def scale (A : ℕ) := Nat.log 2 (3^A)

theorem scale_bounds (ap : 0 < a) :
    a ≤ scale a ∧ scale a < 2*a ∧ 2^scale a < 3^a ∧ 3^a < 2^(scale a+1) := by
  have lo := Nat.pow_log_le_self 2 (show 3^a ≠ 0 by positivity)
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3^a)
  refine ⟨Nat.le_log_of_pow_le (by decide) (Nat.pow_le_pow_left (by decide) _),?_,?_,hi⟩
  · apply Nat.log_lt_of_lt_pow (by positivity)
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by decide) ap.ne'
  apply lt_of_le_of_ne lo
  intro eq
  have dv : 3 ∣ 2^Nat.log 2 (3^a) := by rw [eq]; exact dvd_pow_self 3 ap.ne'
  have := Nat.prime_three.dvd_of_dvd_pow dv
  omega

theorem partial_gap (e : Excess n k x a c) (le : w ≤ c) (room : a+w ≤ n) :
    2^(k+1+w) ≤ 3^a := by
  obtain ⟨b,long,dv⟩ := e.long
  let y := orbit shortcut (a+c) x
  have l : 2^b ≤ y+1 := Nat.le_of_dvd (Nat.succ_pos _) dv
  have h : 2^n*2^(k+1+w) ≤ 2^a*2^w*(y+1) := by
    rw [← pow_add]
    apply (Nat.pow_le_pow_right (by decide) (show n+(k+1+w) ≤ a+w+b by omega)).trans
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_left _ l
  have v := Nat.mul_le_mul_left (2^a)
    (Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < 2) le))
  have r := Nat.mul_le_mul_left (3^a) (show x+1 ≤ 2^n from e.size)
  have g : 2^a*2^w ≤ 2^n := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) room
  have f : 2^a*(2^c*y+1) = 3^a*(x+1) := e.run.formula
  by_contra! bad
  have big := Nat.mul_le_mul_left (2^n) (show 3^a+1 ≤ 2^(k+1+w) from bad)
  linarith only [h,v,r,g,f,big,Nat.two_pow_pos a]

theorem pairs_empty {A : ℕ} (ap : 0 < A) (room : A < n) :
    pairs n (scale A-1) A = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨a,le,c,e⟩ := mem_pairs.mp hx
  obtain ⟨lo,_,_,hi⟩ := scale_bounds ap
  have cap := (partial_gap e e.zeros (by omega)).trans
    (Nat.pow_le_pow_right (by decide) le)
  rw [show scale A-1+1+1=scale A+1 by omega] at cap
  exact hi.not_ge cap

theorem peak_indices {A : ℕ} (ap : 2 ≤ A) (room : A+2 ≤ n) (cut : a ≤ A)
    (e : Excess n (scale A-2) x a c) : a=A ∧ c=1 := by
  obtain ⟨lo,_,_,hi⟩ := scale_bounds (show 0 < A by omega)
  have v := partial_gap e e.zeros (by omega)
  rw [show scale A-2+1+1=scale A by omega] at v
  have cp := e.zeros
  constructor
  · by_contra! dif
    have w := Nat.pow_le_pow_right (by decide : 0 < 3) (show a+1 ≤ A by omega)
    rw [pow_succ] at w hi
    omega
  by_contra! dif
  have z := (partial_gap e (show 2 ≤ c by omega) (by omega)).trans
    (Nat.pow_le_pow_right (by decide) cut)
  rw [show scale A-2+1+2=scale A+1 by omega] at z
  exact hi.not_ge z

theorem peak_equation {A : ℕ} (ap : 2 ≤ A) (room : A+2 ≤ n) :
    (pairs n (scale A-2) A).Nonempty ↔ 2^(n+scale A) ≡ 2^A [MOD 3^A] := by
  obtain ⟨lo,_,small,hi⟩ := scale_bounds (show 0 < A by omega)
  have e : scale A-2+1+1=scale A := by omega
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,le,c,p⟩ := mem_pairs.mp hx
    obtain ⟨rfl,rfl⟩ := peak_indices ap room le p
    obtain ⟨u,pos,leu,q⟩ := raw_digit p (by omega)
    rw [e] at leu q
    rw [pow_succ] at hi
    have l := Nat.lt_of_mul_lt_mul_left (leu.trans_lt hi)
    rw [show u=1 by omega,mul_one,pow_one,show 2-1=1 by decide,mul_one] at q
    exact q
  intro p
  obtain ⟨x,hx⟩ := realize_digit (k:=scale A-2) (a:=A) (c:=1) (n:=n) (u:=1)
    (by omega) (by decide) (by omega) (by decide) (by rw [e,mul_one]; exact small.le)
    (by rw [e,mul_one,pow_one,show 2-1=1 by decide,mul_one]; exact p)
  exact ⟨x,mem_pairs.mpr ⟨A,le_rfl,1,hx⟩⟩

theorem peak_iff {A : ℕ} (ap : 2 ≤ A) (room : A+2 ≤ n) :
    (pairs n (scale A-2) A).Nonempty ↔ Frontier.period (A-1) ∣ n+scale A-A := by
  rw [peak_equation ap room]
  have l : 0 < A := by omega
  have eq : 2^(n+scale A) ≡ 2^A [MOD 3^A] ↔
      2^(n+scale A)*1 ≡ 2^A*1 [MOD 3^(A-1+1)] := by rw [Nat.sub_add_cancel l,mul_one,mul_one]
  rw [eq,Coalescence.phase_eq (by decide : ¬3 ∣ 1)]
  have add : A+(n+scale A-A)=n+scale A := by omega
  exact ⟨fun p => Nat.add_modEq_left_iff.mp (by rwa [add]),
    fun d => add ▸ Nat.add_modEq_left_iff.mpr d⟩

def firstPeak (a : ℕ) := Frontier.period (a-1)+a-scale a

theorem peak_room (ap : 2 ≤ a) : a+2 ≤ firstPeak a ∧ firstPeak a < 3^a := by
  have lp : 2*a+1 ≤ Frontier.period (a-1) := by
    induction a,ap using Nat.le_induction with
    | base => unfold Frontier.period; norm_num
    | succ a ha ih =>
      unfold Frontier.period at ih ⊢
      rw [Nat.add_sub_cancel,show a=a-1+1 by omega]
      rw [pow_succ]
      omega
  obtain ⟨lo,hi,_,_⟩ := scale_bounds (show 0 < a by omega)
  have small : Frontier.period (a-1) < 3^a := by
    unfold Frontier.period
    nth_rw 2 [show a=a-1+1 by omega]
    rw [pow_succ']
    have : 0 < (3:ℕ)^(a-1) := by positivity
    omega
  unfold firstPeak
  omega

theorem earliest {A : ℕ} (ap : 2 ≤ A) (room : A+2 ≤ n)
    (hit : (pairs n (scale A-2) A).Nonempty) : firstPeak A ≤ n := by
  have v := Nat.le_of_dvd (show 0 < n+scale A-A by omega) ((peak_iff ap room).mp hit)
  unfold firstPeak
  omega

theorem firstPeak_good (ap : 2 ≤ a) : Good (firstPeak a) (scale a-2) a := by
  obtain ⟨lo,_,small,hi⟩ := scale_bounds (show 0 < a by omega)
  have room := (peak_room ap).1
  have sum : firstPeak a+(scale a-2)+2=a+Frontier.period (a-1) := by
    unfold firstPeak at room ⊢
    omega
  refine ⟨1,by decide,?_,?_,?_,?_⟩
  · rwa [mul_one,show scale a-2+3=scale a+1 by omega]
  · rwa [mul_one,show scale a-2+2=scale a by omega]
  · rw [sum,mul_one,pow_add 2 a]
    have eq := (Frontier.power_returns (a-1)).mul_left (2^a)
    rw [Nat.sub_add_cancel (show 0 < a by omega),mul_one] at eq
    exact eq
  rw [sum,mul_one,pow_add 2 a]
  intro bad
  have r : 2^a*2^Frontier.period (a-1) ≡ 2^a*1 [MOD 3^(a+1)] := by rwa [mul_one]
  have dv := Frontier.period_dvd (r.cancel_left_of_coprime (Routing.pow32 _ _))
  have l := Nat.le_of_dvd (Frontier.period_pos _) dv
  unfold Frontier.period at l
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 3) (show a-1<a by omega)
  omega

theorem infinitely_often (N : ℕ) :
    ∃ n ≥ N, n+Nat.log 2 n ≤ best 1 n+1 := by
  let a := N+2
  have ap : 2 ≤ a := by unfold a; omega
  obtain ⟨room,small⟩ := peak_room ap
  have half : 2*1 ≤ 2^firstPeak a := by
    rw [mul_one]
    exact Nat.one_lt_pow (by omega) (by decide)
  have h := (firstPeak_good ap).best room (by decide : 0<1) half
  have l : Nat.log 2 (firstPeak a) ≤ scale a := Nat.log_mono_right small.le
  exact ⟨firstPeak a,by unfold a at room ⊢; omega,by omega⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
