module

public import ConjectureLab.CollatzSparseLiftCount
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Width classes for arbitrary intervening zero lengths

The quotient specifying the second odd run is small. On removing
the exact power of three dividing 2^c-1, it runs through an initial
interval of units, each with a single width class.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

/-- A pair with total strictly above the chosen threshold. -/
def Occurs (n k a c : ℕ) := ∃ x, Excess n k x a c

theorem raw_digit (e : Excess n k x a c) (room : a+c ≤ n) :
    ∃ u, 0 < u ∧ 2^(k+c+1)*u ≤ 3^a ∧
      2^(n+(k+c+1))*u ≡ 2^a*(2^c-1) [MOD 3^a] := by
  have p := Nat.two_pow_pos c
  have eq : 2^a*2^c = 2^a + 2^a*(2^c-1) := by
    rw [Nat.mul_sub_left_distrib,mul_one,Nat.add_sub_of_le
      (Nat.le_mul_of_pos_right _ p)]
  have r := e.raw
  rw [eq,add_left_comm (3^a*(x+1))] at r
  have dvd := Nat.add_modEq_left_iff.mp r
  obtain ⟨u,h⟩ := dvd
  rw [show n+k+1+c=n+(k+c+1) by omega] at h
  have hp : 0 < 3^a*(x+1) := by positivity
  have pu : 0 < u := by
    by_contra! low
    rw [Nat.eq_zero_of_le_zero low,mul_zero] at h
    omega
  refine ⟨u,pu,?_,?_⟩
  · have small : 2^a*(2^c-1) < 2^n := by
      apply (Nat.mul_lt_mul_of_pos_left (show 2^c-1 < 2^c by omega)
        (Nat.two_pow_pos a)).trans_le
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) room
    have hi := Nat.mul_le_mul_left (3^a) (show x+1 ≤ 2^n from e.size)
    rw [pow_add 2 n] at h
    by_contra! bad
    have lo := Nat.mul_le_mul_left (2^n) (show 3^a+1 ≤ 2^(k+c+1)*u from bad)
    linarith only [small,hi,h,lo]
  rw [← h]
  exact Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)

theorem realize_digit (ap : 0 < a) (cp : 0 < c) (room : a+c ≤ n) (pos : 0 < u)
    (small : 2^(k+c+1)*u ≤ 3^a)
    (eq : 2^(n+(k+c+1))*u ≡ 2^a*(2^c-1) [MOD 3^a]) : Occurs n k a c := by
  have low : 2^a*(2^c-1) < 2^(n+(k+c+1))*u := by
    apply (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.two_pow_pos c) (by decide : 0<1))
      (Nat.two_pow_pos a)).trans_le
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_right _ pos)
  obtain ⟨X,h⟩ := (Nat.modEq_iff_exists_eq_add low.le).mp eq.symm
  have hi : X ≤ 2^n := by
    have v := Nat.mul_le_mul_left (2^n) small
    rw [← mul_assoc,← pow_add,h,mul_comm (2^n)] at v
    exact Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans v) (by positivity)
  have xp : 0 < X := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero,add_zero] at h
    exact low.ne h.symm
  let x := X-1
  have xe : x+1=X := Nat.sub_add_cancel xp
  let b := n+k+1-a
  let y := 2^b*u-1
  have ye : y+1=2^b*u := Nat.sub_add_cancel (show 0 < 2^b*u by positivity)
  have form : 2^a*(2^c*y+1)=3^a*(x+1) := by
    rw [show n+(k+c+1)=a+c+b by unfold b; omega,pow_add 2 (a+c),pow_add 2 a,
      mul_assoc _ (2^b),← ye,Nat.mul_sub_left_distrib,mul_one] at h
    have w := Nat.sub_add_cancel (Nat.le_mul_of_pos_right (2^a) (Nat.two_pow_pos c))
    rw [xe]
    linarith only [w,h]
  obtain ⟨word,endEq⟩ := Piece.of_formula form
  have px : 0 < x := by
    have d := (pow_dvd_pow 2 (show 1 ≤ a from ap)).trans word.divides
    rw [pow_one] at d
    omega
  exact ⟨x,px,by omega,cp,word,b,by unfold b; omega,u,by rwa [endEq]⟩

theorem digit_iff (ap : 0 < a) (cp : 0 < c) (room : a+c ≤ n) :
    Occurs n k a c ↔ ∃ u, 0 < u ∧ 2^(k+c+1)*u ≤ 3^a ∧
      2^(n+(k+c+1))*u ≡ 2^a*(2^c-1) [MOD 3^a] := by
  constructor
  · rintro ⟨x,e⟩
    exact raw_digit e room
  rintro ⟨u,p,h,v⟩
  exact realize_digit ap cp room p h v

theorem valuation_low (e : Occurs n k a c) (dv : 3^j ∣ 2^c-1) : j < a := by
  obtain ⟨x,w⟩ := e
  obtain ⟨b,h,d⟩ := w.long
  have r := power_limit w.size w.run d w.bits.2.1 h
  have s := Nat.one_lt_pow w.zeros.ne' (by decide : 1 < 2)
  have l := Nat.le_of_dvd (show 0 < 2^c-1 by omega) dv
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left c k)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega)

def digits (h D : ℕ) :=
  (range (3^(h+1)/2^D+1)).filter fun v => ¬3 ∣ v

theorem mem_digits {D : ℕ} :
    v ∈ digits h D ↔ ¬3 ∣ v ∧ 2^D*v ≤ 3^(h+1) := by
  rw [digits,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (Nat.two_pow_pos _),
    mul_comm v,and_comm]

theorem unit_target (a : ℕ) (unit : ¬3 ∣ w) : ¬3 ∣ 2^a*w := by
  intro dv
  rcases Nat.prime_three.dvd_mul.mp dv with bad|bad
  · have := Nat.prime_three.dvd_of_dvd_pow bad
    omega
  exact unit bad

theorem reduced_iff (cp : 0 < c) (room : a+c ≤ n)
    (raw : 2^c-1=3^j*w) (unit : ¬3 ∣ w) (depth : a=j+(h+1)) :
    Occurs n k a c ↔ ∃ v ∈ digits h (k+c+1),
      2^(n+(k+c+1))*v ≡ 2^a*w [MOD 3^(h+1)] := by
  have mul : 3^a=3^j*3^(h+1) := by rw [depth,pow_add]
  have pos : 0 < (3:ℕ)^j := by positivity
  rw [digit_iff (by omega) cp room,mul,raw,mul_left_comm (2^a)]
  constructor
  · rintro ⟨u,_,le,p⟩
    have dv := (p.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
    obtain ⟨v,rfl⟩ := (Routing.pow32 _ _).dvd_of_dvd_mul_left dv
    rw [mul_left_comm] at le p
    have e := Nat.ModEq.mul_left_cancel' pos.ne' p
    have vunit : ¬3 ∣ v := by
      intro bad
      have dvd := (e.dvd_iff (dvd_pow_self 3 (Nat.succ_ne_zero h))).mp
        (dvd_mul_of_dvd_right bad _)
      exact unit_target a unit dvd
    exact ⟨v,mem_digits.mpr ⟨vunit,Nat.le_of_mul_le_mul_left le pos⟩,e⟩
  rintro ⟨v,inD,e⟩
  obtain ⟨vunit,le⟩ := mem_digits.mp inD
  have vp : 0 < v := by omega
  refine ⟨3^j*v,Nat.mul_pos pos vp,?_,?_⟩
  · rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ le
  rw [mul_left_comm]
  exact e.mul_left' _

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
