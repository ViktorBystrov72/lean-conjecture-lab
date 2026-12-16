module

public import ConjectureLab.CollatzOffsetSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading sparse offsets a digit at a time

A digit is a group of binary places. Once the incoming carry is known,
one scaled binary residue gives the unique local pattern. A digit wider
than the carry can be skipped exactly when both it and the carry vanish.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OffsetGraph

open Positions

variable {s h k m d a b K u v w z C X L : ℕ}

/-- The remaining offset is C minus the carry K. -/
def Fits (s d K C : ℕ) := ∃ w, Pattern s d w ∧ K+w=C

theorem fits_start : Fits s d 0 C ↔ Pattern s d C := by simp [Fits]

private theorem residue_part (p : Pattern h a u)
    (e : K+3^(a+b)*z ≡ C [MOD 2^h]) (f : K+(3^b*u+2^h*v)=C+2^h*X) :
    decode h z = (a,u) := by
  have r : K+3^b*u ≡ C [MOD 2^h] := by
    rw [← add_assoc] at f
    have g : K+3^b*u+2^h*v ≡ C+2^h*X [MOD 2^h] := by rw [f]
    simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using g
  rw [pow_add,mul_comm (3^a),mul_assoc (3^b)] at e
  exact decode_iff.mpr ⟨p,Nat.ModEq.cancel_left_of_coprime (Routing.pow32 _ _).symm
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl K) (r.trans e.symm))⟩

/-- An exact single step, including the rejection test on the count. -/
theorem digit_iff (small : C < 2^h) (e : K+3^d*z ≡ C [MOD 2^h])
    (q : decode h z = (a,u)) :
    Fits (h+k) d K (C+2^h*X) ↔
      a ≤ d ∧ ∃ J, K+3^(d-a)*u=C+2^h*J ∧ Fits k (d-a) J X := by
  constructor
  · rintro ⟨w,p,f⟩
    obtain ⟨r,b,U,v,rfl,l,g,rfl⟩ := split p (Nat.le_add_right h k)
    rw [Nat.add_sub_cancel_left] at g
    have eq := (residue_part l e f).symm.trans q
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [Nat.add_sub_cancel_left]
    rw [← add_assoc] at f
    have xv : v ≤ X := by
      by_contra! bad
      have := Nat.mul_le_mul_left (2^h) (show X+1 ≤ v by omega)
      rw [Nat.mul_succ] at this
      omega
    refine ⟨by omega,X-v,?_,v,g,by omega⟩
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left (2^h) xv
    omega
  rintro ⟨le,J,r,v,g,f⟩
  have p := (decode_iff.mp q).1
  refine ⟨_,Nat.add_sub_of_le le ▸ join p g,?_⟩
  rw [← add_assoc,r,← f,mul_add,add_assoc]

theorem digit_cap (p : Pattern h a u) (cost : K+3^(a+b) ≤ 3^m)
    (e : K+3^b*u=C+2^h*v) : v+3^b ≤ 3^m := by
  have q : u+2^h ≤ 3^a*2^h :=
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a)).trans (envelope p)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos h)
  rw [pow_add] at cost
  have i := Nat.le_mul_of_pos_left K (Nat.two_pow_pos h)
  linarith only [i,Nat.mul_le_mul_left (3^b) q,
    Nat.mul_le_mul_left (2^h) cost,e,Nat.zero_le C]

theorem zero_digit (h z : ℕ) (e : z ≡ 0 [MOD 2^h]) : decode h z = (0,0) :=
  decode_iff.mpr ⟨.nil _,by simpa using e.symm⟩

theorem skip :
    Fits (h+k) d 0 (2^h*X) ↔ Fits k d 0 X := by
  have e : 0+3^d*0 ≡ 0 [MOD 2^h] := by simp [Nat.ModEq]
  have l := digit_iff (k:=k) (X:=X) (Nat.two_pow_pos h) e (zero_digit h 0 (by rfl))
  simpa using l

/-- Number of occupied base-2^L digits among the first k digits. -/
def occupied (L : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, X => (if X%2^L=0 then 0 else 1) + occupied L k (X/2^L)

/-- Extra powers for positions beyond the cut do not count as occupied
positions in the prefix. -/
theorem carry_bound {e : ℕ} (p : Pattern s d w) (h : 3^m < 2^L)
    (l : K+3^(d+e) ≤ 3^m) (k : ℕ) :
    occupied L k (K+3^e*w) ≤ 2*d + (if K=0 then 0 else 1) := by
  induction k generalizing s d K w with
  | zero => simp [occupied]
  | succ k ih =>
    obtain ⟨a,b,u,v,rfl,f,g,rfl⟩ := split (p.later (Nat.le_add_right s L))
      (show L ≤ s+L by omega)
    let U := K+3^(b+e)*u
    let J := U/2^L
    have eq : K+3^(b+e)*u=U%2^L+2^L*J := (Nat.mod_add_div _ _).symm
    rw [add_assoc a b e] at l
    have cap := digit_cap f l eq
    have tail := ih g cap
    have sum : K+3^e*(3^b*u+2^L*v)=U+2^L*(3^e*v) := by
      unfold U
      rw [pow_add]
      ring
    rw [sum,occupied,Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
    change (if U%2^L=0 then 0 else 1) + occupied L k (J+3^e*v) ≤ _
    by_cases nz : a=0
    · subst a
      have uz : u = 0 := by cases f; rfl
      have small : K < 2^L := ((Nat.le_add_right _ _).trans l).trans_lt h
      have uk : U = K := by simp [U,uz]
      have j : J=0 := by rw [show J=U/2^L from rfl,uk,Nat.div_eq_of_lt small]
      rw [uk,Nat.mod_eq_of_lt small]
      split <;> split at tail <;> omega
    split <;> split at tail <;> split <;> omega

theorem occupied_le (p : Pattern s d w) (h : 3^d < 2^L) (k : ℕ) :
    occupied L k w ≤ 2*d := by
  simpa using carry_bound (K:=0) (e:=0) p h (by simp) k

@[simp] theorem occupied_zero (L k : ℕ) : occupied L k 0 = 0 := by
  induction k <;> simp_all [occupied]

theorem occupied_mod_le (L k s w : ℕ) :
    occupied L k (w%2^s) ≤ occupied L k w := by
  induction k generalizing s w with
  | zero => simp [occupied]
  | succ k ih =>
    simp only [occupied]
    rcases le_total L s with h|h
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]
      exact Nat.add_le_add_left (ih i (w/2^L)) _
    have lt := (Nat.mod_lt w (Nat.two_pow_pos s)).trans_le
      (Nat.pow_le_pow_right (by decide) h)
    rw [Nat.div_eq_of_lt lt,occupied_zero,Nat.mod_eq_of_lt lt]
    by_cases z : w%2^L=0
    · have g := Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.dvd_of_mod_eq_zero z)
      simp [Nat.mod_eq_zero_of_dvd g]
    simp [z]
    split <;> omega

end ConjectureLab.Collatz.OffsetGraph
