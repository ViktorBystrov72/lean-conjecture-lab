module

public import ConjectureLab.CollatzOffsetGraph
public import ConjectureLab.CollatzResidueCeiling
public import ConjectureLab.CollatzResidueSlot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cutting long zero gaps out of the binary offset

Once there are 2d² zero bits, a valid offset has no carry through
the gap. The two resulting pattern tests are independent of one
another and of the length of that gap.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OffsetGraph

open Positions Delays

variable {x d a b m t r s k l u v w c e : ℕ}

theorem join (p : Pattern s a u) (q : Pattern l b v) :
    Pattern (s+l) (a+b) (3^b*u + 2^s*v) := by
  induction q with
  | nil => simpa using p.later (Nat.le_add_right s _)
  | @snoc k l b v _ h ih =>
    rw [← Nat.add_assoc a]
    convert ih.snoc (Nat.add_lt_add_left h s) using 1
    rw [pow_succ,pow_add]
    ring

theorem split (p : Pattern t d w) (h : s ≤ t) :
    ∃ a b u v, a+b=d ∧ Pattern s a u ∧ Pattern (t-s) b v ∧ w=3^b*u+2^s*v := by
  induction p with
  | nil => exact ⟨0,0,0,0,.refl _,.nil _,.nil _,by simp⟩
  | @snoc k t d w p l ih =>
    by_cases f : k < s
    · exact ⟨d+1,0,_,0,rfl,p.snoc f,.nil _,by simp⟩
    obtain ⟨a,b,u,v,rfl,q,g,rfl⟩ := ih (by omega)
    refine ⟨a,b+1,u,_,by omega,q,g.snoc (by omega : k-s < t-s),?_⟩
    rw [pow_succ]
    have z : 2^k = 2^s*2^(k-s) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
    linarith only [z]

/-- A pattern whose value is small uses only low places. -/
theorem restrict (p : Pattern s a u) (h : u < 2^r) : Pattern r a u := by
  cases p with
  | nil => exact .nil _
  | @snoc k _ _ _ q _ =>
    apply q.snoc
    exact lt_of_not_ge (fun g => by have := Nat.pow_le_pow_right (by decide : 0 < 2) g; omega)

theorem last_bound (p : Pattern k a w) (h : e+(a+1) ≤ m) :
    3^e*(3*w+2^k) < 2^(k+2*m) := by
  have q := envelope p
  have f : w+2^k ≤ 3^a*2^k :=
    (Nat.le_mul_of_pos_left (w+2^k) (Nat.two_pow_pos a)).trans q
  have v := Nat.mul_lt_mul_of_pos_left
    (show 3*w+2^k < 3*(3^a*2^k) by have := Nat.two_pow_pos k; omega)
    (show 0 < 3^e by positivity)
  apply v.trans_le
  have z := (Nat.pow_le_pow_right (by decide : 0 < 3) h).trans
    (Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) m)
  rw [pow_add,pow_succ'] at z
  rw [pow_add,pow_mul]
  linarith only [Nat.mul_le_mul_right (2^k) z]

/-- If a long stretch of low bits vanishes, none of the represented
sum can be above it. The factor 3^e accounts for later odd positions. -/
theorem gap_low (p : Pattern s a w) (h : e+a ≤ m) (length : r+2*m*a ≤ s)
    (small : c < 2^r) (bits : 3^e*w ≡ c [MOD 2^s]) : 3^e*w=c := by
  induction p generalizing e with
  | nil =>
    refine bits.eq_of_lt_of_lt (by simp) ?_
    exact small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  | @snoc k s a w p l ih =>
    rw [Nat.mul_succ] at length
    have b : c < 2^s := small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    by_cases z : k < r+2*m*a
    · exact bits.eq_of_lt_of_lt ((last_bound p h).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))) b
    have u : 3^(e+1)*w ≡ c [MOD 2^k] := by
      have f := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 l.le) bits
      rw [mul_add,← mul_assoc,← pow_succ] at f
      exact (show 3^(e+1)*w ≡ 3^(e+1)*w + 3^e*2^k [MOD 2^k] from
        (Nat.add_mul_mod_self_right _ _ _).symm).trans f
    have v := ih (e:=e+1) (by omega) (by omega) u
    have g := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 l) bits
    rw [mul_add,← mul_assoc,← pow_succ,v,pow_succ] at g
    have j := Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) (by
      rw [Nat.add_zero]; exact g : c+3^e*2^k ≡ c+0 [MOD 2^k*2])
    have o : 3^e%2=1 := by rw [Nat.pow_mod]; simp
    have f := (Nat.modEq_zero_iff_dvd.mp j)
    rw [Nat.mul_comm (2^k) 2] at f
    have t := Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos k) f
    omega

/-- Two independent shorter tests, with no unspecified carry at the cut. -/
theorem cut_iff (length : r+2*d*d ≤ s) (small : c < 2^r) :
    Pattern (s+l) d (c+2^s*v) ↔
      ∃ a b u, a+b=d ∧ Pattern r a u ∧ c=3^b*u ∧ Pattern l b v := by
  constructor
  · intro p
    obtain ⟨a,b,u,z,g,q,e,h⟩ := split p (Nat.le_add_right s l)
    rw [Nat.add_sub_cancel_left] at e
    have f : 3^b*u ≡ c [MOD 2^s] := by
      have j : 3^b*u+2^s*z ≡ c+2^s*v [MOD 2^s] := by rw [h]
      simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using j
    have n := Nat.mul_le_mul_left (2*d) (show a ≤ d by omega)
    have t := gap_low (m:=d) q (by omega) (by omega) small f
    rw [t] at h
    have y : z = v := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) (Nat.add_left_cancel h.symm)
    have i := Nat.le_mul_of_pos_left u (show 0 < 3^b by positivity)
    exact ⟨a,b,u,g,restrict q (by omega),t.symm,y ▸ e⟩
  rintro ⟨a,b,u,f,p,g,q⟩
  rw [← f,g]
  exact join (p.later (by omega)) q

theorem shorten_iff (length : r+2*d*d ≤ s) (small : c < 2^r) :
    Pattern (s+l) d (c+2^s*v) ↔
      Pattern (r+2*d*d+l) d (c+2^(r+2*d*d)*v) :=
  (cut_iff length small).trans (cut_iff le_rfl small).symm

theorem clock_cut (p : 0 < x) (f : t-2 = s+l)
    (g : 3^d*x+(c+2^s*v)=2^t) (length : r+2*d*d ≤ s) (small : c < 2^r) :
    Clock x t d ↔ ∃ a b u, a+b=d ∧ Pattern r a u ∧ c=3^b*u ∧ Pattern l b v := by
  rw [clock_iff_sum p,← cut_iff length small,f]
  refine ⟨?_,fun h => ⟨_,h,g⟩⟩
  rintro ⟨w,h,e⟩
  rwa [Nat.add_left_cancel (e.trans g.symm)] at h


/-- A nonempty lower piece determines the power of three at a cut. -/
theorem tail_exponent (p : Pattern r a u) (h : c = 3^b*u) (nz : 0 < c) :
    3^b ∣ c ∧ ¬3^(b+1) ∣ c := by
  subst c
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [pow_succ, mul_dvd_mul_iff_left (show 3^b ≠ 0 by positivity)]
  cases p with
  | nil => simp at nz
  | @snoc k _ _ _ _ _ =>
    have e : ¬3 ∣ 2^k := fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    omega

open ResidueBounds

/-- One slot and one integer difference suffice for a proposed count. -/
def accepts (x d : ℕ) : Prop :=
  let W := 2^(slot x d) - x*3^d
  Seen d W (slot x d - 2) d W

theorem accepts_iff (p : 0 < x) : accepts x d ↔ ∃ t, Clock x t d := by
  have g : 3^d*x+(2^slot x d-x*3^d) = 2^slot x d := by
    rw [Nat.mul_comm, Nat.add_sub_of_le (slot_lower x d)]
  refine ⟨fun h => ⟨_,(clock_iff p).mpr ⟨_,g,h⟩⟩,?_⟩
  rintro ⟨t,h⟩
  obtain ⟨q,r⟩ := integer_window h
  have f := slot_unique q r
  subst t
  obtain ⟨w,e,v⟩ := (clock_iff p).mp h
  rwa [Nat.add_left_cancel (e.trans g.symm)] at v

theorem accepts_clock (p : 0 < x) (h : accepts x d) : Clock x (slot x d) d := by
  obtain ⟨t,f⟩ := (accepts_iff p).mp h
  obtain ⟨l,u⟩ := integer_window f
  rwa [slot_unique l u]

theorem budget_iff (p : 0 < x) :
    (∃ d ≤ m, accepts x d) ↔ ∃ t d, d ≤ m ∧ Clock x t d := by
  constructor
  · rintro ⟨d,l,h⟩
    exact ⟨_,_,l,accepts_clock p h⟩
  rintro ⟨t,d,l,h⟩
  exact ⟨_,l,(accepts_iff p).mpr ⟨t,h⟩⟩

end ConjectureLab.Collatz.OffsetGraph
