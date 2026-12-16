module

public import ConjectureLab.CollatzSparsePositiveSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integer period bound in terms of the cyclic valley count

Rotate a positive closed walk to a minimum. The preceding edge is
an even-to-odd edge. The pair count is therefore exactly the cyclic
valley count, and the full forward bound applies at that minimum.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open Finset HeightIncrements

noncomputable section

variable {x p i t y z k m : ℕ}

structure Minimum (x p : ℕ) : Prop where
  pos : 0 < x
  long : 0 < p
  loop : orbit shortcut p x=x
  least : ∀ i ≤ p, x ≤ orbit shortcut i x

theorem rotated (px : 0 < x) (pp : 0 < p) (loop : orbit shortcut p x=x) :
    ∃ i < p, Minimum (orbit shortcut i x) p ∧
      ABC.valleys p (orbit shortcut i x)=ABC.valleys p x := by
  obtain ⟨i,mem,least⟩ := exists_min_image (range p) (fun i => orbit shortcut i x)
    ⟨0,mem_range.mpr pp⟩
  have ip := mem_range.mp mem
  refine ⟨i,ip,⟨shortcut_positive px i,pp,?_,?_⟩,?_⟩
  · rw [← shortcut_orbit_add,add_comm,shortcut_orbit_add,loop]
  · intro j le
    rw [← shortcut_orbit_add]
    rcases lt_or_ge (i+j) p with h|h
    · exact least _ (mem_range.mpr h)
    rw [show i+j=p+(i+j-p) by omega,shortcut_orbit_add,loop]
    exact least _ (mem_range.mpr (by omega))
  have h := ABC.valleys_add i p x
  rw [add_comm i p,ABC.valleys_add,loop] at h
  omega

theorem valley_at_end (pt : 0 < t) (last : orbit shortcut t x=z)
    (odd : z%2=1) (low : z ≤ orbit shortcut (t-1) x) :
    ABC.valleys t x = ABC.valleys (t-1) x + 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pt.ne'
  rw [Nat.succ_eq_add_one] at low last ⊢
  rw [Nat.add_sub_cancel] at low ⊢
  rw [shortcut_orbit_add] at last
  change shortcut (orbit shortcut i x)=z at last
  have even : orbit shortcut i x % 2=0 := by
    by_contra bad
    rw [shortcut,ite_eq_right bad] at last
    omega
  rw [ABC.valleys_add,ABC.valleys,ABC.valleys,last]
  simp [even,odd]

namespace Minimum

theorem odd (e : Minimum x p) : x%2=1 := by
  have a := e.least 1 e.long
  change x ≤ shortcut x at a
  have b := e.pos
  unfold shortcut at a
  split at a <;> omega

theorem pairs (e : Minimum x p) : count x p = ABC.valleys p x := by
  rw [count,ite_eq_right e.long.ne']
  exact (valley_at_end e.long e.loop e.odd (e.least _ (Nat.sub_le _ _))).symm

theorem small (e : Minimum x p) : x < 16*p^16 := by
  rcases lt_or_gt_of_ne (Markers.powers_ne e.long (oddSteps p x)) with lo|hi
  · obtain ⟨i,h,lt⟩ := small_of_close e.pos e.long (t:=p) (r:=0) rfl lo
      (by rw [e.loop,pow_zero,one_mul]; omega)
    exact (e.least _ h.le).trans_lt lt
  have u := increasing_separated e.pos e.long (t:=p) (r:=0) rfl hi
  rw [e.loop,pow_zero,one_mul] at u
  omega

theorem bits_size (e : Minimum x p) : x < 2^(20+16*Nat.log 2 p) := by
  apply e.small.trans_le
  have h := Nat.lt_pow_succ_log_self (by decide : 1<2) p
  apply (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h.le 16)).trans_eq
  rw [show (16:ℕ)=2^4 by decide,← pow_mul,← pow_add]
  congr 1
  norm_num
  omega

theorem measured (e : Minimum x p) (input : IntervalInput)
    (pm : 0 < m) (few : ABC.valleys p x ≤ k) :
    returning p ≤ 12 + (groupCount k m:ℝ)*slope + cost m := by
  have den := zero_lt_one.trans_le (one_le_h e.pos)
  have cap : h x ≤ 5+16*bits p := small_height e.long e.small.le
  have comp : 1 + (p:ℝ)/(5+16*bits p) ≤ 1 + (p:ℝ)/h x :=
    add_le_add_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _) den cap) _
  have pos := den.trans_le cap
  exact (bits_mono (by positivity) comp).trans (time input pm e.pos (e.pairs.le.trans few))

end Minimum

theorem cyclic (input : IntervalInput) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) (pm : 0 < m) (few : ABC.valleys p x ≤ k) :
    returning p ≤ 12 + (groupCount k m:ℝ)*slope + cost m := by
  obtain ⟨_,_,e,h⟩ := rotated px pp loop
  exact e.measured input pm (h.le.trans few)

theorem cyclic_bound (input : IntervalInput) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) :
    Bound (ABC.valleys p x) (returning p) := by
  intro m pm
  linarith only [cyclic input px pp loop pm (le_refl (ABC.valleys p x)),slope_pos]

def periodLimit (k : ℕ) : ℕ := (296 + 64*exponent k)*2^exponent k

def minimumLimit (k : ℕ) : ℕ := 16 * periodLimit k ^ 16

theorem log_cut {b : ℕ} (pp : 0 < p)
    (pf : p < 2^(b+1)*(20+16*Nat.log 2 p)) : Nat.log 2 p ≤ 2*b+8 := by
  let q := Nat.log 2 p
  have start := Nat.pow_log_le_self 2 pp.ne'
  by_contra! bad
  obtain ⟨j,eq⟩ : ∃ j, q=b+9+j ∧ b≤j :=
    ⟨q-(b+9),by unfold q; omega,by unfold q; omega⟩
  obtain ⟨r,s⟩ := eq
  have h : 2^q < 2^(b+1)*(20+16*q) := start.trans_lt pf
  rw [show q=b+1+(8+j) by omega,pow_add] at h
  have cap := Nat.lt_of_mul_lt_mul_left h
  rw [pow_add 2 8,show (2:ℕ)^8 = 256 by decide] at cap
  have lo : j+1 ≤ 2^j := Nat.lt_two_pow_self
  omega

theorem Minimum.period (e : Minimum x p) (input : IntervalInput)
    (few : ABC.valleys p x ≤ k) : p < periodLimit k := by
  obtain ⟨d,path⟩ := Path.of_word x p
  have a := (path.time_size input e.pos e.bits_size (e.pairs.le.trans few)).1
  have cap : p < 2^(exponent k+1)*(20+16*Nat.log 2 p) := by
    rw [pow_succ',mul_assoc]
    exact lt_of_le_of_lt (Nat.le_add_right _ _) a
  have hi := log_cut e.long cap
  have u : 20+16*Nat.log 2 p ≤ 148+32*exponent k := by omega
  apply cap.trans_le
  refine (Nat.mul_le_mul_left _ u).trans_eq ?_
  rw [periodLimit,pow_succ]
  ring

theorem period (input : IntervalInput) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) (few : ABC.valleys p x ≤ k) :
    p < periodLimit k ∧ ∃ i < p, orbit shortcut i x < minimumLimit k := by
  obtain ⟨i,ip,e,h⟩ := rotated px pp loop
  have b := e.period input (h.le.trans few)
  exact ⟨b,i,ip,e.small.trans_le (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left b.le _))⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
