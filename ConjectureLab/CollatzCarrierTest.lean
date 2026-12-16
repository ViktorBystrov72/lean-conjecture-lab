module

public import ConjectureLab.CollatzCarrierClock
import Mathlib.Tactic.Linarith

/-!
# Block selection and finite initial-segment verification

A large block input leaves only one candidate record for the first
failed test. A certificate of descent is needed only at the members.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Carrier

variable {x i j s n a : ℕ} {rate : Rate}

theorem Member.odd (h : Member x rate) : x%2 = 1 := by
  have e : x%2 ≠ 0 := fun q => h.2 (Or.inl q)
  omega

theorem Member.short (h : Member x rate) (q : 0 < tilt x (j+1)) :
    x^rate.num ≤ cutoff^rate.num * 2^(rate.den*j) := by
  by_contra! w
  exact h.2 (Or.inr ⟨j,q,(fits_iff h.1 _ rate).mpr w⟩)

theorem Member.bound (h : Member x rate) (q : 0 < tilt x (j+1)) :
    x ≤ cutoff * 2^j := by
  apply (Nat.pow_le_pow_iff_left rate.pos.ne').mp
  rw [mul_pow,← pow_mul]
  exact (h.short q).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm j]; exact Nat.mul_le_mul_right _ rate.lower)))

theorem Hit.tail (h : Hit x (i+a) rate) : Hit (orbit shortcut i x) a rate := by
  refine ⟨shortcut_positive h.pos i,by rw [← shortcut_orbit_add]; exact h.stop,?_⟩
  intro k l
  rw [← shortcut_orbit_add]
  exact h.earlier _ (by omega)

/-- Any crossing after the failed test forces a small block input. -/
theorem block_bound (h : Member (orbit shortcut i x) rate)
    (q : tilt x i < tilt x (i+(j+1))) (l : i+(j+1) ≤ s) : x < cutoff * 2^s := by
  rw [tilt_add] at q
  have f := h.bound (j:=j) (by linarith only [q])
  have b : x ≤ 2^i * orbit shortcut i x :=
    (Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0 < 3))).trans
      (shortcut_envelope i x).1
  calc
    x ≤ 2^i * (cutoff * 2^j) := b.trans (Nat.mul_le_mul_left _ f)
    _ = cutoff * 2^(i+j) := by rw [pow_add,mul_left_comm]
    _ < cutoff * 2^s := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)

/-- The chosen index in a large block must be its unique maximizing
record. This applies after any earlier block by 'Hit.tail'. -/
theorem Hit.last (h : Hit x i rate) (b : cutoff * 2^s ≤ x) (k : j ≤ s) (w : j ≠ i) :
    tilt x j < tilt x i := by
  rcases lt_or_gt_of_ne w with l|l
  · exact h.record.strict l
  obtain ⟨r,rfl⟩ : ∃ r, j = i+(r+1) := ⟨j-i-1,by omega⟩
  by_contra! u
  have f : tilt x i ≠ tilt x (i+(r+1)) := by
    rw [tilt_add]
    exact fun e => tilt_ne _ (by omega : 0 < r+1) (by linarith only [e])
  exact b.not_gt (block_bound h.stop (lt_of_le_of_ne u f) k)

theorem pass_descent (p : 0 < x) (h : Pass x rate) :
    ∃ t > 0, orbit shortcut t x < x := by
  obtain ⟨a,_,r⟩ := exists_hit p Nat.lt_two_pow_self rate
  have q : 0 < a := by
    by_contra! l
    obtain rfl := Nat.eq_zero_of_le_zero l
    exact r.stop.2 h
  exact ⟨a,q,r.record.drops p r.earlier q⟩

theorem verify_iff (n : ℕ) (rate : Rate := original) :
    (∀ x, 0 < x → x ≤ n → ReachesOne step x) ↔
    (∀ x, 1 < x → x ≤ n → Member x rate → ∃ t > 0, orbit shortcut t x < x) := by
  constructor
  · intro f x p u _
    obtain ⟨i,h⟩ := (reachesOne_iff_shortcut x).mp (f x (by omega) u)
    refine ⟨i,?_,h.trans_lt p⟩
    rcases Nat.eq_zero_or_pos i with l|l
    · subst i
      change x = 1 at h
      omega
    exact l
  intro f x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro p u
    by_cases e : x = 1
    · exact ⟨0,e⟩
    have b : ∃ t > 0, orbit shortcut t x < x := by
      by_cases h : Pass x rate
      · exact pass_descent p h
      exact f _ (by omega) u ⟨p,h⟩
    obtain ⟨t,_,l⟩ := b
    obtain ⟨k,r⟩ := (reachesOne_iff_shortcut _).mp
      (ih _ l (shortcut_positive p t) (l.le.trans u))
    exact (reachesOne_iff_shortcut x).mpr ⟨t+k,by rwa [shortcut_orbit_add]⟩

end ConjectureLab.Collatz.Carrier
