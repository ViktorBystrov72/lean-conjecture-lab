module

public import ConjectureLab.CollatzShortComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two losing progressions and all their smaller partners
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Partners Frontier Savings DyadicMin

variable {d t s x z u : ℕ}

/-- Changing the high bits preserves the short gaps as well as the
oddness of the endpoint. -/
theorem Short.shift (a : Short d t x z) (i : ℕ) :
    Short d t (2^(t+1)*i+x) (3^d*(2*i)+z) := by
  induction a generalizing i with
  | start x o =>
    rw [pow_zero,one_mul]
    exact .start _ ((odd_shift (by decide : 0 < 0+1)).mpr o)
  | @last d t x y g z _ h f o ih =>
    have b := ih (2^g*i)
    rw [← mul_assoc,← pow_add,show t+1+g = t+g+1 by omega] at b
    refine b.last h ?_ ?_
    · rw [pow_succ 3]
      linarith only [f]
    rw [mul_left_comm]
    omega

theorem Blocked.forms (b : Blocked x) :
    (∃ i, x = 2^33*i+389087225) ∨ (∃ i, x = 2^32*i+3680763897) := by
  rcases b with h | h
  · left
    refine ⟨x / 2^33,?_⟩
    change x%2^33 = 389087225 at h
    rw [← h,Nat.div_add_mod]
  right
  refine ⟨x / 2^32,?_⟩
  change x%2^32 = 3680763897 at h
  rw [← h,Nat.div_add_mod]

theorem Blocked.odd_part (b : Blocked x) : ∃ w, ¬2 ∣ w ∧ x = 8*w+1 := by
  rcases b.forms with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact ⟨2^30*i+48635903,by omega,by ring⟩
  exact ⟨2^29*i+460095487,by omega,by ring⟩

theorem prefixA : Short 19 32 389087225 105290929 :=
  check_sound (gs:=[2,1,2,1,2,1,2,1,2,1,1,2,2,2,2,2,2,2,2]) (by decide +kernel)

theorem prefixB : Short 19 31 3680763897 1992103669 :=
  check_sound (gs:=[2,1,2,1,2,1,2,1,2,1,2,2,2,2,1,2,1,2,2]) (by decide +kernel)

theorem Blocked.prefix (b : Blocked x) : ∃ t y, Short 19 t x y := by
  rcases b.forms with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact ⟨_,_,prefixA.shift i⟩
  exact ⟨_,_,prefixB.shift i⟩

/-- The two paths meet just after their twentieth odd input. The common
endpoint can be even, so no bound on the final gap is necessary. -/
theorem Blocked.meeting (b : Blocked x) :
    ∃ t y, 2 < y ∧ Path t 20 x y ∧ Path t 20 (x-1) y := by
  rcases b.forms with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · have a : Path 33 20 389087225 157936394 ∧ Path 33 20 389087224 157936394 := by
      unfold Partners.Path
      decide +kernel
    rw [show 2^33*i+389087225-1 = 2^33*i+389087224 by omega]
    exact ⟨_,_,by omega,translate a.1 i,translate a.2 i⟩
  have a : Path 32 20 3680763897 2988155504 ∧ Path 32 20 3680763896 2988155504 := by
    unfold Partners.Path
    decide +kernel
  rw [show 2^32*i+3680763897-1 = 2^32*i+3680763896 by omega]
  exact ⟨_,_,by omega,translate a.1 i,translate a.2 i⟩

theorem Blocked.collision (b : Blocked x) :
    orbit grow 20 (x-1) = orbit grow 20 x := by
  obtain ⟨_,_,_,p,q⟩ := b.meeting
  exact (image_of_path q).trans (image_of_path p).symm

/-- The smaller odd input after three initial halvings has the same fate
as either neighbour, even when the twentieth gap is long. -/
theorem Blocked.reduce (b : Blocked x) :
    (ReachesOne step x ↔ ReachesOne step (x-1)) ∧
    (ReachesOne step (x-1) ↔ ReachesOne step ((x-1)/8)) := by
  obtain ⟨_,_,_,p,q⟩ := b.meeting
  have e := p.1.trans q.1.symm
  refine ⟨⟨reachesOne_of_shortcut_meeting e.symm,reachesOne_of_shortcut_meeting e⟩,?_⟩
  obtain ⟨w,_,rfl⟩ := b.odd_part
  rw [Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  have h : orbit shortcut 3 (8*w) = orbit shortcut 0 w := (halves 3 w).1
  exact ⟨reachesOne_of_shortcut_meeting h.symm,reachesOne_of_shortcut_meeting h⟩

/-- A verified initial interval extends by a factor of eight on these two
progressions. The numerical verification itself is an explicit hypothesis. -/
theorem Blocked.coverage (b : Blocked x) {H : ℕ}
    (verified : ∀ n, 0 < n → n < H → ReachesOne step n) (l : x ≤ 8*H) :
    ReachesOne step x ∧ ReachesOne step (x-1) := by
  obtain ⟨w,o,h⟩ := b.odd_part
  have small := verified ((x-1)/8) (by omega) (by omega)
  have prev := b.reduce.2.mpr small
  exact ⟨b.reduce.1.mpr prev,prev⟩

theorem Blocked.first (b : Blocked x) : IsLeast {d | Drop d x} 20 := by
  obtain ⟨_,_,a⟩ := b.prefix
  have pos : 0 < x := by have := a.spec.1; omega
  refine ⟨(drop_iff pos).mpr ⟨0,x-1,by simp; omega,by rw [pow_zero,one_mul,b.collision]⟩,?_⟩
  intro d h
  by_contra! l
  exact (a.retain le_rfl).2 (Drop.later pos h (by omega))

/-- No other loss occurs among twenty short gaps. -/
theorem Short.twenty_iff (a : Short 20 t x z) : Drop 20 x ↔ Blocked x := by
  refine ⟨fun h => ?_,fun b => b.first.1⟩
  exact (a.smaller_partner (k:=3*20) (u:=low 20 x) h (low_image 20 x)).1

/-- This describes the whole strict lower part of the fibre, at every
denominator, not only its minimum. -/
theorem Short.partners_iff (a : Short 20 t x z) (k u : ℕ) :
    (u < 2^k*x ∧ orbit grow 20 u = 2^k*orbit grow 20 x) ↔
      Blocked x ∧ u = 2^k*(x-1) := by
  have pos : 0 < x := by have := a.spec.1; omega
  constructor
  · rintro ⟨lt,eq⟩
    obtain ⟨b,h⟩ := a.smaller_partner lt eq
    exact ⟨b,by rw [Nat.mul_sub,mul_one]; omega⟩
  rintro ⟨b,rfl⟩
  exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) (by positivity),by rw [grow_scale,b.collision]⟩

theorem Short.odd_rival (a : Short 20 t x z) (c : Path s 20 u z)
    (o : ¬2 ∣ u) (h : 2^t*u < 2^s*x) : t = s+3 ∧ x = 8*u+1 := by
  obtain ⟨b,eq⟩ := a.better c h
  obtain ⟨w,ow,rfl⟩ := b.odd_part
  obtain ⟨rfl,rfl⟩ := odd_pow_unique o ow (show 2^t*u = 2^(s+3)*w by
    rw [pow_add]
    linarith only [eq])
  exact ⟨rfl,rfl⟩

end ConjectureLab.Collatz.Histories
