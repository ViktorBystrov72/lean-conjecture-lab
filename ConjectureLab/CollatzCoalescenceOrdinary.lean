module

public import ConjectureLab.CollatzCoalescenceSchedules

/-!
# Exact ordinary first visits for six interval lengths at minimum odd count
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Delays ResidueBounds

variable {L d D x m c r t : ℕ}

/-- The left endpoint supplies the odd count. Equal ordinary clocks
force it at each subsequent point. -/
def TogetherAt (L x d D : ℕ) :=
  ∃ s, Clock x s d ∧ D = s+d ∧ ∀ i ≤ L, Arrival (x+i) D

theorem togetherAt_iff (w : 0 < d) :
    TogetherAt L x d D ↔ ∃ k, x ∈ windows L k d 4 ∧ D = k+2+d := by
  constructor
  · rintro ⟨s,a,rfl,e⟩
    have l := (integer_window a).1
    have g := (Nat.le_mul_of_pos_left (3^d) a.pos).trans l
    have b : 2 ≤ s := by
      have z := Nat.pow_le_pow_right (by decide : 0 < 3) w
      by_contra! v
      have q := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ 1 by omega)
      omega
    obtain ⟨k,f⟩ := Nat.exists_eq_add_of_le b
    rw [add_comm 2] at f
    subst s
    exact ⟨k,windows_clock.mpr ⟨a,e⟩,rfl⟩
  rintro ⟨k,w,rfl⟩
  exact ⟨_,(windows_clock.mp w).1,rfl,(windows_clock.mp w).2⟩

theorem ordinary (w : 0 < d) (l : m ≤ r)
    (source : ∀ k x, x ∈ windows L k d 4 ↔ m ≤ k ∧ 3^d*x+c=2^k*4)
    (times : ∀ k, (windows L k d 4).Nonempty ↔ ∃ j, k=r+t*j) :
    TogetherAt L x d D ↔ ∃ j, D = r+2+d+t*j ∧ 3^d*x+c = 2^(r+2+t*j) := by
  rw [togetherAt_iff w]
  constructor
  · rintro ⟨k,a,rfl⟩
    obtain ⟨j,rfl⟩ := (times k).mp ⟨x,a⟩
    exact ⟨j,by omega,by rw [show r+2+t*j=r+t*j+2 by omega,pow_add 2 _ 2]
                         exact ((source _ _).mp a).2⟩
  rintro ⟨j,rfl,e⟩
  rw [show r+2+t*j=r+t*j+2 by omega,pow_add 2 _ 2] at e
  exact ⟨r+t*j,(source _ _).mpr ⟨by omega,e⟩,by omega⟩

theorem ordinary2 :
    TogetherAt 1 x 1 D ↔ ∃ j, D = 7+2*j ∧ 3*x+4 = 2^(6+2*j) :=
  ordinary (r:=4) (t:=2) (c:=4) (by decide) (by decide : 3 ≤ 4)
    (fun _ _ => source2) (fun _ => schedule2)

theorem ordinary3 :
    TogetherAt 2 x 2 D ↔ ∃ j, D = 14+6*j ∧ 9*x+28 = 2^(12+6*j) :=
  ordinary (r:=10) (t:=6) (c:=28) (by decide) (by decide : 5 ≤ 10)
    (fun _ _ => source3) (fun _ => schedule3)

theorem ordinary5 :
    TogetherAt 4 x 3 D ↔ ∃ j, D = 24+18*j ∧ 27*x+170 = 2^(21+18*j) :=
  ordinary (r:=19) (t:=18) (c:=170) (by decide) (by decide : 8 ≤ 19)
    (fun _ _ => source5) (fun _ => schedule5)

theorem ordinary6 :
    TogetherAt 5 x 4 D ↔ ∃ j, D = 64+54*j ∧ 81*x+1360 = 2^(60+54*j) :=
  ordinary (r:=58) (t:=54) (c:=1360) (by decide) (by decide : 11 ≤ 58)
    (fun _ _ => source6) (fun _ => schedule6)

theorem ordinary7 :
    TogetherAt 6 x 5 D ↔ ∃ j, D = 121+162*j ∧ 243*x+5764 = 2^(116+162*j) :=
  ordinary (r:=114) (t:=162) (c:=5764) (by decide) (by decide : 13 ≤ 114)
    (fun _ _ => source7) (fun _ => schedule7)

theorem ordinary11 :
    TogetherAt 10 x 6 D ↔ ∃ j, D = 449+486*j ∧ 729*x+42224 = 2^(443+486*j) :=
  ordinary (r:=441) (t:=486) (c:=42224) (by decide) (by decide : 16 ≤ 441)
    (fun _ _ => source11) (fun _ => schedule11)

theorem first_five : TogetherAt 4 77666 3 24 :=
  ordinary5.mpr ⟨0,rfl,by decide +kernel⟩

end ConjectureLab.Collatz.Coalescence
