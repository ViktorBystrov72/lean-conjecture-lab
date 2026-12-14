module

public import ConjectureLab.CollatzCoalescenceSources

/-!
# Complete ordinary-time schedules for selected interval lengths
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Frontier Delays

variable {L p m c r k : ℕ}

theorem every_turn (source : ∀ k x, x ∈ windows L k (p+1) 4 ↔
    m ≤ k ∧ 3^(p+1)*x+c = 2^k*4)
    (a : m ≤ r) (b : r < m+period p) (l : c ≤ 2^r*4)
    (e : 2^r*4 ≡ c [MOD 3^(p+1)]) :
    (windows L k (p+1) 4).Nonempty ↔ ∃ j, k = r+period p*j := by
  have w : 2^k*4 ≡ c [MOD 3^(p+1)] ↔ k ≡ r [MOD period p] := by
    rw [← phase_eq (by decide : ¬3 ∣ 4)]
    exact ⟨fun g => g.trans e.symm,fun g => g.trans e⟩
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨u,f⟩ := (source _ _).mp h
    have g : k ≡ r [MOD period p] :=
      w.mp (by rw [← f]; exact Nat.mul_add_mod _ _ _)
    have t : r ≤ k := by
      by_contra! z
      have d := (Nat.modEq_iff_dvd' z.le).mp g
      have := Nat.le_of_dvd (by omega : 0 < r-k) d
      omega
    obtain ⟨j,jw⟩ := (Nat.modEq_iff_dvd' t).mp g.symm
    exact ⟨j,by omega⟩
  rintro ⟨j,rfl⟩
  have s : r ≤ r + period p*j := Nat.le_add_right _ _
  have v := l.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) s))
  have h : r+period p*j ≡ r [MOD period p] := Nat.add_mul_mod_self_left _ _ _
  obtain ⟨x,f⟩ := (Nat.modEq_iff_dvd' v).mp (w.mpr h).symm
  exact ⟨x,(source _ _).mpr ⟨a.trans s,by omega⟩⟩

theorem schedule2 :
    (windows 1 k 1 4).Nonempty ↔ ∃ j, k = 4+2*j :=
  every_turn (L:=1) (p:=0) (m:=3) (c:=4) (r:=4)
    (fun _ _ => source2) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem schedule3 :
    (windows 2 k 2 4).Nonempty ↔ ∃ j, k = 10+6*j :=
  every_turn (L:=2) (p:=1) (m:=5) (c:=28) (r:=10)
    (fun _ _ => source3) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem schedule5 :
    (windows 4 k 3 4).Nonempty ↔ ∃ j, k = 19+18*j :=
  every_turn (L:=4) (p:=2) (m:=8) (c:=170) (r:=19)
    (fun _ _ => source5) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem schedule6 :
    (windows 5 k 4 4).Nonempty ↔ ∃ j, k = 58+54*j :=
  every_turn (L:=5) (p:=3) (m:=11) (c:=1360) (r:=58)
    (fun _ _ => source6) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem schedule7 :
    (windows 6 k 5 4).Nonempty ↔ ∃ j, k = 114+162*j :=
  every_turn (L:=6) (p:=4) (m:=13) (c:=5764) (r:=114)
    (fun _ _ => source7) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem schedule11 :
    (windows 10 k 6 4).Nonempty ↔ ∃ j, k = 441+486*j :=
  every_turn (L:=10) (p:=5) (m:=16) (c:=42224) (r:=441)
    (fun _ _ => source11) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end ConjectureLab.Collatz.Coalescence
