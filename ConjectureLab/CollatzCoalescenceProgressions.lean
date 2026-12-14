module

public import ConjectureLab.CollatzCoalescenceClock

/-!
# One arithmetic progression of admissible times per minimum-weight prefix
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Frontier

variable {L h p a i j k y z : ℕ}

theorem phase_le (u : ¬3 ∣ y) (l : i ≤ j)
    (e : 2^i*y ≡ 2^j*y [MOD 3^(p+1)]) : i ≡ j [MOD period p] := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l
  have s : 2^b ≡ 1 [MOD 3^(p+1)] := by
    have v := ((show Nat.Coprime 3 2 by decide).pow_right i).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr u)
    apply Nat.ModEq.cancel_left_of_coprime (v.pow_left _)
    rw [mul_one,mul_right_comm,← pow_add]
    exact e.symm
  exact (show i ≡ i+0 [MOD period p] from Nat.ModEq.refl _).trans
    ((Nat.modEq_zero_iff_dvd.mpr (Frontier.period_dvd s)).symm.add_left _)

theorem phase_eq (u : ¬3 ∣ y) :
    2^i*y ≡ 2^j*y [MOD 3^(p+1)] ↔ i ≡ j [MOD period p] := by
  constructor
  · intro e
    rcases le_total i j with l|l
    · exact phase_le u l e
    exact (phase_le u l e.symm).symm
  intro e
  have g := reduce_exp p i (power_returns p)
  rw [show i%period p = j%period p from e] at g
  exact (g.trans (reduce_exp p j (power_returns p)).symm).mul_right _

theorem phase_iff (p : ℕ) (u : ¬3 ∣ y) (v : ¬3 ∣ z) :
    ∃ r < period p, ∀ k, 2^k*y ≡ z [MOD 3^(p+1)] ↔ k%period p = r := by
  obtain ⟨r,b,e⟩ := visit p 0 u v
  rw [zero_add] at e
  refine ⟨r,b,fun k => ?_⟩
  rw [← Nat.mod_eq_of_lt b]
  change _ ↔ k ≡ r [MOD period p]
  rw [← phase_eq u]
  exact ⟨fun a => a.trans e.symm,fun a => a.trans e⟩

theorem schedule (c : Cut L h (p+1)) (b : a ∈ seeds L h (p+1)) (u : ¬3 ∣ y) :
    ∃ r < period p, ∀ k x, (x ∈ windows L (h+k) (p+1) y ∧ x%2^h = a) ↔
      k%period p = r ∧ x = 2^h*(2^k*y/3^(p+1))+a := by
  have z : 0 < oddSteps h a := by rw [c.weight a b]; omega
  obtain ⟨r,l,w⟩ := phase_iff p u (unit_target z)
  have g : orbit shortcut h a < 3^(p+1) := by
    simpa only [c.weight a b,mul_one] using shortcut_block_lt
      (show a < 2^h*1 by simpa using (seeds_mem.mp b).1)
  refine ⟨r,l,fun k x => ?_⟩
  rw [c.source b,← w k,Nat.ModEq,Nat.mod_eq_of_lt g]

end ConjectureLab.Collatz.Coalescence
