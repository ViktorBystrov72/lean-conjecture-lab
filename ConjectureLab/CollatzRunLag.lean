module

public import ConjectureLab.CollatzRunUnits
public import ConjectureLab.CollatzRunArrival
public import ConjectureLab.CollatzOrdinaryPeriods
public import ConjectureLab.CollatzProgressionDiagonal
public import ConjectureLab.CollatzReturnCost

/-!
# Ordinary clocks of smaller visitors during an odd run

The lag is measured from each point of the original path. The same
lower bound holds even for the even values that shortcuts skip.
-/

@[expose] public section
namespace ConjectureLab.Collatz.UnitRuns

variable {a n v K t m j k : ℕ}

private theorem endpoint (run : 2^(k+1) ∣ n+1) :
    orbit step (2*k) n = orbit shortcut k n ∧ orbit shortcut k n % 2 = 1 := by
  have b := oddSteps_run (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : k ≤ k+1)) run)
  have h := oddSteps_run run
  rw [oddSteps_add,b,oddSteps,oddSteps] at h
  refine ⟨by simpa only [b,two_mul] using Periods.expand k n,?_⟩
  split at h <;> omega

/-- Every smaller partner must spend at least 2v+2 extra ordinary
steps to meet anywhere through time 2K, including the starting point. -/
theorem lag (clear : Clear a) (run : 2^(K+1) ∣ n+1)
    (tri : 3^v ∣ n-a) (pa : a ≤ n) (lt : m < n) (window : t ≤ 2*K)
    (hit : orbit step t n = orbit step j m) : t+2*v+2 ≤ j := by
  let k := (t+1)/2
  have p : t ≤ 2*k := by unfold k; omega
  have q : k ≤ K := by unfold k; omega
  have r := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : k+1 ≤ K+1)) run
  obtain ⟨e,odd⟩ := endpoint r
  obtain ⟨i,h⟩ := Nat.exists_eq_add_of_le p
  rw [h,Returns.travel,hit,← Returns.travel] at e
  obtain ⟨s,w,c⟩ := Periods.contract_to_odd odd _ _ e
  have u := cost clear (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : k ≤ k+1)) r)
    tri pa lt w.symm
  have l := oddSteps_le s m
  omega

/-- A single ordinary clock suffices for every target prime to three.
The starting value may depend on the target. -/
theorem through_class {M : ℕ} (p : 0 < M) (r B : ℕ) :
    ∃ t d, ∀ y, ¬3 ∣ y → ∃ n, B < n ∧ n ≡ r [MOD M] ∧
      orbit shortcut t n = y ∧ orbit step (t+d) n = y := by
  let L := M*(B+2)
  let b := M*(B+1)+r%M
  have q : 0 < L := Nat.mul_pos p (by omega)
  have lo : B < b := by have := Nat.le_mul_of_pos_left (B+1) p; unfold b; omega
  have hi : b < L := by
    unfold b L
    rw [show B+2=B+1+1 by omega,mul_add M (B+1),mul_one]
    exact Nat.add_lt_add_left (Nat.mod_lt _ p) _
  obtain ⟨d,t,_,_,_,g⟩ := Progressions.schedule q
  refine ⟨t,d,fun y u => ?_⟩
  obtain ⟨n,w,e⟩ := g y u b
  have f : b ≡ r [MOD M] := (Nat.mul_add_mod _ _ _).trans (Nat.mod_mod _ _)
  have x : n%L=b := Eq.trans e (Nat.mod_eq_of_lt hi)
  have z := Nat.mod_le n L
  rw [x] at z
  exact ⟨n,lo.trans_le z,(e.of_dvd (dvd_mul_right M (B+2))).trans f,w.1,
    by rw [← w.2,Periods.expand,w.1]⟩

/-- All these finite conditions can be prescribed simultaneously. -/
def Profile (a K v n : ℕ) : Prop :=
  n%32 = 31 ∧ n%9 = a ∧ 2^(K+1) ∣ n+1 ∧ 3^v ∣ n-a ∧
    ∀ m < n, ∀ t ≤ 2*K, ∀ j, orbit step t n = orbit step j m → t+2*v+2 ≤ j

theorem targets (unit : a=1 ∨ a=7) (K v B : ℕ) :
    ∃ t d, ∀ y, ¬3 ∣ y → ∃ n, B < n ∧ Profile a K v n ∧
      orbit shortcut t n = y ∧ orbit step (t+d) n = y := by
  have ca : Clear a := by rcases unit with rfl|rfl; exact one; exact seven
  let M := 2^(K+5)
  let N := 3^(v+2)
  have c : M.Coprime N := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨r,r₂,r₃⟩ := Nat.chineseRemainder c (M-1) a
  have pm : 0 < M := Nat.two_pow_pos _
  have pn : 0 < N := Nat.pow_pos (by decide)
  obtain ⟨t,d,g⟩ := through_class (Nat.mul_pos pm pn) r (B+a)
  refine ⟨t,d,fun y u => ?_⟩
  obtain ⟨n,b,e,good⟩ := g y u
  have f := ((e.of_dvd (dvd_mul_right M N)).trans r₂).add_right 1
  rw [Nat.sub_add_cancel pm] at f
  have even : M ∣ n+1 := Nat.modEq_zero_iff_dvd.mp
    (f.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have bits : 32 ∣ n+1 := Nat.dvd_trans
    (Nat.pow_dvd_pow 2 (by omega : 5 ≤ K+5)) even
  have run : 2^(K+1) ∣ n+1 := Nat.dvd_trans
    (Nat.pow_dvd_pow 2 (by omega : K+1 ≤ K+5)) even
  have tri := ((e.of_dvd (dvd_mul_left N M)).trans r₃).symm
  have tr := (Nat.modEq_iff_dvd' (by omega : a ≤ n)).mp tri
  have w := Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : v ≤ v+2)) tr
  have z : 9 ∣ n-a := Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : 2 ≤ v+2)) tr
  exact ⟨n,by omega,⟨by omega,by omega,run,w,
    fun _ l _ h _ hit => lag ca run w (by omega) l h hit⟩,good⟩

/-- For any delay and both admissible residues modulo nine there
are arbitrarily large convergent starts with this lag. -/
theorem examples (unit : a=1 ∨ a=7) (K v B : ℕ) :
    ∃ n, B < n ∧ Profile a K v n ∧ ReachesOne step n := by
  obtain ⟨t,d,g⟩ := targets unit K v B
  obtain ⟨n,b,p,_,w⟩ := g 1 (by decide)
  exact ⟨n,b,p,t+d,w⟩

/-- Proving convergence on all such starts, even above any fixed
threshold, would prove the original conjecture. -/
theorem criterion (unit : a=1 ∨ a=7) (K v B : ℕ) :
    CollatzConjecture ↔ ∀ n > B, Profile a K v n → ReachesOne step n := by
  refine ⟨fun c n b _ => c n (by omega),?_⟩
  intro all
  apply (Progressions.sufficient (by decide : 0 < 3) 1).mpr
  intro y _ e
  have u : ¬3 ∣ y := by unfold Nat.ModEq at e; omega
  obtain ⟨t,_,g⟩ := targets unit K v B
  obtain ⟨n,b,p,w,_⟩ := g y u
  exact reachesOne_of_shortcut_meeting
    (show orbit shortcut 0 y = orbit shortcut t n from w.symm) (all n b p)

end ConjectureLab.Collatz.UnitRuns
