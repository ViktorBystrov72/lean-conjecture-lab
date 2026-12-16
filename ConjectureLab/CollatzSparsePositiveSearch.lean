module

public import ConjectureLab.CollatzSparsePositiveReturn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite decision procedure for cycles of bounded valley count

A successful probe and the soundness of the search do not need an
analytic input. Completeness of the finite cutoff uses the published
interval theorem. The same upper bound on the size of arithmetic
operands holds for successful and unsuccessful branches.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {x y z n k p i t d : ℕ}

/-- Any positive-time closed walk avoiding 1. Its period need not be
least, and its base point need not be the minimum. -/
def Nontrivial (k : ℕ) : Prop :=
  ∃ x p, 0 < p ∧ orbit shortcut p x=x ∧ ABC.valleys p x ≤ k ∧
    ∀ i ≤ p, 1 < orbit shortcut i x

def inspect (k : ℕ) : ℕ → Option ℕ
  | 0 => none
  | n+1 => if probe k n then some n else inspect k n

def findCycle (k : ℕ) : Option ℕ := inspect k (minimumLimit k)

theorem inspect_some (hit : inspect k n = some z) : z<n ∧ probe k z = true := by
  induction n with
  | zero => simp [inspect] at hit
  | succ n ih =>
    rw [inspect] at hit
    split at hit
    next good =>
      have eq := Option.some.inj hit
      subst z
      exact ⟨Nat.lt_succ_self _,good⟩
    obtain ⟨lt,u⟩ := ih hit
    exact ⟨lt.trans (Nat.lt_succ_self _),u⟩

theorem inspect_none :
    inspect k n = none ↔ ¬∃ z<n, probe k z = true := by
  induction n with
  | zero => simp [inspect]
  | succ n ih =>
    rw [inspect]
    split
    next good =>
      exact iff_of_false (by simp) (fun h => h ⟨n,Nat.lt_succ_self _,good⟩)
    next miss =>
      rw [ih]
      constructor
      · rintro h ⟨z,lt,yes⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with lo|rfl
        · exact h ⟨z,lo,yes⟩
        exact miss yes
      rintro h ⟨z,lt,yes⟩
      exact h ⟨z,lt.trans (Nat.lt_succ_self n),yes⟩

theorem sound (hit : probe k z = true) : Nontrivial k := by
  obtain ⟨gt,p,pp,loop,few,low⟩ := probe_iff.mp hit
  exact ⟨z,p,pp,loop,few,fun i le => gt.trans_le (low i le)⟩

theorem findCycle_hit (hit : findCycle k = some z) : 1 < z ∧ Rejoins k z z :=
  probe_iff.mp (inspect_some hit).2

theorem findCycle_sound (hit : findCycle k = some z) : Nontrivial k :=
  sound (inspect_some hit).2

theorem candidate_lt (input : IntervalInput) (hit : probe k z = true) :
    z < minimumLimit k := by
  obtain ⟨gt,p,pp,loop,few,low⟩ := probe_iff.mp hit
  have e : Minimum z p := ⟨by omega,pp,loop,low⟩
  exact e.small.trans_le (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (e.period input few).le _))

theorem nontrivial_iff (input : IntervalInput) :
    Nontrivial k ↔ ∃ z < minimumLimit k, probe k z = true := by
  constructor
  · rintro ⟨x,p,pp,loop,few,high⟩
    have px : 0 < x := zero_lt_one.trans (high 0 (Nat.zero_le _))
    obtain ⟨i,ip,e,h⟩ := rotated px pp loop
    have yes : probe k (orbit shortcut i x) = true :=
      probe_iff.mpr ⟨high _ ip.le,p,pp,e.loop,h.le.trans few,e.least⟩
    exact ⟨_,candidate_lt input yes,yes⟩
  rintro ⟨z,_,yes⟩
  exact sound yes

theorem findCycle_none (input : IntervalInput) :
    findCycle k = none ↔ ¬Nontrivial k := by
  rw [findCycle,inspect_none,nontrivial_iff input]

def candidateBits (k : ℕ) := 148+32*exponent k

theorem periodLimit_eq (k : ℕ) : periodLimit k = 2 * budget (candidateBits k) k := by
  unfold periodLimit budget candidateBits
  ring

theorem minimumLimit_le (k : ℕ) : minimumLimit k ≤ 2^candidateBits k := by
  let b := exponent k
  have h : b+1 ≤ 2^b := Nat.lt_two_pow_self
  have l : 296+64*b ≤ 2^9*2^b := by norm_num; omega
  have p : periodLimit k ≤ 2^(9+2*b) := by
    refine (Nat.mul_le_mul_right (2^b) l).trans_eq ?_
    rw [← pow_add,← pow_add]
    congr 1
    omega
  refine (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left p 16)).trans_eq ?_
  rw [show (16:ℕ)=2^4 by decide,← pow_mul,← pow_add]
  congr 1
  unfold candidateBits b
  norm_num
  omega

theorem probe_sizes (input : IntervalInput) (odd : z%2=1) (small : z < minimumLimit k)
    (v : Visit z i y t d) (few : i ≤ k) :
    y < 2^budget (candidateBits k) k ∧ t < periodLimit k ∧
      (i<k → y≠1 → powerThree (trailing (y+1))*oddPart (y+1) ≤
        2^budget (candidateBits k) k) := by
  have size := small.trans_le (minimumLimit_le k)
  have f := v.sizes input odd size few
  rw [periodLimit_eq]
  exact ⟨f.1,lt_of_le_of_lt (Nat.le_add_right _ _) f.2.2.1,
    fun lt live => v.product input odd size lt live⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
