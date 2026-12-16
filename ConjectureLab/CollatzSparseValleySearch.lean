module

public import ConjectureLab.CollatzSparseValleyLimits
public import ConjectureLab.CollatzSparseValleyOrder
public import ConjectureLab.CollatzSparseValleySieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite search through the surviving binary classes

The elementary version is complete without the interval theorem.
The adaptive version takes the smaller of the two proved exponents.
The period, Farey and descent restrictions are proved separately.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {k b z L p : ℕ}

def bracket (b : ℕ) := Farey.forLength (runLimit b)

theorem bracket_covers (b : ℕ) : (bracket b).Covers (runLimit b) := by
  apply Farey.covers
  unfold runLimit
  exact lt_of_lt_of_le (by omega : 1<296+64*b)
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

def sharpLimit (k b : ℕ) := min (valleyLimit k (runLimit b)) ((bracket b).cutoff k)

theorem Minimum.sharp (e : Minimum z p) (f : RunBound k b)
    (few : ABC.valleys p z ≤ k) :
    p < runLimit b ∧ z < sharpLimit k b ∧
      (k*(bracket b).q ≤ z → oddSteps p z*(bracket b).q=p*(bracket b).a) := by
  have F := bracket_covers b
  have low := e.run_limit f few
  have short := low.trans_le F.span
  exact ⟨low,lt_min (e.valley_limit few low) (e.farey few F.toValid short),
    e.ray few F.toValid short⟩

theorem RunBound.contains (f : RunBound k b) (yes : probe k z = true) :
    z < sharpLimit k b := by
  obtain ⟨gt,p,pp,loop,few,low⟩ := probe_iff.mp yes
  have e : Minimum z p := ⟨by omega,pp,loop,low⟩
  exact (e.sharp f few).2.1

namespace Sieve

def pool (L : ℕ) := (build (Nat.clog 2 L)).2

def accept (k L z : ℕ) := decide (z < L) && probe k z

def search (k L : ℕ) := (pool L).find? (accept k L)

theorem accept_iff : accept k L z = true ↔ z < L ∧ probe k z = true := by
  simp [accept]

theorem accepted_mem (h : accept k L z = true) : z ∈ pool L := by
  obtain ⟨small,yes⟩ := accept_iff.mp h
  obtain ⟨gt,p,pp,loop,_,low⟩ := probe_iff.mp yes
  have e : Minimum z p := ⟨by omega,pp,loop,low⟩
  rw [pool,build_eq]
  exact e.candidate (small.trans_le (Nat.le_pow_clog (by decide) _))

theorem search_hit (h : search k L = some z) :
    z < L ∧ 1 < z ∧ Rejoins k z z := by
  obtain ⟨small,yes⟩ := accept_iff.mp (List.find?_some h)
  exact ⟨small,probe_iff.mp yes⟩

theorem search_none :
    search k L = none ↔ ¬∃ z < L, probe k z = true := by
  rw [search,List.find?_eq_none]
  constructor
  · rintro h ⟨z,lt,yes⟩
    have v := accept_iff.mpr ⟨lt,yes⟩
    exact h z (accepted_mem v) v
  rintro h z _ yes
  exact h ⟨z,accept_iff.mp yes⟩

theorem count_le (L : ℕ) :
    ((pool L).length:ℝ)*(Descent.rate-1) ≤ Descent.rate^Nat.clog 2 L-1 :=
  tested _

theorem count_power (L : ℕ) :
    ((pool L).length:ℝ)*(Descent.rate-1) ≤ (2*(L:ℝ))^Descent.exponent := by
  rcases le_or_gt L 1 with small|large
  · rw [pool,Nat.clog_of_right_le_one small,build]
    simp only [List.length_nil,Nat.cast_zero,zero_mul]
    positivity
  have n := Nat.clog_pos (by decide : 1<2) large
  have a := Nat.pow_pred_clog_lt_self 2 large
  have lo : 2^Nat.clog 2 L ≤ 2*L := by
    have t := Nat.mul_le_mul_left 2 a.le
    rwa [← pow_succ',show (Nat.clog 2 L).pred+1=Nat.clog 2 L from Nat.succ_pred_eq_of_pos n] at t
  apply (count_le L).trans
  apply le_trans (sub_le_self _ zero_le_one)
  rw [← Descent.base_eq,← Real.rpow_mul_natCast (by norm_num),mul_comm,
    Real.rpow_natCast_mul (by norm_num)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast lo) Descent.exponent_pos.le

theorem exhaustive (all : ∀ z, probe k z = true → z < L) :
    Nontrivial k ↔ ∃ z < L, probe k z = true := by
  constructor
  · rintro ⟨x,p,pp,loop,few,high⟩
    have px : 0 < x := zero_lt_one.trans (high 0 (Nat.zero_le _))
    obtain ⟨i,ip,e,h⟩ := rotated px pp loop
    have yes : probe k (orbit shortcut i x) = true :=
      probe_iff.mpr ⟨high _ ip.le,p,pp,e.loop,h.le.trans few,e.least⟩
    exact ⟨_,all _ yes,yes⟩
  rintro ⟨z,_,yes⟩
  exact sound yes

theorem exact (f : RunBound k b) :
    search k (sharpLimit k b) = none ↔ ¬Nontrivial k := by
  rw [search_none,exhaustive (L:=sharpLimit k b) (fun _ => f.contains)]

end Sieve

def elementarySearch (k : ℕ) :=
  Sieve.search k (sharpLimit k (elementaryExponent k))

def adaptiveSearch (k : ℕ) :=
  Sieve.search k (sharpLimit k (jointExponent k))

theorem elementary_exclusion (k : ℕ) : elementarySearch k = none ↔ ¬Nontrivial k :=
  Sieve.exact (elementary_run_bound k)

theorem adaptive_exclusion (input : IntervalInput) (k : ℕ) :
    adaptiveSearch k = none ↔ ¬Nontrivial k :=
  Sieve.exact (joint_run_bound input k)

theorem adaptive_hit (h : adaptiveSearch k = some z) : 1 < z ∧ Rejoins k z z :=
  (Sieve.search_hit h).2

theorem elementary_hit (h : elementarySearch k = some z) : 1 < z ∧ Rejoins k z z :=
  (Sieve.search_hit h).2

theorem adaptive_eq (small : saving k = 0) : adaptiveSearch k = elementarySearch k := by
  have eq : jointExponent k = elementaryExponent k := by
    rw [jointExponent,exponent,ite_eq_left small,min_eq_left (show elementaryExponent k ≤ k from min_le_left _ _)]
  rw [adaptiveSearch,eq]
  rfl

theorem adaptive_small (small : k < 2^57) : adaptiveSearch k = none ↔ ¬Nontrivial k := by
  have h : Nat.log 2 k < 57 := by
    rcases Nat.eq_zero_or_pos k with rfl|pk
    · simp
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.pow_log_le_self 2 pk.ne').trans_lt small)
  rw [adaptive_eq (by unfold saving; dsimp only; omega), elementary_exclusion]

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
