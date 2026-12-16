import RemoteGapCount
import Mathlib.Algebra.Order.Floor.Ring

/-!
# A computable inverse with an explicit error

The target volume is r*(M+1)^3. Search the finite set of gaps k/n
with k between zero and n*K. The comparison with the integer graph
need not be monotone. A successful comparison can overstate the
critical gap only by the known rescaling of the corridor.
-/

namespace OrourkeSofa.Remote.Inverse

open Set Frontier Padded GapCount

def check (r : ℚ) (n k : ℕ) :=
  k = 0 ∨ ((k:ℚ)/n+1)^3*r ≤ estimate ((k:ℚ)/n) n

instance (r : ℚ) (n k : ℕ) : Decidable (check r n k) := by unfold check; infer_instance

def last (r : ℚ) (n K : ℕ) := Nat.findGreatest (check r n) (n*K)
def sample (r : ℚ) (n K : ℕ) := (last r n K : ℚ) / n

noncomputable section

variable {n K k : ℕ} {M r : ℚ}

theorem complete (hn : 0 < n) (hm : 0 < (M:ℝ)) (hr : 0 < (r:ℝ))
    (h : (M:ℝ) ≤ Frontier.critical r) :
    (M+1)^3*r ≤ estimate M n := by
  obtain ⟨v,hv,i⟩ := (at_least hr hm).mpr h
  have e := i.trans (((LeftLimit.maximum hm).1.2 hv).trans (GapCount.upper hn hm))
  exact_mod_cast e

theorem sound (hn : 0 < n) (hm : 0 < (M:ℝ)) (hr : 0 < (r:ℝ))
    (h : (M+1)^3*r ≤ estimate M n) : Padded.gap M n ≤ Frontier.critical r := by
  rcases le_or_gt (Padded.gap M n) 0 with e|e
  · exact e.trans (nonneg hr)
  have l := GapCount.lower hn hm e
  refine (at_least hr e).mp ⟨_,ordinary_sub _ l,?_⟩
  have eq : Padded.gap M n + 1 = (Padded.width n)⁻¹*((M:ℝ)+1) := by
    rw [Padded.gap,sub_add_cancel,div_eq_inv_mul]
  have i : ((M:ℝ)+1)^3*(r:ℝ) ≤ (estimate M n : ℝ) := by exact_mod_cast h
  have p := zero_lt_one.trans (cost hn).2
  rw [eq,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left i (by positivity)

theorem bound (hr : 0 < (r:ℝ)) (hk : 0 < K) (cap : 48 < ((K:ℚ)+1)^3*r) :
    Frontier.critical r ≤ (K:ℝ) := by
  have pos : 0 < (((K:ℚ)):ℝ) := by exact_mod_cast hk
  by_contra! h
  have e := complete (n:=1) (by decide) pos hr (by simpa using h.le)
  have a : (estimate (K:ℚ) 1 : ℝ) ≤ 48 := GapCount.cap (by decide) _
  exact (cap.trans_le e).not_ge (by exact_mod_cast a)

theorem sample_le (r : ℚ) (hn : 0 < n) (K : ℕ) : (sample r n K : ℝ) ≤ K := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : last r n K ≤ n*K := Nat.findGreatest_le _
  rw [sample,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,div_le_iff₀ p,mul_comm]
  exact_mod_cast h

theorem low (hr : 0 < (r:ℝ)) (hn : 0 < n) (K : ℕ) :
    Padded.gap (sample r n K) n ≤ Frontier.critical r := by
  have h : check r n (last r n K) :=
    Nat.findGreatest_spec (P:=check r n) (Nat.zero_le _) (Or.inl rfl)
  rcases h with zero|ok
  · have e : (sample r n K:ℝ) = 0 := by simp [sample,zero]
    have p := (cost hn).2
    rw [e,Padded.gap,zero_add]
    exact (sub_nonpos.mpr ((div_le_one (zero_lt_one.trans p)).mpr p.le)).trans (nonneg hr)
  · by_cases z : last r n K = 0
    · have p := (cost hn).2
      simp only [sample,z,Nat.cast_zero,zero_div,Rat.cast_zero,Padded.gap,zero_add]
      exact (sub_nonpos.mpr ((div_le_one (zero_lt_one.trans p)).mpr p.le)).trans (nonneg hr)
    have k := Nat.pos_of_ne_zero z
    have m : 0 < (sample r n K:ℝ) := by unfold sample; positivity
    exact sound (M:=sample r n K) (r:=r) hn m hr ok

theorem high (hr : 0 < (r:ℝ)) (hn : 0 < n) (h : Frontier.critical r ≤ (K:ℝ)) :
    Frontier.critical r ≤ (sample r n K:ℝ)+1/n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  let x := (n:ℝ)*Frontier.critical r
  let j := ⌊x⌋₊
  have d : (j:ℝ) ≤ x := Nat.floor_le (mul_nonneg p.le (nonneg hr))
  have e : j ≤ n*K := by
    have k := d.trans (mul_le_mul_of_nonneg_left h p.le)
    exact_mod_cast k
  have test : check r n j := by
    rcases Nat.eq_zero_or_pos j with z|z
    · exact Or.inl z
    right
    have m : 0 < ((((j:ℚ)/n) : ℚ):ℝ) := by positivity
    refine complete (r:=r) (M:=(j:ℚ)/n) hn m hr ?_
    rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,div_le_iff₀ p,mul_comm]
    exact d
  have a : (j:ℝ) ≤ last r n K := by
    exact_mod_cast (Nat.le_findGreatest e test : j ≤ last r n K)
  have b : x < (j:ℝ)+1 := Nat.lt_floor_add_one x
  rw [sample,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,← add_div,le_div_iff₀ p,mul_comm]
  exact b.le.trans (add_le_add a le_rfl)

theorem enclosure (hr : 0 < (r:ℝ)) (hn : 0 < n) (hk : 0 < K)
    (c : 48 < ((K:ℚ)+1)^3*r) :
    |(sample r n K:ℝ)-Frontier.critical r| ≤ 16*((K:ℝ)+1)/n := by
  have t := bound hr hk c
  have a := low hr hn K
  have b := high hr hn t
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Padded.gap,sub_le_iff_le_add,div_le_iff₀ (zero_lt_one.trans (cost hn).2),(cost hn).1] at a
  rw [abs_le]
  constructor
  · have le : 1/(n:ℝ) ≤ 16*((K:ℝ)+1)/n := by gcongr; linarith
    linarith
  · have eq : (Frontier.critical r+1)*(1+16/n) =
        Frontier.critical r+1+16*(Frontier.critical r+1)/n := by ring
    have le : 16*(Frontier.critical r+1)/n ≤ 16*((K:ℝ)+1)/n := by gcongr
    linarith

#print axioms complete
#print axioms sound
#print axioms bound
#print axioms sample_le
#print axioms low
#print axioms high
#print axioms enclosure

end
end OrourkeSofa.Remote.Inverse
