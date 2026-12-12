module

public import ConjectureLab.CollatzClockLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzGapBudget

/-!
# Distinct odd frequencies for every period cutoff

Count one point per ratio u/p, even when the period p and odd
count u have a large common divisor. The bound applies directly
to the reduced pairs and does not require a height restriction.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

open Intervals
variable {ι : Type*} {s : Finset ι} {n p u : ι → ℕ} {a b k H : ℕ}

/-- Some least lap has counts (d p,d u) for a positive integer d. -/
def Occurs (p u : ℕ) : Prop :=
  ∃ n d, 0 < d ∧ Lap n (d*p) ∧ oddSteps (d*p) n = d*u

theorem Lap.occurs {m q : ℕ} (h : Lap m q) : Occurs q (oddSteps q m) :=
  ⟨m,1,by decide,by simpa using h,by simp⟩

theorem Lap.reduced {m q : ℕ} (h : Lap m q) :
    let d := Nat.gcd q (oddSteps q m)
    Nat.Coprime (q/d) (oddSteps q m/d) ∧ Occurs (q/d) (oddSteps q m/d) := by
  let d := Nat.gcd q (oddSteps q m)
  have pos : 0 < d := Nat.gcd_pos_of_pos_left _ h.long
  have eq : d * (q/d) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  exact ⟨Nat.coprime_div_gcd_div_gcd pos,m,d,pos,by rwa [eq],
    by rw [eq,Nat.mul_div_cancel' (show d ∣ oddSteps q m from Nat.gcd_dvd_right ..)]⟩

private theorem scaled_gap (d p u : ℕ) : gap (d*p) (d*u) = d * gap p u := by
  unfold gap
  push_cast
  ring

theorem Occurs.pos {q r : ℕ} (h : Occurs q r) : 0 < q ∧ 0 < gap q r := by
  obtain ⟨m,d,dp,c,odd⟩ := h
  have pos := c.positive
  rw [odd,scaled_gap] at pos
  exact ⟨Nat.pos_of_mul_pos_left c.long, pos_of_mul_pos_right pos (by positivity)⟩

private theorem apart {m q d l z r e j : ℕ} (c : Lap m (d*q)) (h : Lap z (e*r))
    (dp : 0 < d) (ep : 0 < e) (odd : oddSteps (d*q) m = d*l)
    (other : oddSteps (e*r) z = e*j) (ne : q*j ≠ l*r) :
    Disjoint (vertices m (d*q)) (vertices z (e*r)) := by
  by_cases eq : d*q = e*r
  · apply disjoint_left.mpr
    intro x hx hy
    have same : d*l = e*j := by
      rw [← odd, ← other, ← c.same_counts hx, ← h.same_counts hy, eq]
    apply ne
    apply Nat.mul_left_cancel (Nat.mul_pos dp ep)
    calc
      _ = (d*q)*(e*j) := by ring
      _ = (e*r)*(d*l) := by rw [eq,same]
      _ = _ := by ring
  exact c.disjoint h eq

theorem heavy_frequencies (hits : ∀ i ∈ s, Occurs (p i) (u i))
    (distinct : DifferentSlopes s p u)
    (large : ∀ i ∈ s, 1 ≤ 2^k * gap (p i) (u i)) :
    (s.card:ℝ) ≤ 171 * rate^k := by
  classical
  have get (i : ι) : ∃ m d, i ∈ s → 0 < d ∧ Lap m (d*p i) ∧ oddSteps (d*p i) m = d*u i := by
    by_cases hi : i ∈ s
    · obtain ⟨m,d,w⟩ := hits i hi
      exact ⟨m,d,fun _ => w⟩
    exact ⟨0,0,fun h => (hi h).elim⟩
  choose m d witness using get
  have sep : (↑s : Set ι).PairwiseDisjoint (fun i => vertices (m i) (d i*p i)) := by
    intro i hi j hj ne
    obtain ⟨di,ci,oi⟩ := witness i hi
    obtain ⟨dj,cj,oj⟩ := witness j hj
    exact apart ci cj di dj oi oj (distinct i hi j hj ne)
  apply count_large_gaps (fun i hi => (witness i hi).2.1) sep k
  intro i hi
  obtain ⟨dp,_,odd⟩ := witness i hi
  rw [odd, scaled_gap]
  have le : (1:ℝ) ≤ d i := by exact_mod_cast dp
  have pos := (hits i hi).pos.2
  exact (large i hi).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left pos.le le) (by positivity))

/-- Use the same scale for the periods, the gap cutoff and the
packing bound. The parameter M equals H^(19/39). -/
theorem frequency_scale (hp : 0 < H) :
    ∃ (k : ℕ) (M : ℝ), 1 ≤ M ∧ M^39 = (H:ℝ)^19 ∧ rate^k ≤ M ∧
      (H:ℝ) * (1 / 2^k) ≤ 2*M := by
  have ho : (1:ℝ) ≤ H := by exact_mod_cast hp
  let Q := Real.exp (Real.log H / 39)
  have qp : 0 < Q := Real.exp_pos _
  have q : 1 ≤ Q := Real.one_le_exp (div_nonneg (Real.log_nonneg ho) (by norm_num))
  have eq : Q^39 = H := by
    unfold Q
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show 39*(Real.log H/39) = Real.log H by ring, Real.exp_log (by positivity)]
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near (one_le_pow₀ (n := 20) q) (by norm_num : (1:ℝ) < 2)
  refine ⟨k,Q^19,one_le_pow₀ q,?_,?_,?_⟩
  · rw [← pow_mul,Nat.mul_comm,pow_mul,eq]
  · have rp := rate_pos
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 20 ≠ 0)).mp
    rw [← pow_mul,Nat.mul_comm k,pow_mul,← pow_mul Q,Nat.mul_comm 19,pow_mul]
    apply (pow_le_pow_left₀ (by positivity) rate_power k).trans
    rw [← pow_mul,Nat.mul_comm 19,pow_mul]
    exact pow_le_pow_left₀ (by positivity) lo 19
  · rw [mul_one_div,div_le_iff₀ (by positivity),← eq]
    rw [pow_succ (2:ℝ) k] at hi
    linarith only [mul_le_mul_of_nonneg_right hi.le (show 0 ≤ Q^19 by positivity),
      show Q^39 = Q^20*Q^19 by ring]


/-- The exponent is below one half for every positive cutoff.
Different cycles with the same odd frequency count only once. -/
theorem frequency_bound (coeff : 0 < a+b) (hp : 0 < H)
    (hits : ∀ i ∈ s, Occurs (p i) (u i))
    (small : ∀ i ∈ s, a*p i+b*u i ≤ H) (distinct : DifferentSlopes s p u) :
    s.card^39 ≤ 188^39 * H^19 := by
  classical
  obtain ⟨k,M,one,root,rateBound,area⟩ := frequency_scale hp
  let large := fun i => 1 ≤ 2^k * gap (p i) (u i)
  let big := s.filter large
  let tiny := s.filter fun i => ¬ large i
  have sub : big ⊆ s := filter_subset _ _
  have sub' : tiny ⊆ s := filter_subset _ _
  have heavy : (big.card:ℝ) ≤ 171*rate^k :=
    heavy_frequencies (fun i hi => hits i (sub hi))
      (fun i hi j hj => distinct i (sub hi) j (sub hj)) (fun _ hi => (mem_filter.mp hi).2)
  have light : (tiny.card:ℝ) ≤ 8*H*(1/2^k)+1 := by
    refine lattice_directions (p := p) (u := u) coeff (by positivity) (by positivity) ?_
      (fun i hi j hj => distinct i (sub' hi) j (sub' hj))
    intro i hi
    have lt := lt_of_not_ge (show ¬ large i from (mem_filter.mp hi).2)
    refine ⟨?_,(hits i (sub' hi)).pos.2,?_⟩
    · unfold clock
      exact_mod_cast small i (sub' hi)
    · rw [le_div_iff₀ (by positivity),mul_comm]
      exact lt.le
  have parts : (s.card:ℝ) = big.card + (tiny.card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := s) large).symm
  have total : (s.card:ℝ) ≤ 188*M := by
    linarith only [one,rateBound,area,heavy,light,parts]
  have power := pow_le_pow_left₀ (by positivity) total 39
  rw [mul_pow,root] at power
  exact_mod_cast power

/-- The same estimate for the set of reduced fractions, represented
as pairs (denominator,numerator). No bound on the unreduced counts
is required here. -/
theorem reduced_pairs (coeff : 0 < a+b) (hp : 0 < H) (t : Finset (ℕ × ℕ))
    (entries : ∀ z ∈ t, Occurs z.1 z.2 ∧ Nat.Coprime z.1 z.2 ∧ a*z.1+b*z.2 ≤ H) :
    t.card^39 ≤ 188^39 * H^19 := by
  apply frequency_bound (p := Prod.fst) (u := Prod.snd) coeff hp
    (fun z hz => (entries z hz).1) (fun z hz => (entries z hz).2.2)
  intro i hi j hj ne eq
  obtain ⟨a,ia,_⟩ := entries i hi
  obtain ⟨_,ja,_⟩ := entries j hj
  have ij : i.1 ∣ j.1 := ia.dvd_of_dvd_mul_left
    (eq ▸ Nat.dvd_mul_right i.1 j.2 : i.1 ∣ i.2*j.1)
  have ji : j.1 ∣ i.1 := ja.dvd_of_dvd_mul_right
    (eq.symm ▸ Nat.dvd_mul_left j.1 i.2 : j.1 ∣ i.1*j.2)
  have same := Nat.dvd_antisymm ij ji
  apply ne
  apply Prod.ext same
  apply Nat.mul_left_cancel a.pos.1
  rw [eq,← same,mul_comm]

end Periods
end ConjectureLab.Collatz
