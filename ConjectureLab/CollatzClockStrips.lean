module

public import ConjectureLab.CollatzFrequencies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# What can obstruct a square-root bound on all windows?

If there are more than 203 H^(19/39) different readings in a
window of width H, the pairs outside a small exceptional set lie
on a single line. For an initial interval the line passes through
zero, leaving only one possible ratio of odd count to period.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

open Intervals

variable {ι : Type*} {s : Finset ι} {n p u : ι → ℕ} {a b H A : ℕ}

theorem Lap.odd_pos {m q : ℕ} (h : Lap m q) : 0 < oddSteps q m := by
  by_contra! small
  have eq := (shortcut_digit_split q m).2.2
  rw [h.loop,show oddSteps q m = 0 by omega,pow_zero,Nat.div_one] at eq
  have gt : 1 < 2^q := one_lt_pow₀ (by decide) h.long.ne'
  exact (Nat.div_lt_self h.pos gt).ne eq

theorem Lap.reading_pos {m q : ℕ} (h : Lap m q) (coeff : 0 < a+b) :
    0 < a*q + b*oddSteps q m := by
  rcases Nat.eq_zero_or_pos a with zero | pa
  · have pb : 0 < b := by omega
    exact Nat.add_pos_right _ (Nat.mul_pos pb h.odd_pos)
  exact Nat.add_pos_left (Nat.mul_pos pa h.long) _

/-- One chosen witness for each different reading. -/
structure ClockSample (s : Finset ι) (n p u : ι → ℕ) (a b : ℕ) : Prop where
  laps : ∀ i ∈ s, Lap (n i) (p i)
  counts : ∀ i ∈ s, oddSteps (p i) (n i) = u i
  unique : Set.InjOn (clock a b p u) ↑s

theorem samples_exist {w : Finset ℕ} (hits : ∀ i ∈ w, Reading a b i) :
    ∃ n p u : ℕ → ℕ, ClockSample w n p u a b ∧ ∀ i ∈ w, i = a*p i+b*u i := by
  classical
  have get (i : ℕ) : ∃ n p, i ∈ w → Lap n p ∧ i = a*p+b*oddSteps p n := by
    by_cases hi : i ∈ w
    · obtain ⟨n,p,data⟩ := hits i hi
      exact ⟨n,p,fun _ => data⟩
    exact ⟨0,0,fun h => (hi h).elim⟩
  choose n p witness using get
  refine ⟨n,p,fun i => oddSteps (p i) (n i),
    ⟨fun i hi => (witness i hi).1,fun _ _ => rfl,?_⟩,fun i hi => (witness i hi).2⟩
  intro i hi j hj eq
  rw [(witness i hi).2,(witness j hj).2]
  unfold clock at eq
  exact_mod_cast eq

theorem ClockSample.split (c : ClockSample s n p u a b) (k : ℕ) :
    ∃ t ⊆ s, (s.card:ℝ) ≤ 171*rate^k+t.card ∧
      (∀ i ∈ t, 0 < gap (p i) (u i) ∧ gap (p i) (u i) ≤ 1/2^k) := by
  classical
  let large := fun i => 1 ≤ 2^k * gap (p i) (u i)
  let big := s.filter large
  have sub : big ⊆ s := filter_subset _ _
  have sep : (↑big : Set ι).PairwiseDisjoint (fun i => vertices (n i) (p i)) := by
    intro i hi j hj ne
    apply (c.laps i (sub hi)).exclusive (a := a) (b := b) (c.laps j (sub hj))
    rw [c.counts i (sub hi), c.counts j (sub hj)]
    exact fun eq => ne (c.unique (sub hi) (sub hj) (by unfold clock; rw [eq]))
  have heavy := count_large_gaps (fun i hi => c.laps i (sub hi)) sep k (by
    intro i hi
    rw [c.counts i (sub hi)]
    exact (mem_filter.mp hi).2)
  refine ⟨s.filter (fun i => ¬large i),filter_subset _ _,?_,?_⟩
  · rw [← card_filter_add_card_filter_not (s := s) large,Nat.cast_add]
    exact add_le_add heavy le_rfl
  · intro i hi
    obtain ⟨mem,low⟩ := mem_filter.mp hi
    constructor
    · rw [← c.counts i mem]
      exact (c.laps i mem).positive
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (lt_of_not_ge low).le

private theorem power_count {M : ℝ} {L C : ℕ}
    (root : M^39 = (H:ℝ)^19) (h : (L:ℝ) ≤ C*M) :
    L^39 ≤ C^39 * H^19 := by
  have power := pow_le_pow_left₀ (by positivity) h 39
  rw [mul_pow,root] at power
  exact_mod_cast power


/-- Uniform in the location A. The small set and the line may depend
on the window and on the choice of a lap for each reading. -/
theorem ClockSample.window (c : ClockSample s n p u a b)
    (coeff : 0 < a+b) (hp : 0 < H)
    (window : ∀ i ∈ s, A ≤ a*p i+b*u i ∧ a*p i+b*u i < A+H) :
    s.card^39 ≤ 203^39 * H^19 ∨
      ∃ t ⊆ s, (s.card-t.card)^39 ≤ 171^39 * H^19 ∧ Collinear t p u := by
  obtain ⟨k,M,_,root,rateBound,area⟩ := frequency_scale hp
  obtain ⟨t,sub,cnt,small⟩ := c.split k
  have box (i : ι) (hi : i ∈ t) :
      (A:ℝ) ≤ clock a b p u i ∧ clock a b p u i ≤ (A:ℝ)+H ∧
      0 ≤ gap (p i) (u i) ∧ gap (p i) (u i) ≤ 1/2^k := by
    obtain ⟨lo,up⟩ := window i (sub hi)
    have w := small i hi
    refine ⟨?_,?_,w.1.le,w.2⟩ <;> unfold clock
    · exact_mod_cast lo
    · exact_mod_cast up.le
  rcases lattice_strip coeff (by positivity) (by positivity) box (c.unique.mono sub) with b | line
  · left
    apply power_count root (C := 203)
    push_cast
    linarith only [cnt,b,area,rateBound]
  right
  refine ⟨t,sub,?_,line⟩
  apply power_count root (C := 171)
  rw [Nat.cast_sub (card_le_card sub)]
  push_cast
  linarith only [cnt,rateBound]

/-- For the initial interval only one frequency can account for
a count beyond the first bound. -/
theorem ClockSample.initial (c : ClockSample s n p u a b)
    (coeff : 0 < a+b) (hp : 0 < H)
    (small : ∀ i ∈ s, a*p i+b*u i ≤ H) :
    s.card^39 ≤ 203^39 * H^19 ∨
      ∃ t ⊆ s, (s.card-t.card)^39 ≤ 171^39 * H^19 ∧
        ∀ i ∈ t, ∀ j ∈ t, p i * u j = u i * p j := by
  obtain ⟨k,M,_,root,rateBound,area⟩ := frequency_scale hp
  obtain ⟨t,sub,cnt,light⟩ := c.split k
  have box (i : ι) (hi : i ∈ t) :
      0 < clock a b p u i ∧ clock a b p u i ≤ (H:ℝ) ∧
      0 ≤ gap (p i) (u i) ∧ gap (p i) (u i) ≤ 1/2^k := by
    have pos := (c.laps i (sub hi)).reading_pos coeff
    rw [c.counts i (sub hi)] at pos
    have w := light i hi
    refine ⟨?_,?_,w.1.le,w.2⟩ <;> unfold clock
    · exact_mod_cast pos
    · exact_mod_cast small i (sub hi)
  rcases lattice_cone coeff (by positivity) (by positivity) box (c.unique.mono sub) with b | line
  · left
    apply power_count root (C := 203)
    push_cast
    linarith only [cnt,b,area,rateBound]
  right
  refine ⟨t,sub,?_,line⟩
  apply power_count root (C := 171)
  rw [Nat.cast_sub (card_le_card sub)]
  push_cast
  linarith only [cnt,rateBound]


private theorem same_gcd {p u q v : ℕ} (pos : 0 < p) (cross : p*v = u*q)
    (eq : p.gcd u = q.gcd v) : p = q ∧ u = v := by
  have gp := Nat.gcd_pos_of_pos_left u pos
  have same : p * p.gcd u = q * p.gcd u := by
    calc
      _ = Nat.gcd (p*q) (p*v) := by rw [eq, Nat.gcd_mul_left]
      _ = Nat.gcd (q*p) (q*u) := by rw [cross, Nat.mul_comm p q, Nat.mul_comm u q]
      _ = q * p.gcd u := by rw [Nat.gcd_mul_left]
  have pq := Nat.mul_right_cancel gp same
  subst q
  rw [Nat.mul_comm u p] at cross
  exact ⟨rfl,(Nat.mul_left_cancel pos cross).symm⟩

/-- A restriction on the common divisor, even one that grows with H,
limits the cost of the single remaining frequency to an additive term. -/
theorem ClockSample.bounded_gcd (c : ClockSample s n p u a b) {D : ℕ}
    (coeff : 0 < a+b) (hp : 0 < H) (small : ∀ i ∈ s, a*p i+b*u i ≤ H)
    (cap : ∀ i ∈ s, Nat.gcd (p i) (u i) ≤ D) :
    s.card^39 ≤ 203^39 * H^19 ∨ (s.card-D)^39 ≤ 171^39 * H^19 := by
  classical
  rcases c.initial coeff hp small with good | ⟨t,sub,cost,same⟩
  · exact .inl good
  right
  let key := fun i => Nat.gcd (p i) (u i)-1
  have maps : Set.MapsTo key ↑t ↑(range D) := by
    intro i hi
    have pos := Nat.gcd_pos_of_pos_left (u i) (c.laps i (sub hi)).long
    have := cap i (sub hi)
    exact mem_range.mpr (by unfold key; omega)
  have inj : Set.InjOn key ↑t := by
    intro i hi j hj eq
    have l := (c.laps i (sub hi)).long
    have lp := Nat.gcd_pos_of_pos_left (u i) l
    have rp := Nat.gcd_pos_of_pos_left (u j) (c.laps j (sub hj)).long
    unfold key at eq
    obtain ⟨pEq,uEq⟩ := same_gcd l (same i hi j hj) (by omega)
    exact c.unique (sub hi) (sub hj) (by unfold clock; rw [pEq,uEq])
  have b := card_le_card_of_injOn key maps inj
  rw [card_range] at b
  exact (Nat.pow_le_pow_left (show s.card-D ≤ s.card-t.card by omega) 39).trans cost

end Periods
end ConjectureLab.Collatz
