module

public import ConjectureLab.CollatzQueryOptimal

/-!
# Where a missed pair must occur

An odd input on a nonterminating orbit is at least 16384. This gives
a small relative error for each of the three restored steps, uniformly
even if the trajectory contains a cycle.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Partners Savings Delays

variable {x z k D B : ℕ}

theorem miss_growth (p : 0 < x) (m : ¬ ReachesOne step x) (k : ℕ) :
    16384*orbit grow (k+1) x ≤ 49153*orbit grow k x := by
  obtain ⟨t,y,r⟩ := read_exists p k
  have u := ResidueBounds.miss_large p m t
  rw [(Frontier.path_to_odd p r.1 r.2).1] at u
  rw [Minima.read_step r,r.1,mul_left_comm 16384,mul_left_comm 49153]
  exact Nat.mul_le_mul_left _ (by omega)

theorem miss_local (p : 0 < x) (m : ¬ ReachesOne step x)
    (q : 0 < z) (n : ¬ ReachesOne step z)
    (e : orbit grow 3 z = 2^11*orbit grow 1 x) :
    227541*x < 1000*z ∧ 1000*z < 227561*x := by
  have a := miss_growth p m 0
  have b := miss_growth q n 0
  have c := miss_growth q n 1
  have g := miss_growth q n 2
  have d := grow_lower x 1
  have h := grow_lower z 3
  rw [orbit] at a b
  norm_num at a b c g d h e
  omega

theorem miss_intervals (p : 0 < x) (m : ¬ ReachesOne step x)
    {M : ℕ} (v : 0 < M) (r L B : ℕ) :
    ∃ z, B ≤ z ∧ 0 < z ∧ z ≡ r [MOD M] ∧ ∀ i ≤ L, ¬ ReachesOne step (z+i) := by
  obtain ⟨t,d,f,_,_,c⟩ := copies v r L
  have u := Nat.mul_pos (Nat.two_pow_pos B) p
  have b : B ≤ 2^B*x := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ p)
  have n : ¬ ReachesOne step (2^B*x) := fun w => m ((power_translation B x).reaches.mpr w)
  exact ⟨_,b.trans (c.lower u),u.trans_le (c.lower u),c.residue u,fun _ h => c.miss u n h⟩

theorem gaps_iff : CollatzConjecture ↔
    ∃ L B, ∀ z : ℕ, B ≤ z → 0 < z → ∃ i ≤ L, ReachesOne step (z+i) := by
  refine ⟨fun h => ⟨0,0,fun z _ p => ⟨0,le_rfl,h z p⟩⟩,?_⟩
  rintro ⟨L,B,h⟩ x p
  by_contra m
  obtain ⟨z,b,q,_,n⟩ := miss_intervals p m (by decide : 0 < 1) 0 L B
  obtain ⟨i,a,w⟩ := h z b q
  exact n i a w

open Classical in
noncomputable def misses (X : ℕ) := (Icc 1 X).filter fun x => ¬ReachesOne step x

open Classical in
noncomputable def twins (X : ℕ) := (misses X).filter fun x =>
  x%8=4 ∧ x+1 ≤ X ∧ ¬ ReachesOne step (x+1) ∧ 2^11 ∣ orbit grow 3 x

theorem mem_misses : x ∈ misses B ↔ 0 < x ∧ x ≤ B ∧ ¬ ReachesOne step x := by
  classical
  rw [misses,mem_filter,mem_Icc]
  exact and_assoc

theorem twins_lower (X : ℕ) : (misses X).card ≤ (twins (228*X)).card := by
  classical
  obtain ⟨f,c,h⟩ := thirteen
  apply card_le_card_of_injOn f
  · intro x a
    obtain ⟨p,u,m⟩ := mem_misses.mp a
    have q := p.trans_le (c.lower p)
    have z := c.miss p m (by decide : 0 ≤ 1)
    have n := c.miss p m (by decide : 1 ≤ 1)
    have e := (h _ p).2.2.2 1 le_rfl
    have b := (miss_local p m (Nat.succ_pos _) n e).2
    exact mem_filter.mpr ⟨mem_misses.mpr ⟨q,by omega,z⟩,(h _ p).1,by omega,n,
      ⟨_,(h _ p).2.2.2 0 (by decide)⟩⟩
  intro x a y b
  exact c.inj (mem_misses.mp a).1 (mem_misses.mp b).1

end ConjectureLab.Collatz.Census
