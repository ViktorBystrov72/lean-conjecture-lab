module

public import ConjectureLab.CollatzLadderIncidence

/-!
# The transfer at the first candidate period

The only numerical source assumption is an upper bound on the number
of odd starts up to the given cutoff passing the displayed prefix test.
It is a hypothesis of each conditional statement, never an axiom.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset

variable {m x : ℕ}

namespace Ladder

theorem aggregate (F : ℕ → ℕ) (h : 5*m < 72*2^71) :
    (∑ j ∈ range (62+1), F (min (60*2^71) (cut m 62 j))) =
      22*F (809*m/200) + 31*F (4053*m/1000) + 10*F (513*m/128) := by
  let G := fun j => F (min (60*2^71) (cut m 62 j))
  have a (j : ℕ) (hj : j ∈ range 22) : G j = F (809*m/200) := by
    have := mem_range.mp hj
    unfold G
    congr 1
    rw [cut,ite_eq_right (by omega),ite_eq_right (by omega),min_eq_right (by omega)]
  have b (j : ℕ) (hj : j ∈ range 31) : G (22+j) = F (4053*m/1000) := by
    have := mem_range.mp hj
    unfold G
    congr 1
    rw [cut,ite_eq_right (by omega),ite_eq_left (by omega),min_eq_right (by omega)]
  have c (j : ℕ) (hj : j ∈ range 10) : G (22+31+j) = F (513*m/128) := by
    have := mem_range.mp hj
    unfold G
    congr 1
    rw [cut,ite_eq_left (by omega),min_eq_right (by omega)]
  change (∑ j ∈ range (22+31+10), G j) = _
  rw [sum_range_add G (22+31) 10,sum_range_add G 22 31,
    sum_congr rfl a,sum_congr rfl b,sum_congr rfl c]
  simp only [sum_const,card_range,smul_eq_mul]

end Ladder

theorem High.ladder_weighted (a : High m x 355504839929) (p : 2^71 ≤ m)
    (e : orbit step 355504839929 x = x) :
    137528045312 ≤ (Ladder.sources 62 (60*2^71)).card +
      (22*(largeOdds (809*m/200) x 355504839929).card +
       31*(largeOdds (4053*m/1000) x 355504839929).card +
       10*(largeOdds (513*m/128) x 355504839929).card) := by
  have high : High (2^71) x 355504839929 := fun i hi => p.trans (a i hi)
  have v := a.ladder_windows p (high.long_counts e) (by decide) e (high.simple_lap e)
    (by decide : 62 ≤ 74) (60*2^71)
  exact v.trans_eq (congrArg (fun c => (Ladder.sources 62 (60*2^71)).card + c)
    (Ladder.aggregate (fun q => (largeOdds q x 355504839929).card) (a.ladder_floor p e)))

theorem High.ladder_62 (a : High m x 355504839929) (p : 2^71 ≤ m)
    (e : orbit step 355504839929 x = x)
    (source : (Ladder.sources 62 (60*2^71)).card ≤ 23372382138) :
    1800000000 < (largeOdds (513*m/128) x 355504839929).card := by
  have v := a.ladder_weighted p e
  have l (q : ℕ) (h : 513*m/128 ≤ q) :
      (largeOdds q x 355504839929).card ≤ (largeOdds (513*m/128) x 355504839929).card := by
    apply card_le_card
    apply image_mono
    intro i hi
    obtain ⟨u,o,w⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨u,o,h.trans_lt w⟩
  have b := l (809*m/200) (by omega)
  have c := l (4053*m/1000) (by omega)
  omega

theorem High.ladder_60 (a : High m x 355504839929) (p : 2^71 ≤ m)
    (e : orbit step 355504839929 x = x)
    (source : (Ladder.sources 60 (60*2^71)).card ≤ 64475343578) :
    1190000000 < (largeOdds (4*m) x 355504839929).card := by
  have high : High (2^71) x 355504839929 := fun i hi => p.trans (a i hi)
  have v := a.ladder_population p (high.long_counts e) (by decide) e (high.simple_lap e)
    (by decide : 60 ≤ 74) (by have := a.ladder_floor p e; omega : 4*m ≤ 60*2^71)
  omega

theorem High.ladder_minimum (a : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x)
    (source : (Ladder.sources 62 (60*2^71)).card ≤ 23372382138) :
    ∃ i < 355504839929, let m := orbit step i x
        m%2 = 1 ∧ High m x 355504839929 ∧ 5*m < 72*2^71 ∧
        1487445165985 ≤ 46*(largeOdds (2*m) x 355504839929).card ∧
        1800000000 < (largeOdds (513*m/128) x 355504839929).card := by
  obtain ⟨i,b,o,f,d,_⟩ := a.octave_minimum e
  exact ⟨i,b,o,f,f.ladder_floor (a i b.le) e,d,f.ladder_62 (a i b.le) e source⟩

end ConjectureLab.Collatz.Returns
