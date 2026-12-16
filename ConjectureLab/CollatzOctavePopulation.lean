module

public import ConjectureLab.CollatzOctaveReturn
public import ConjectureLab.CollatzOctaveTable

/-!
# More than 23.51 percent of the odd inputs exceed twice the minimum

The return length is 355504839929 ordinary Collatz steps and the
assumed common floor is at least 2^71. The conclusion works at the
actual minimum as well as at every intermediate floor.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

variable {m x : ℕ}

theorem High.octave_population (a : High m x 355504839929) (p : 2^71 ≤ m)
    (e : orbit step 355504839929 x = x) :
    1487445165985 ≤ 46*(largeOdds (2*m) x 355504839929).card := by
  have high : High (2^71) x 355504839929 := fun i hi => p.trans (a i hi)
  obtain ⟨i,b,_,f⟩ := high.low_odd (by decide) (by decide) e
  have q := (a i b.le).trans f.le
  have z := a.octave_windows p q (high.long_counts e) (by decide) e (high.simple_lap e)
    (by decide : 12 ≤ 46) (by decide)
  have t := Octave.table
  omega

theorem High.octave_minimum (a : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) :
    ∃ i < 355504839929, let m := orbit step i x
        m%2 = 1 ∧ High m x 355504839929 ∧
        1487445165985 ≤ 46*(largeOdds (2*m) x 355504839929).card ∧
        2351*137528045312 < 10000*(largeOdds (2*m) x 355504839929).card := by
  obtain ⟨i,b,o,f⟩ := odd_minimum (by decide)
    (fun j hj => (by decide : 1 ≤ 2^71).trans (a j hj)) e
  have z := f.octave_population (a i b.le) e
  exact ⟨i,b,o,f,z,by omega⟩

end ConjectureLab.Collatz.Returns
