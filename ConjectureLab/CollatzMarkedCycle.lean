module

public import ConjectureLab.CollatzMarkedParity
public import ConjectureLab.CollatzHeads

/-!
# A finite test for repetition and a semidecision procedure for bounded orbits

A single window anchored at the budget detects any repeat up to that
budget. Doubling either returns the first ordinary time, proves a
nontrivial cycle, or runs forever precisely on an escaping orbit.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Marked

open Bernstein Partners Delays

variable {x y i j k l n m t d a b B D : ℕ}

/-- A direct executable specification. The packed version implements
the same comparisons by one correlation with the final window. -/
def repeatTest (x B : ℕ) : Bool :=
  let w := text x B
  (List.range B).any fun i =>
    (List.range (width x B)).all fun j => w[i+j]? == w[B+j]?

theorem repeatTest_iff (x B : ℕ) :
    repeatTest x B = true ↔ ∃ i < B, orbit shortcut i x = orbit shortcut B x := by
  simp only [repeatTest,List.any_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq]
  exact exists_congr fun i => and_congr_right fun h => sameWindow_iff x h.le

theorem repeat_through (x B : ℕ) :
    repeatTest x B = true ↔
      ∃ a b, a < b ∧ b ≤ B ∧ orbit shortcut a x = orbit shortcut b x := by
  rw [repeatTest_iff]
  refine ⟨fun ⟨i,h,e⟩ => ⟨i,B,h,le_rfl,e⟩,?_⟩
  rintro ⟨a,b,l,u,e⟩
  refine ⟨a+(B-b),by omega,?_⟩
  rw [shortcut_orbit_add,e,← shortcut_orbit_add,Nat.add_sub_of_le u]

theorem repeat_eventually (x : ℕ) :
    (∃ j, repeatTest x (2^j) = true) ↔ ¬InjectiveOrbit x := by
  constructor
  · rintro ⟨j,h⟩ inj
    obtain ⟨i,l,e⟩ := (repeatTest_iff _ _).mp h
    exact l.ne (inj e)
  intro h
  obtain ⟨i,k,l,e⟩ := (repeated_iff_cycle x).mp h
  rw [← shortcut_orbit_add] at e
  exact ⟨Nat.clog 2 (i+k),(repeat_through _ _).mpr
    ⟨i,i+k,by omega,Nat.le_pow_clog (by decide) _,e.symm⟩⟩

/-- A repeated terminal state above 2 lies on a nontrivial cycle. -/
def abnormal (x j : ℕ) : Bool :=
  repeatTest x (2^j) && decide (2 < (evaluate j x).value)

theorem abnormal_iff (x j : ℕ) :
    abnormal x j = true ↔ repeatTest x (2^j) = true ∧ 2 < orbit shortcut (2^j) x := by
  simp only [abnormal,Bool.and_eq_true,decide_eq_true_eq,(evaluate_valid j x).lastValue]

theorem abnormal_loop (h : abnormal x j = true) :
    let y := (evaluate j x).value
    2 < y ∧ ∃ p, 0 < p ∧ p ≤ 2^j ∧ orbit shortcut p y = y ∧
      orbit step (p+oddSteps p y) y = y ∧ ¬ReachesOne step y := by
  obtain ⟨r,l⟩ := (abnormal_iff _ _).mp h
  obtain ⟨i,v,e⟩ := (repeatTest_iff _ _).mp r
  dsimp only
  rw [← (evaluate_valid j x).lastValue]
  let p := 2^j-i
  let y := orbit shortcut (2^j) x
  have a : 0 < p := by unfold p; omega
  have b : orbit shortcut p y = y := by
    unfold y
    rw [← e,← shortcut_orbit_add,show i+p=2^j by unfold p; omega]
    exact e.symm
  obtain ⟨w,t,c⟩ := path_exact.mp (show Path p (oddSteps p y) y y from ⟨b,rfl⟩)
  exact ⟨l,p,a,Nat.sub_le _ _,b,Delays.cycle_test l a t c⟩

theorem small_reaches (pos : 0 < x) (l : orbit shortcut i x ≤ 2) :
    ReachesOne step x := by
  apply (reachesOne_iff_shortcut _).mpr
  have p := shortcut_positive pos i
  rcases (show orbit shortcut i x = 1 ∨ orbit shortcut i x = 2 by omega) with h|h
  · exact ⟨i,h⟩
  exact ⟨i+1,by rw [shortcut_orbit_add,h]; rfl⟩

theorem abnormal_no_hit (pos : 0 < x) (h : abnormal x j = true) :
    ¬ReachesOne step x := by
  obtain ⟨r,l⟩ := (abnormal_iff _ _).mp h
  obtain ⟨i,v,e⟩ := (repeatTest_iff _ _).mp r
  intro hit
  obtain ⟨t,d,c⟩ := exists_clock pos hit
  rcases le_total t (2^j) with u|u
  · exact l.not_ge (c.late u)
  exact c.distinct v u e

theorem abnormal_eventually (pos : 0 < x) :
    (∃ j, abnormal x j = true) ↔ ¬InjectiveOrbit x ∧ ¬ReachesOne step x := by
  constructor
  · rintro ⟨j,h⟩
    exact ⟨(repeat_eventually _).mp ⟨j,((abnormal_iff _ _).mp h).1⟩,abnormal_no_hit pos h⟩
  rintro ⟨r,h⟩
  obtain ⟨j,v⟩ := (repeat_eventually _).mpr r
  exact ⟨j,(abnormal_iff _ _).mpr ⟨v,lt_of_not_ge fun l => h (small_reaches pos l)⟩⟩

theorem deadline_eventually (pos : 0 < x) :
    (∃ j D, deadline (2^j) x = some D) ↔ ReachesOne step x := by
  constructor
  · rintro ⟨j,D,h⟩
    exact ⟨D,((deadline_iff pos).mp h).2.1⟩
  intro h
  obtain ⟨t,d,c⟩ := exists_clock pos h
  exact ⟨Nat.clog 2 (t+d),t+d,(deadline_iff pos).mpr
    ⟨Nat.le_pow_clog (by decide) _,c.first.2⟩⟩

theorem bounded_iff (pos : 0 < x) :
    (∃ j, (∃ D, deadline (2^j) x = some D) ∨ abnormal x j = true) ↔
      ∃ M, ∀ i, orbit shortcut i x ≤ M := by
  constructor
  · intro h
    apply Choices.bounded_of_repeat
    obtain ⟨j,h|h⟩ := h
    · have r := (deadline_eventually pos).mp ⟨j,h⟩
      obtain ⟨t,e⟩ := (reachesOne_iff_shortcut _).mp r
      exact (repeated_iff_cycle x).mpr ⟨t,2,by decide,by rw [e]; rfl⟩
    exact ((abnormal_eventually pos).mp ⟨j,h⟩).1
  rintro ⟨M,h⟩
  have v : ¬InjectiveOrbit x := by
    intro inj
    obtain ⟨j,t⟩ := (injectiveOrbit_iff_escape _).mp inj (M+1)
    exact (h j).not_gt (t j le_rfl)
  by_cases r : ReachesOne step x
  · obtain ⟨j,d,p⟩ := (deadline_eventually pos).mpr r
    exact ⟨j,Or.inl ⟨d,p⟩⟩
  obtain ⟨j,p⟩ := (abnormal_eventually pos).mpr ⟨v,r⟩
  exact ⟨j,Or.inr p⟩

end ConjectureLab.Collatz.Marked
