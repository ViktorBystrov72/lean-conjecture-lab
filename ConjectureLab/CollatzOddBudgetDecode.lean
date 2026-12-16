module

public import ConjectureLab.CollatzOddBudgetCost

/-!
# The product-precision decoder and its early stopping rule

There are at most M+1 rows. As soon as there is space for all
of them, a unanimous surviving set determines the pair. At product
precision even the first surviving row is conclusive.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OddBudget

open Partners Delays Coalescence

variable {x y z v r i j L M a b q W R s u t d k w : ℕ}

/-- Row a is at binary time q+3a. Read with its own odd count,
then keep the endpoint only if the total counter is within budget. -/
def Row (W M R a u z : ℕ) : Prop :=
  a ≤ M ∧ u ≤ M ∧ ∃ y, Read W (3*a) a a y ∧
    a+oddSteps (R-3*a) y = u ∧ orbit shortcut (R-3*a) y = z

def Chosen (W M R u z : ℕ) : Prop :=
  ∃ a, Row W M R a u z ∧ ∀ i < a, ∀ b w, ¬ Row W M R i b w

def Agree (W M R u z : ℕ) : Prop :=
  ∀ a b w, Row W M R a b w → b=u ∧ w=z

theorem actual (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (h : 3*M ≤ R) (cap : oddSteps (q+R) x ≤ M) :
    ∃ a, Row W M R a (oddSteps (q+R) x) (orbit shortcut (q+R) x) ∧
      ∀ i < a, oddSteps (q+3*i) x ≠ i := by
  classical
  have e := crossing lo hi h cap
  let a := Nat.find e
  have l : a ≤ M := (Nat.find_spec e).1
  have g : oddSteps (q+3*a) x = a := (Nat.find_spec e).2
  have p : ∀ i < a, oddSteps (q+3*i) x ≠ i :=
    fun i f v => Nat.find_min e f ⟨f.le.trans l,v⟩
  have b := near_row lo hi p
  have c : Close W a a (orbit shortcut (q+3*a) x) := by
    unfold NearRow at b
    rwa [g] at b
  have r : Read W (3*a) a a (orbit shortcut (q+3*a) x) := by
    refine ⟨le_rfl,fun t => unit_target (by omega : 0 < oddSteps (q+3*a) x),?_,?_⟩
    · simpa using c.lo
    · simpa using c.hi
  refine ⟨a,⟨l,cap,_,r,?_⟩,p⟩
  rw [show q+R=q+3*a+(R-3*a) by omega,oddSteps_add (q+3*a) (R-3*a),
    shortcut_orbit_add (q+3*a) (R-3*a),g]
  exact ⟨rfl,rfl⟩

theorem unanimous (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (h : 3*M ≤ R) (cap : oddSteps (q+R) x ≤ M) (e : Agree W M R u z) :
    u = oddSteps (q+R) x ∧ z = orbit shortcut (q+R) x := by
  obtain ⟨a,c,_⟩ := actual lo hi h cap
  exact ⟨(e a _ _ c).1.symm,(e a _ _ c).2.symm⟩

theorem exists_choice (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (h : 3*M ≤ R) (cap : oddSteps (q+R) x ≤ M) : ∃ u z, Chosen W M R u z := by
  classical
  obtain ⟨a,c,_⟩ := actual lo hi h cap
  have f : ∃ a u z, Row W M R a u z := ⟨a,_,_,c⟩
  obtain ⟨u,z,w⟩ := Nat.find_spec f
  exact ⟨u,z,Nat.find f,w,fun i l b v g => Nat.find_min f l ⟨b,v,g⟩⟩

theorem correct (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (h : bound M ≤ 2^R) (cap : oddSteps (q+R) x ≤ M) (e : Chosen W M R u z) :
    u = oddSteps (q+R) x ∧ z = orbit shortcut (q+R) x := by
  obtain ⟨k,g,p⟩ := actual lo hi (enough h) cap
  obtain ⟨a,⟨l,f,y,c,rfl,rfl⟩,prior⟩ := e
  have j : a ≤ k := le_of_not_gt (fun r => prior k r _ _ g)
  have close := near_row lo hi (a:=a) (fun i b => p i (b.trans_le j))
  have v := (Nat.mul_le_mul_left 3 l).trans (enough h)
  have b := (oddSteps_mono (Nat.add_le_add_left v q) x).trans cap
  have cost := close.cost_lt c b h
  rw [show q+R=q+3*a+(R-3*a) by omega,oddSteps_add (q+3*a) (R-3*a)] at cap
  rw [show q+R=q+3*a+(R-3*a) by omega,oddSteps_add (q+3*a) (R-3*a),
    shortcut_orbit_add (q+3*a) (R-3*a)]
  exact prefix_cost c.unit (fun r => unit_target r) f cap cost

theorem decode (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (h : bound M ≤ 2^R) (cap : oddSteps (q+R) x ≤ M) (u z : ℕ) :
    Chosen W M R u z ↔ u = oddSteps (q+R) x ∧ z = orbit shortcut (q+R) x := by
  refine ⟨correct lo hi h cap,?_⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨i,w,g⟩ := exists_choice lo hi (enough h) cap
  obtain ⟨rfl,rfl⟩ := correct lo hi h cap g
  exact g

theorem read_clock (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (h : bound M ≤ 2^R) (cap : oddSteps (q+R) x ≤ M)
    (l : 2^(q+R) ≤ x) (p : Chosen W M R u z) :
    Clock x t d ↔ ∃ k b, Clock z k b ∧ t=q+R+k ∧ d=u+b := by
  obtain ⟨rfl,rfl⟩ := correct lo hi h cap p
  exact cut_iff l

/-- The bounded first-visit decoder has precisely one answer under
the arrival promise. It receives W and q, with no low input bits. -/
theorem decode_first (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (h : bound M ≤ 2^R) (l : 2^(q+R) ≤ x) (r : x < 2^(q+R+1))
    (c : Clock x t d) (m : d ≤ M) (i j : ℕ) :
    (∃ u z k b, Chosen W M R u z ∧ Clock z k b ∧ k+b ≤ 3*M+1 ∧
      i=q+R+k ∧ j=u+b ∧ j ≤ M) ↔ i=t ∧ j=d := by
  have cap := ((oddSteps_mono (length_lower c l) x).trans_eq c.path.2).trans m
  constructor
  · rintro ⟨u,z,k,b,p,g,_,e,f,_⟩
    exact ((read_clock lo hi h cap l p).mpr ⟨k,b,g,e,f⟩).unique c
  rintro ⟨rfl,rfl⟩
  obtain ⟨u,z,p⟩ := exists_choice lo hi (enough h) cap
  obtain ⟨k,b,g,e,f⟩ := (read_clock lo hi h cap l p).mp c
  have := length_upper c r m
  exact ⟨u,z,k,b,p,g,by omega,e,f,m⟩

end ConjectureLab.Collatz.OddBudget
