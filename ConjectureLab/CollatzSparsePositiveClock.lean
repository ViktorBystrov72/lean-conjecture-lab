module

public import ConjectureLab.CollatzSparsePositiveJump

/-!
# A total first-visit decoder for a bounded number of odd runs

The evaluator has access only to binary operations and arithmetic
on the full input. It does not call the shortcut or the ordinary
Collatz maps. The proof of its specification is independent of
the interval theorem and includes both success and failure.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {k j t d x s r v w D : ℕ} {xs : List ℕ}

/-- A tail-recursive loop. The two accumulators hold the number
of shortcuts and the number of odd inputs, respectively. -/
def scan : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, x, s, r => if x=1 then some (s,r) else none
  | k+1, x, s, r =>
    if x=1 then some (s,r) else
      let z := jump x
      scan k z.next (s+(z.ones+z.zeros)) (r+z.ones)

/-- Strip the initial halvings and then read at most k maximal
odd runs. Input zero is outside the positive Collatz problem. -/
def decode (k x : ℕ) : Option (ℕ × ℕ) :=
  if x=0 then none else
    let u := trailing x
    scan k (x >>> u) u 0

/-- The ordinary first-visit time, when it is obtained. -/
def firstTime (k x : ℕ) : Option ℕ :=
  (decode k x).map fun p => p.1 + p.2

theorem scan_done (k s r : ℕ) : scan k 1 s r = some (s,r) := by
  cases k <;> simp [scan]

theorem scan_sound (o : x%2=1) (hit : scan k x s r = some (t,d)) :
    ∃ v w xs, PrefixRuns.Chain x xs v w ∧ xs.length ≤ k ∧ t=s+v ∧ d=r+w := by
  induction k generalizing x s r with
  | zero =>
    rw [scan] at hit
    split at hit
    · subst x
      simp only [Option.some.injEq,Prod.mk.injEq] at hit
      exact ⟨0,0,[],.done,le_rfl,hit.1.symm,hit.2.symm⟩
    contradiction
  | succ k ih =>
    by_cases one : x=1
    · subst x
      rw [scan_done,Option.some.injEq,Prod.mk.injEq] at hit
      exact ⟨0,0,[],.done,Nat.zero_le _,hit.1.symm,hit.2.symm⟩
    obtain ⟨f,p⟩ := jump_spec o one
    rw [scan,ite_eq_right one] at hit
    obtain ⟨v,w,ys,e,short,l,u⟩ := ih p hit
    exact ⟨_,_,_,.step f e,by rw [List.length_cons]; omega,
      l.trans (Nat.add_assoc _ _ _),u.trans (Nat.add_assoc _ _ _)⟩

theorem scan_complete (e : PrefixRuns.Chain x xs t d) (few : xs.length ≤ k) (s r : ℕ) :
    scan k x s r = some (s+t,r+d) := by
  induction e generalizing k s r with
  | done => exact scan_done _ _ _
  | @step x a b y t d xs f tail ih =>
    rw [List.length_cons] at few
    cases k with
    | zero => omega
    | succ k =>
      have live := f.gt.ne'
      rw [scan,ite_eq_right live,jump_of_block f tail.odd]
      exact (ih (k:=k) (by omega) (s+(a+b)) (r+a)).trans
        (by rw [Nat.add_assoc s,Nat.add_assoc r])

theorem decode_iff :
    decode k x = some (t,d) ↔ Delays.Clock x t d ∧ PrefixRuns.count t x ≤ k := by
  rw [PrefixRuns.count_iff]
  constructor
  · intro hit
    by_cases z : x=0
    · simp [decode,z] at hit
    obtain ⟨eq,o⟩ := split_spec (Nat.pos_of_ne_zero z)
    rw [decode,ite_eq_right z] at hit
    change scan k (oddPart x) (trailing x) 0 = some (t,d) at hit
    obtain ⟨v,w,xs,h,few,tv,dw⟩ := scan_sound o hit
    rw [Nat.zero_add] at dw
    subst d
    exact ⟨_,_,xs,v,eq,tv,h,few⟩
  rintro ⟨u,y,xs,v,eq,rfl,h,few⟩
  obtain ⟨a,b⟩ := split_eq eq h.odd
  have nz : x≠0 := by rw [eq]; have := h.pos; positivity
  rw [decode,ite_eq_right nz]
  change scan k (oddPart x) (trailing x) 0 = _
  rw [a,b]
  simpa only [Nat.zero_add] using scan_complete h few u 0

theorem decode_arrival (hit : decode k x = some (t,d)) : Delays.Arrival x (t+d) :=
  (decode_iff.mp hit).1.first.2

theorem decode_none :
    decode k x = none ↔ ¬∃ t d, Delays.Clock x t d ∧ PrefixRuns.count t x ≤ k := by
  constructor
  · rintro miss ⟨t,d,c,few⟩
    have h := decode_iff.mpr ⟨c,few⟩
    rw [miss] at h
    contradiction
  intro miss
  cases h : decode k x with
  | none => rfl
  | some a =>
    obtain ⟨t,d⟩ := a
    exact False.elim (miss ⟨t,d,decode_iff.mp h⟩)

theorem decode_mono (hit : decode k x = some (t,d)) (le : k ≤ j) :
    decode j x = some (t,d) := by
  obtain ⟨c,few⟩ := decode_iff.mp hit
  exact decode_iff.mpr ⟨c,few.trans le⟩

theorem firstTime_iff :
    firstTime k x = some D ↔
      ∃ t d, Delays.Clock x t d ∧ PrefixRuns.count t x ≤ k ∧ D=t+d := by
  constructor
  · intro hit
    unfold firstTime at hit
    cases h : decode k x with
    | none => simp [h] at hit
    | some a =>
      obtain ⟨t,d⟩ := a
      simp [h] at hit
      obtain ⟨c,few⟩ := decode_iff.mp h
      exact ⟨_,_,c,few,hit.symm⟩
  rintro ⟨t,d,c,few,rfl⟩
  rw [firstTime,decode_iff.mpr ⟨c,few⟩]
  rfl

theorem firstTime_arrival (hit : firstTime k x = some D) : Delays.Arrival x D := by
  obtain ⟨_,_,c,_,rfl⟩ := firstTime_iff.mp hit
  exact c.first.2

theorem eventually_firstTime (px : 0 < x) :
    (∃ k, firstTime k x = some D) ↔ Delays.Arrival x D := by
  constructor
  · rintro ⟨k,hit⟩
    exact firstTime_arrival hit
  intro arrival
  obtain ⟨t,d,c,rfl⟩ := (Delays.first_iff px).mp arrival
  exact ⟨PrefixRuns.count t x,firstTime_iff.mpr ⟨t,d,c,le_rfl,rfl⟩⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
