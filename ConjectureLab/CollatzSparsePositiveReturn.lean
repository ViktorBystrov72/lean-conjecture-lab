module

public import ConjectureLab.CollatzSparsePositiveTrace
public import ConjectureLab.CollatzSparsePositiveCycles

/-!
# A sound and complete test at a candidate cycle minimum

For an odd target z > 1, a segment arriving at z without previously
going below z ends in an even-to-odd transition. A complete pair
ending at an odd value has precisely one such transition, its last.
Thus one arithmetic jump cannot skip the target return.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {x y z k a b t : ℕ}

def Rejoins (k x z : ℕ) : Prop :=
  ∃ t, 0 < t ∧ orbit shortcut t x=z ∧ ABC.valleys t x ≤ k ∧
    ∀ i ≤ t, z ≤ orbit shortcut i x

theorem Rejoins.start (h : Rejoins k x z) : z ≤ x := by
  obtain ⟨_,_,_,_,low⟩ := h
  exact low _ (Nat.zero_le _)

theorem Rejoins.pos (h : Rejoins k x z) (oz : z%2=1) : 0 < k := by
  obtain ⟨t,pt,last,cnt,low⟩ := h
  have e := valley_at_end pt last oz (low _ (Nat.sub_le _ _))
  omega

theorem pair_valleys (e : PrefixRuns.Block x a b y) (oy : y%2=1) :
    ABC.valleys (a+b) x=1 ∧ ABC.valleys (a+b-1) x=0 := by
  have cnt : PrefixRuns.count (a+b) x=1 := by
    simpa only [Nat.add_zero,PrefixRuns.count] using e.count_eq 0
  have balance := transitions x (a+b)
  rw [e.odd,e.end_eq,cnt,oy] at balance
  have hit : ABC.valleys (a+b) x=1 := by omega
  have prev : orbit shortcut (a+b-1) x=2*y := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.zeros.ne'
    rw [show a+r.succ-1=a+r by omega,shortcut_orbit_add,peak e,pow_succ,mul_assoc]
    exact (Partners.halves r (2*y)).1
  have pt : 0 < a+b := by have := e.ones; omega
  have u := valley_at_end pt e.end_eq oy (by rw [prev]; omega)
  exact ⟨hit,by omega⟩

theorem first_pair_le (e : PrefixRuns.Block x a b y) (oy : y%2=1)
    (pt : 0 < t) (last : orbit shortcut t x=z) (oz : z%2=1)
    (low : ∀ i ≤ t, z ≤ orbit shortcut i x) : a+b ≤ t := by
  have atEnd := valley_at_end pt last oz (low _ (Nat.sub_le _ _))
  have empty := (pair_valleys e oy).2
  by_contra! bad
  have sub := ABC.valleys_add t (a+b-1-t) x
  rw [Nat.add_sub_of_le (by omega)] at sub
  omega

theorem pair_min (e : PrefixRuns.Block x a b y) (lo : z ≤ x) (hi : z ≤ y) :
    ∀ i ≤ a+b, z ≤ orbit shortcut i x := by
  intro i le
  rcases (piece_of_block e).endpoints le with left|⟨_,right⟩
  · exact lo.trans left
  rw [e.end_eq] at right
  exact hi.trans right

theorem rejoins_step (e : PrefixRuns.Block x a b y) (oy : y%2=1)
    (oz : z%2=1) (lo : z ≤ x) :
    Rejoins (k+1) x z ↔ y=z ∨ Rejoins k y z := by
  have val := (pair_valleys e oy).1
  constructor
  · rintro ⟨t,pt,last,cnt,low⟩
    have le := first_pair_le e oy pt last oz low
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [shortcut_orbit_add,e.end_eq] at last
    rw [ABC.valleys_add,e.end_eq,val] at cnt
    rcases Nat.eq_zero_or_pos s with rfl|ps
    · exact Or.inl last
    refine Or.inr ⟨s,ps,last,by omega,?_⟩
    intro i hi
    have h := low (a+b+i) (by omega)
    rwa [shortcut_orbit_add,e.end_eq] at h
  rintro (rfl|h)
  · exact ⟨a+b,by have := e.ones; omega,e.end_eq,by omega,pair_min e lo le_rfl⟩
  have high := pair_min e lo h.start
  obtain ⟨s,ps,last,cnt,low⟩ := h
  refine ⟨a+b+s,by omega,?_,?_,?_⟩
  · rwa [shortcut_orbit_add,e.end_eq]
  · rw [ABC.valleys_add,e.end_eq,val]
    omega
  intro i hi
  rcases le_or_gt i (a+b) with le|gt
  · exact high i le
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le gt.le
  rw [shortcut_orbit_add,e.end_eq]
  exact low _ (by omega)

/-- A minimum test. Stop at the first positive-time return or
when a smaller odd boundary invalidates the candidate. -/
def seek (z : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, x =>
    if x<z then false else
      let y := (jump x).next
      if y=z then true else seek z k y

theorem seek_iff (pz : 1 < z) (oz : z%2=1) (ox : x%2=1) :
    seek z k x = true ↔ Rejoins k x z := by
  induction k generalizing x with
  | zero =>
    exact iff_of_false (by simp [seek]) (fun h => (lt_irrefl 0) (h.pos oz))
  | succ k ih =>
    rcases lt_or_ge x z with lt|le
    · exact iff_of_false (by simp [seek,lt]) (fun h => lt.not_ge h.start)
    obtain ⟨e,oy⟩ := jump_spec ox (by omega)
    rw [rejoins_step e oy oz le,seek,ite_eq_right le.not_gt]
    by_cases yes : (jump x).next=z
    · simp [yes]
    simp only [yes,false_or]
    exact ih oy

def probe (k z : ℕ) : Bool :=
  if 1<z ∧ z%2=1 then seek z k z else false

theorem probe_iff : probe k z = true ↔ 1<z ∧ Rejoins k z z := by
  by_cases ok : 1<z ∧ z%2=1
  · rw [probe,ite_eq_left ok,seek_iff ok.1 ok.2 ok.2]
    exact (and_iff_right ok.1).symm
  refine iff_of_false (by simp [probe,ok]) ?_
  rintro ⟨gt,t,pt,loop,_,low⟩
  exact ok ⟨gt,(Minimum.mk (by omega) pt loop low).odd⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
