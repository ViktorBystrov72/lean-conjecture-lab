module

public import ConjectureLab.CollatzFluxFirstExit
public import ConjectureLab.CollatzPeakRays
public import ConjectureLab.CollatzHeads

/-!
# Finite labels at first exit from an interval

The label is zero if the path stays inside the box, otherwise
it is the value at the first exit. Testing the first N shortcuts
decides this for the box of positive vertices up to N.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ExitCount

open Finset Filter Flux Midpoints

variable {x y z N M t i j s : ℕ}

def dates (N x : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun i => N < orbit shortcut i x

def label (N x : ℕ) : ℕ :=
  if h : (dates N x).Nonempty then orbit shortcut ((dates N x).min' h) x else 0

theorem short (h : Crossing N x t) : t ≤ N := by
  cases t with
  | zero => exact Nat.zero_le _
  | succ t => exact h.last.short

theorem label_eq (h : Crossing N x t) : label N x = orbit shortcut t x := by
  have l : t ∈ dates N x :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (short h)),h.high⟩
  have b : (dates N x).Nonempty := ⟨t,l⟩
  have r : (dates N x).min' b = t := by
    apply le_antisymm ((dates N x).min'_le _ l)
    exact le_of_not_gt fun e =>
      (mem_filter.mp ((dates N x).min'_mem b)).2.not_ge (h.low _ e)
  rw [label,dite_eq_left b,r]

theorem crossing_of_label (p : 0 < x) (h : N < label N x) :
    ∃ t, Crossing N x t := by
  unfold label at h
  split at h
  · obtain ⟨i,_,c⟩ := cross_by p h
    exact ⟨i,c⟩
  · exact (Nat.not_lt_zero _ h).elim

theorem out_of_high (p : 0 < x) (h : N < orbit shortcut t x) :
    N < label N x := by
  obtain ⟨i,_,c⟩ := cross_by p h
  rw [label_eq c]
  exact c.high

theorem trapped (p : 0 < x) (h : label N x ≤ N) (t : ℕ) :
    orbit shortcut t x ≤ N :=
  le_of_not_gt fun b => h.not_gt (out_of_high p b)

theorem escape_out (p : 0 < x) (h : InjectiveOrbit x) (N : ℕ) :
    N < label N x := by
  obtain ⟨t,l⟩ := (injectiveOrbit_iff_escape x).mp h (N+1)
  exact out_of_high p (l t le_rfl)

theorem equal_linked (p : 0 < x) (r : 0 < z) (h : N < label N x)
    (e : label N x = label N z) : Linked x z := by
  obtain ⟨i,b⟩ := crossing_of_label p h
  obtain ⟨j,c⟩ := crossing_of_label r (h.trans_eq e)
  exact ⟨i,j,by rwa [← label_eq b,← label_eq c]⟩

theorem share (p : 0 < x) (r : 0 < z) (h : N < label N x)
    (a : ∀ u < i, orbit shortcut u x ≤ N) (b : ∀ u < j, orbit shortcut u z ≤ N)
    (e : orbit shortcut i x = orbit shortcut j z) : label N x = label N z := by
  obtain ⟨s,c⟩ := crossing_of_label p h
  have l : i ≤ s := le_of_not_gt fun w => c.high.not_ge (a _ w)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  have same : orbit shortcut (i+d) x = orbit shortcut (j+d) z := by
    rw [shortcut_orbit_add,e,← shortcut_orbit_add]
  have f : Crossing N z (j+d) := by
    refine ⟨r,c.high.trans_eq same,?_⟩
    intro u g
    rcases lt_or_ge u j with w|w
    · exact b _ w
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le w
    rw [shortcut_orbit_add,← e,← shortcut_orbit_add]
    exact c.low _ (by omega)
  rw [label_eq c,label_eq f,same]

theorem larger (p : 0 < x) (l : N ≤ M) (h : M < label M x) :
    N < label N x := by
  obtain ⟨i,b⟩ := crossing_of_label p h
  exact out_of_high p (l.trans_lt b.high)

theorem merge_larger (p : 0 < x) (r : 0 < z) (l : N ≤ M)
    (h : M < label M x) (e : label N x = label N z) : label M x = label M z := by
  have a := larger p l h
  obtain ⟨i,b⟩ := crossing_of_label p a
  obtain ⟨j,c⟩ := crossing_of_label r (a.trans_eq e)
  exact share p r h (fun _ u => (b.low _ u).trans l) (fun _ u => (c.low _ u).trans l)
    ((label_eq b).symm.trans (e.trans (label_eq c)))

theorem eventually_inside (p : 0 < x) (b : ¬InjectiveOrbit x) :
    ∀ᶠ N in atTop, label N x ≤ N := by
  obtain ⟨M,w⟩ := Choices.bounded_of_repeat b
  apply (eventually_ge_atTop M).mono
  intro N l
  by_contra! h
  obtain ⟨_,c⟩ := crossing_of_label p h
  exact c.high.not_ge ((w _).trans l)

theorem eventually_join (p : 0 < x) (r : 0 < z) (e : Linked x z) :
    ∀ᶠ N in atTop, N < label N x → label N x = label N z := by
  obtain ⟨i,j,g⟩ := e
  apply ((eventually_ge_atTop ((range i).sup fun t => orbit shortcut t x)).and
    (eventually_ge_atTop ((range j).sup fun t => orbit shortcut t z))).mono
  intro N b h
  exact share p r h
    (fun _ l => (le_sup (f := fun t => orbit shortcut t x) (mem_range.mpr l)).trans b.1)
    (fun _ l => (le_sup (f := fun t => orbit shortcut t z) (mem_range.mpr l)).trans b.2) g

end ConjectureLab.Collatz.ExitCount
