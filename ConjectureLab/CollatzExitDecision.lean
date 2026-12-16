module

public import ConjectureLab.CollatzExitRoots
public import ConjectureLab.CollatzDelayPositions
public import ConjectureLab.CollatzIntervals

/-!
# Exact reachability and arbitrary meetings with one integer of advice

The number of escaping components represented by a finite list
determines a single box sufficient for the full visit relation
and the full component relation on the list.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ExitCount

open Finset Filter Flux Midpoints Peaks InverseMass Delays Positions Partners

variable {x y z N M t i j d D H B : ℕ} {A : Finset ℕ}

theorem Exact.representative (a : Exact A N) (p : Positive A)
    (b : x ∈ A) (g : N < label N x) :
    ∃ u ∈ minima A, label N x = label N u ∧ Linked x u := by
  obtain ⟨u,f,e⟩ := root_exists b g
  have l := equal_linked (p _ b) (p _ (mem_roots.mp f).1) g e
  exact ⟨u,(a.eq p) ▸ f,e,l⟩

theorem Exact.escape_iff (a : Exact A N) (p : Positive A) (b : x ∈ A) :
    InjectiveOrbit x ↔ N < label N x := by
  refine ⟨fun e => escape_out (p _ b) e N,fun h => ?_⟩
  obtain ⟨u,f,_,e⟩ := a.representative p b h
  obtain ⟨c,v,_⟩ := mem_minima.mp f
  exact linked_escape (p _ b) (p _ c) e v

theorem Exact.equal_iff (a : Exact A N) (p : Positive A)
    (b : x ∈ A) (c : z ∈ A) (g : N < label N x) :
    Linked x z ↔ label N x = label N z := by
  refine ⟨fun h => ?_,equal_linked (p _ b) (p _ c) g⟩
  have u := linked_escape (p _ c) (p _ b) (linked_symm h) ((a.escape_iff p b).mpr g)
  obtain ⟨y,e,r,s⟩ := a.representative p b g
  obtain ⟨w,f,l,m⟩ := a.representative p c ((a.escape_iff p c).mp u)
  have v := unique_minimum e f ((linked_symm s).trans (h.trans m))
  rw [r,l,v]

theorem Exact.no_return (a : Exact A N) (p : Positive A) (b : x ∈ A)
    (h : Crossing N x t) (l : t < i) : orbit shortcut i x ∉ A := by
  intro c
  have e : Linked x (orbit shortcut i x) := ⟨i,0,rfl⟩
  have g := out_of_high (p _ b) h.high
  have z := (a.equal_iff p b c g).mp e
  obtain ⟨j,v⟩ := crossing_of_label (p _ c) (g.trans_eq z)
  have w : orbit shortcut t x = orbit shortcut (i+j) x := by
    rw [shortcut_orbit_add,← label_eq h,← label_eq v,z]
  have := (a.escape_iff p b).mpr g w
  omega

theorem first_inside (p : 0 < x) (h : label N x ≤ N) (f : First y t x) :
    t < N := by
  have a : Within (Icc 1 N) x t :=
    ⟨p,fun i _ => mem_Icc.mpr ⟨shortcut_positive p i,trapped p h i⟩⟩
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using first_short a f

theorem Exact.first (a : Exact A N) (p : Positive A) (b : x ∈ A)
    (c : y ∈ A) (f : First y t x) : t ≤ N := by
  rcases lt_or_ge N (label N x) with l|l
  · obtain ⟨i,h⟩ := crossing_of_label (p _ b) l
    apply le_trans _ (short h)
    exact le_of_not_gt fun w => a.no_return p b h w (f.1.symm ▸ c)
  exact (first_inside (p _ b) l f).le

theorem Exact.visit_iff (a : Exact A N) (p : Positive A) (b : x ∈ A) (c : y ∈ A) :
    (∃ t, orbit shortcut t x = y) ↔
      ∃ t ≤ N, ∃ d ≤ t, ∃ w, Pattern t d w ∧ 3^d*x+w = 2^t*y := by
  constructor
  · intro g
    obtain ⟨i,f⟩ := first_exists g
    exact ⟨i,a.first p b c f,_,oddSteps_le _ _,
      path_exact.mp (show Path i (oddSteps i x) x y from ⟨f.1,rfl⟩)⟩
  rintro ⟨i,_,d,_,h⟩
  exact ⟨i,(path_exact.mpr h).1⟩

theorem Exact.linked_iff (a : Exact A N) (p : Positive A)
    (b : x ∈ A) (c : z ∈ A) :
    Linked x z ↔ ∃ i ≤ N, ∃ j ≤ N, orbit shortcut i x = orbit shortcut j z := by
  refine ⟨fun e => ?_,fun ⟨i,_,j,_,h⟩ => ⟨i,j,h⟩⟩
  rcases lt_or_ge N (label N x) with g|g
  · have v := (a.equal_iff p b c g).mp e
    obtain ⟨i,h⟩ := crossing_of_label (p _ b) g
    obtain ⟨j,w⟩ := crossing_of_label (p _ c) (g.trans_eq v)
    exact ⟨i,short h,j,short w,by rwa [← label_eq h,← label_eq w]⟩
  have s : label N z ≤ N := by
    by_contra! l
    exact g.not_gt ((a.escape_iff p b).mp
      (linked_escape (p _ b) (p _ c) e ((a.escape_iff p c).mpr l)))
  obtain ⟨r,t,h⟩ := e
  obtain ⟨i,u⟩ := first_exists (show ∃ k, orbit shortcut k x = orbit shortcut t z from ⟨r,h⟩)
  obtain ⟨j,v⟩ := first_exists (show ∃ k, orbit shortcut k z = orbit shortcut t z from ⟨t,rfl⟩)
  exact ⟨i,(first_inside (p _ b) g u).le,j,(first_inside (p _ c) s v).le,
    u.1.trans v.1.symm⟩

theorem Exact.arrival_iff (a : Exact A N) (p : Positive A) (b : x ∈ A)
    (c : 1 ∈ A) :
    Arrival x D ↔ ∃ t ≤ N, ∃ d ≤ t, D = t+d ∧
      ∃ w, Pattern (t-2) d w ∧ 3^d*x+w = 2^t := by
  rw [Arrival,Delays.first_iff (p _ b)]
  constructor
  · rintro ⟨t,d,h,e⟩
    have f : First 1 t x := ⟨h.path.1,fun _ l => (h.before l).ne'⟩
    exact ⟨t,a.first p b c f,d,h.path.2.ge.trans (oddSteps_le _ _),e,
      (clock_iff_sum (p _ b)).mp h⟩
  rintro ⟨t,_,d,_,e,u⟩
  exact ⟨_,_,(clock_iff_sum (p _ b)).mpr u,e⟩

theorem count_le_labels (A : Finset ℕ) (H : ℕ) :
    count A ≤ (A.image (Periods.Intervals.label H)).card := by
  apply card_le_card_of_injOn (Periods.Intervals.label H)
  · exact fun x h => mem_image.mpr ⟨x,(mem_minima.mp h).1,rfl⟩
  intro x h y g e
  exact unique_minimum h g ⟨H,H,congrArg Prod.fst e⟩

theorem count_power (l : 0 < D) (b : ∀ x ∈ A, B ≤ x ∧ x < B+D) :
    (count A)^20 ≤ 12^20 * D^19 := by
  have t : Periods.Intervals.Enough (D.log2+1) (11400*(D.log2+1)) := Or.inr le_rfl
  exact (Nat.pow_le_pow_left (count_le_labels A _) 20).trans (Periods.Intervals.power l b t)

theorem box_exists (p : Positive A) : ∃ N, (∀ x ∈ A, x ≤ N) ∧ Exact A N := by
  obtain ⟨N,b,e⟩ := ((eventually_ge_atTop (A.sup id)).and (eventually_exact p)).exists
  exact ⟨N,fun _ h => (le_sup (f := id) h).trans b,e⟩

end ConjectureLab.Collatz.ExitCount
