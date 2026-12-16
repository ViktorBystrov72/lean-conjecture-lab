module

public import ConjectureLab.CollatzCarrierRecord

/-!
# Exact first-arrival clocks via the sparse set

A first hit transfers both clocks, including the possibility of no
arrival. The global minimum and its first occurrence transfer too.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Carrier

open Partners Delays Fusion
noncomputable section

variable {x z i t d n a : ℕ} {rate : Rate}

theorem first_shortcut :
    First t d x z ↔ Path t d x z ∧ ∀ i < t, z < orbit shortcut i x := by
  refine ⟨fun f => ⟨f.1,?_⟩,?_⟩
  · intro i l
    have u := (oddSteps_mono l.le x).trans_eq f.1.2
    rw [← Periods.expand]
    exact f.2.2 _ (by omega)
  rintro ⟨p,h⟩
  exact ⟨p,by rw [← p.2,Periods.expand,p.1],by rw [← p.2]; exact expand_above h⟩

theorem Hit.first (h : Hit x a rate) :
    First a (oddSteps a x) x (orbit shortcut a x) :=
  first_shortcut.mpr ⟨⟨rfl,rfl⟩,fun _ l => h.lt l⟩

theorem Hit.shift (h : Hit x a rate) (q : z ≤ orbit shortcut a x) :
    First t d x z ↔ ∃ k j, First k j (orbit shortcut a x) z ∧
      t = a+k ∧ d = oddSteps a x+j := by
  constructor
  · intro f
    obtain ⟨⟨e,rfl⟩,b⟩ := first_shortcut.mp f
    have l : a ≤ t := by
      by_contra! w
      exact (q.trans_lt (h.lt w)).ne e.symm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    refine ⟨k,oddSteps k (orbit shortcut a x),?_,rfl,oddSteps_add _ _ _⟩
    rw [shortcut_orbit_add] at e
    apply first_shortcut.mpr
    refine ⟨⟨e,rfl⟩,?_⟩
    intro i u
    rw [← shortcut_orbit_add]
    exact b _ (by omega)
  rintro ⟨k,j,f,rfl,rfl⟩
  refine first_shortcut.mpr ⟨h.first.1.join f.1,?_⟩
  intro i u
  rcases lt_or_ge i a with p|p
  · exact q.trans_lt (h.lt p)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [shortcut_orbit_add]
  exact (first_shortcut.mp f).2 _ (by omega)

theorem clock_is_first (p : 0 < x) : Clock x t d ↔ First t d x 1 := by
  refine ⟨fun c => c.first,fun f => ?_⟩
  obtain ⟨k,j,c⟩ := exists_clock p ⟨t+d,f.2.1⟩
  have e : t = k := by
    rcases lt_trichotomy t k with l|l|l
    · exact (f.1.1.not_gt ((first_shortcut.mp c.first).2 t l)).elim
    · exact l
    exact (c.path.1.not_gt ((first_shortcut.mp f).2 k l)).elim
  subst k
  rwa [← f.1.2,c.path.2]

theorem Hit.clocks (h : Hit x a rate) :
    Clock x t d ↔ ∃ k j, Clock (orbit shortcut a x) k j ∧
      t = a+k ∧ d = oddSteps a x+j := by
  have p := shortcut_positive h.pos a
  simp only [clock_is_first h.pos,clock_is_first p,h.shift (show 1 ≤ orbit shortcut a x by omega)]

theorem Hit.ordinary (h : Hit x a rate) (n : ℕ) :
    (orbit step n x = 1 ∧ AboveUntil n x 1) ↔
    ∃ k, (orbit step k (orbit shortcut a x) = 1 ∧ AboveUntil k (orbit shortcut a x) 1) ∧
      n = a+oddSteps a x+k := by
  have p := shortcut_positive h.pos a
  rw [Delays.first_iff h.pos]
  constructor
  · rintro ⟨t,d,c,rfl⟩
    obtain ⟨k,j,r,rfl,rfl⟩ := h.clocks.mp c
    exact ⟨k+j,r.first.2,by omega⟩
  rintro ⟨l,f,rfl⟩
  obtain ⟨k,j,r,rfl⟩ := (Delays.first_iff p).mp f
  exact ⟨a+k,oddSteps a x+j,h.clocks.mpr ⟨k,j,r,rfl,rfl⟩,by omega⟩

theorem Hit.reaches (h : Hit x a rate) :
    ReachesOne step x ↔ ReachesOne step (orbit shortcut a x) := by
  rw [reachesOne_iff_shortcut,reachesOne_iff_shortcut]
  constructor
  · rintro ⟨k,e⟩
    have l : a ≤ k := by
      by_contra! v
      have := h.lt v
      have := shortcut_positive h.pos a
      omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    exact ⟨i,by rwa [← shortcut_orbit_add]⟩
  rintro ⟨k,e⟩
  exact ⟨a+k,by rwa [shortcut_orbit_add]⟩

/-- A first arrival from above at the minimum of the whole trajectory. -/
def Bottom (t d x z : ℕ) : Prop := First t d x z ∧ ∀ i, z ≤ orbit shortcut i x

theorem Hit.bottom (h : Hit x a rate) :
    Bottom t d x z ↔ ∃ k j, Bottom k j (orbit shortcut a x) z ∧
      t = a+k ∧ d = oddSteps a x+j := by
  constructor
  · rintro ⟨f,m⟩
    obtain ⟨k,j,g,u,v⟩ := (h.shift (m a)).mp f
    exact ⟨k,j,⟨g,fun i => by rw [← shortcut_orbit_add]; exact m _⟩,u,v⟩
  rintro ⟨k,j,⟨f,m⟩,u,v⟩
  have p : z ≤ orbit shortcut a x := m 0
  refine ⟨(h.shift p).mpr ⟨k,j,f,u,v⟩,?_⟩
  intro i
  rcases lt_or_ge i a with l|l
  · exact p.trans (h.lt l).le
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [shortcut_orbit_add]
  exact m _

end
end ConjectureLab.Collatz.Carrier
