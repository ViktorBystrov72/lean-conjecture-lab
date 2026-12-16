module

public import ConjectureLab.CollatzExitLabel

/-!
# Counting escaping components by first exits

The least representatives of the exit labels form a decreasing
sequence of finite sets. Their eventual value consists precisely
of the least listed starts in escaping components.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ExitCount

open Finset Filter Flux Midpoints Peaks

variable {x y z u v N M t i j s : ℕ} {A : Finset ℕ}

def Positive (A : Finset ℕ) : Prop := ∀ x ∈ A, 0 < x

def roots (A : Finset ℕ) (N : ℕ) : Finset ℕ :=
  A.filter fun x => N < label N x ∧ ∀ z ∈ A, z < x → label N x ≠ label N z

def exits (A : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (A.filter fun x => N < label N x).image (label N)

open Classical in
noncomputable def minima (A : Finset ℕ) : Finset ℕ :=
  A.filter fun x => InjectiveOrbit x ∧ ∀ z ∈ A, z < x → ¬Linked x z

noncomputable def count (A : Finset ℕ) := (minima A).card

def Exact (A : Finset ℕ) (N : ℕ) : Prop := (exits A N).card = count A

open Classical in
theorem mem_minima : x ∈ minima A ↔
    x ∈ A ∧ InjectiveOrbit x ∧ ∀ z ∈ A, z < x → ¬Linked x z := mem_filter

theorem mem_roots : x ∈ roots A N ↔
    x ∈ A ∧ N < label N x ∧ ∀ z ∈ A, z < x → label N x ≠ label N z := mem_filter

theorem unique_root (a : x ∈ roots A N) (b : z ∈ roots A N)
    (e : label N x = label N z) : x = z := by
  obtain ⟨hx,_,h⟩ := mem_roots.mp a
  obtain ⟨hz,_,g⟩ := mem_roots.mp b
  exact le_antisymm (le_of_not_gt fun l => h _ hz l e)
    (le_of_not_gt fun l => g _ hx l e.symm)

theorem unique_minimum (a : x ∈ minima A) (b : z ∈ minima A)
    (e : Linked x z) : x = z := by
  obtain ⟨hx,_,h⟩ := mem_minima.mp a
  obtain ⟨hz,_,g⟩ := mem_minima.mp b
  exact le_antisymm (le_of_not_gt fun l => h _ hz l e)
    (le_of_not_gt fun l => g _ hx l (linked_symm e))

theorem root_exists (a : x ∈ A) (h : N < label N x) :
    ∃ u ∈ roots A N, label N x = label N u := by
  have e : ∃ u, u ∈ A ∧ label N x = label N u := ⟨x,a,rfl⟩
  obtain ⟨b,w⟩ := Nat.find_spec e
  refine ⟨_,mem_roots.mpr ⟨b,h.trans_eq w,?_⟩,w⟩
  intro z hz l f
  exact Nat.find_min e l ⟨hz,w.trans f⟩

theorem minimum_exists (p : Positive A) (a : x ∈ A) (h : InjectiveOrbit x) :
    ∃ u ∈ minima A, Linked x u := by
  classical
  have e : ∃ u, u ∈ A ∧ Linked x u := ⟨x,a,Linked.refl _⟩
  obtain ⟨b,w⟩ := Nat.find_spec e
  have v := linked_escape (p _ b) (p _ a) (linked_symm w) h
  refine ⟨_,mem_minima.mpr ⟨b,v,?_⟩,w⟩
  intro z hz l f
  exact Nat.find_min e l ⟨hz,w.trans f⟩

theorem card_roots (A : Finset ℕ) (N : ℕ) : (roots A N).card = (exits A N).card := by
  have eq : (roots A N).image (label N) = exits A N := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨a,b,_⟩ := mem_roots.mp hx
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨a,b⟩,rfl⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨a,b⟩ := mem_filter.mp hx
      obtain ⟨u,m,e⟩ := root_exists a b
      exact mem_image.mpr ⟨u,m,e.symm⟩
  rw [← eq,card_image_of_injOn (fun _ a _ b e => unique_root a b e)]

theorem minima_subset (p : Positive A) (N : ℕ) : minima A ⊆ roots A N := by
  intro x h
  obtain ⟨a,b,c⟩ := mem_minima.mp h
  have u := escape_out (p _ a) b N
  exact mem_roots.mpr ⟨a,u,fun z hz l e => c _ hz l (equal_linked (p _ a) (p _ hz) u e)⟩

theorem roots_anti (p : Positive A) (l : N ≤ M) : roots A M ⊆ roots A N := by
  intro x h
  obtain ⟨a,b,c⟩ := mem_roots.mp h
  exact mem_roots.mpr ⟨a,larger (p _ a) l b,
    fun z hz v e => c z hz v (merge_larger (p _ a) (p _ hz) l b e)⟩

theorem card_anti (p : Positive A) : Antitone (fun N => (exits A N).card) := by
  intro N M l
  change (exits A M).card ≤ (exits A N).card
  rw [← card_roots,← card_roots]
  exact card_le_card (roots_anti p l)

theorem count_le (p : Positive A) (N : ℕ) : count A ≤ (exits A N).card := by
  rw [← card_roots]
  exact card_le_card (minima_subset p N)

theorem Exact.eq (a : Exact A N) (p : Positive A) : roots A N = minima A := by
  apply Eq.symm
  apply eq_of_subset_of_card_le (minima_subset p N)
  rw [card_roots]
  exact le_of_eq a

theorem eventually_minimum (p : Positive A) (a : x ∈ A) :
    ∀ᶠ N in atTop, x ∈ roots A N → x ∈ minima A := by
  by_cases h : InjectiveOrbit x
  · have e : ∀ᶠ N in atTop, ∀ z ∈ A,
        Linked x z → N < label N x → label N x = label N z := by
      apply (eventually_all_finset A).mpr
      intro z hz
      by_cases w : Linked x z
      · exact (eventually_join (p _ a) (p _ hz) w).mono fun _ f _ => f
      · exact Eventually.of_forall fun _ g => (w g).elim
    apply e.mono
    intro N g f
    obtain ⟨_,u,v⟩ := mem_roots.mp f
    exact mem_minima.mpr ⟨a,h,fun z hz b w => v _ hz b (g z hz w u)⟩
  exact (eventually_inside (p _ a) h).mono fun _ l b =>
    (l.not_gt (mem_roots.mp b).2.1).elim

theorem eventually_exact (p : Positive A) : ∀ᶠ N in atTop, Exact A N := by
  have e : ∀ᶠ N in atTop, ∀ x ∈ A, x ∈ roots A N → x ∈ minima A :=
    (eventually_all_finset A).mpr fun _ a => eventually_minimum p a
  apply e.mono
  intro N g
  have b : roots A N = minima A :=
    Subset.antisymm (fun _ h => g _ (mem_roots.mp h).1 h) (minima_subset p N)
  rw [Exact,← card_roots,b,count]

end ConjectureLab.Collatz.ExitCount
