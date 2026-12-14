module

public import ConjectureLab.CollatzQueryCanonical

/-!
# A uniform shift of thirteen ordinary steps for disjoint pairs

The matching inside a fibre need only be injective there. The
restored image identifies the fibre from either member of the pair.
Power-of-two inputs are distinguished by their translated odd count.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Partners Delays

variable {x y z w i j k : ℕ} {g : ℕ → ℕ → ℕ → ℕ}

structure Matching (g : ℕ → ℕ → ℕ → ℕ) : Prop where
  inj : ∀ k y, Set.InjOn (g k y) (fibre k 1 y)
  path : ∀ k y x, x ∈ fibre k 1 y →
    g k y x % 8 = 4 ∧ ∀ i ≤ 1, Path (k+11) 3 (g k y x+i) y

theorem matching_exists : ∃ g, Matching g := by
  choose g a b using (fun k y => match_pairs k 0 y)
  exact ⟨g,a,b⟩

def Assigned (g : ℕ → ℕ → ℕ → ℕ) (x z : ℕ) : Prop :=
  (∃ j, x=2^j ∧ z%8=4 ∧ ∀ i ≤ 1, Clock (z+i) (j+11) 2) ∨
  (∃ k y, End y ∧ x ∈ fibre k 1 y ∧ z=g k y x)

theorem assigned_exists (g : ℕ → ℕ → ℕ → ℕ) (p : 0 < x) :
    ∃ z, Assigned g x z := by
  by_cases e : ∃ j, x=2^j
  · obtain ⟨j,rfl⟩ := e
    obtain ⟨z,l,h⟩ := match_power j
    exact ⟨z,.inl ⟨j,rfl,l,h⟩⟩
  obtain ⟨k,y,b,h⟩ := canonical p e
  exact ⟨_,.inr ⟨k,y,b,h,rfl⟩⟩

theorem separate_power (h : Clock z (k+11) 2) (u : End w) (a : Path j 3 z w) : False := by
  have e := u.1
  obtain ⟨_,_,_,_,t⟩ := ((path_translation e a).clocks (by omega)).mp h
  omega

theorem assigned_inj (h : Matching g) (a : Assigned g x z) (b : Assigned g y z) : x=y := by
  rcases a with ⟨j,rfl,_,c⟩|⟨j,v,u,p,e⟩ <;>
    rcases b with ⟨k,rfl,_,d⟩|⟨k,w,t,q,r⟩
  · have l := ((c 0 (by decide)).unique (d 0 (by decide))).1
    exact congrArg (fun i : ℕ => (2:ℕ)^i) (by omega)
  · subst z
    exact (separate_power (c 0 (by decide)) t ((h.path _ _ _ q).2 0 (by decide))).elim
  · subst z
    exact (separate_power (d 0 (by decide)) u ((h.path _ _ _ p).2 0 (by decide))).elim
  have m : Path (j+11) 3 z v := by rw [e]; exact (h.path _ _ _ p).2 0 (by decide)
  have n : Path (k+11) 3 z w := by rw [r]; exact (h.path _ _ _ q).2 0 (by decide)
  obtain ⟨l,rfl⟩ := end_unique u t m n
  have : j=k := by omega
  subst k
  exact h.inj _ _ p q (e.symm.trans r)

theorem assigned_spec (h : Matching g) (p : 0 < x) (a : Assigned g x z) :
    z%8=4 ∧ ∀ i ≤ 1, 96*x ≤ z+i ∧ z+i ≤ 304*x ∧ Translation x (z+i) 11 2 := by
  rcases a with ⟨j,rfl,l,c⟩|⟨k,y,v,b,rfl⟩
  · refine ⟨l,fun i hi => ?_⟩
    have u := c i hi
    have q := pair_bounds p u.pos (pure_image u)
    exact ⟨q.1,q.2,pure_translation u⟩
  obtain ⟨e,f⟩ := h.path _ _ _ b
  refine ⟨e,fun i hi => ?_⟩
  have u := f i hi
  have r := v.1
  have q := pair_bounds p (Savings.path_positive (unit_of_mem b) u)
    (pair_image (mem.mp b) u)
  exact ⟨q.1,q.2,paired_translation r (mem.mp b) u⟩

theorem assigned_image (h : Matching g) (a : Assigned g x z) (v : i ≤ 1) :
    orbit grow 3 (z+i) = 2^11 * orbit grow 1 x := by
  rcases a with ⟨j,rfl,_,c⟩|⟨k,y,_,b,rfl⟩
  · exact pure_image (c i v)
  exact pair_image (mem.mp b) ((h.path _ _ _ b).2 i v)

theorem thirteen :
    ∃ f, Copies 1 1 0 11 2 f ∧ ∀ x, 0 < x → f x%8=4 ∧ 96*x ≤ f x ∧ f x+1 ≤ 304*x ∧
      ∀ i ≤ 1, orbit grow 3 (f x+i) = 2^11 * orbit grow 1 x := by
  classical
  obtain ⟨g,h⟩ := matching_exists
  choose! f a using (fun x (p : 0 < x) => assigned_exists g p)
  have b (x) (p : 0 < x) := assigned_spec h p (a x p)
  have l (x) (p : 0 < x) : 96*x ≤ f x := ((b x p).2 0 (by decide)).1
  have r (x) (p : 0 < x) : f x+1 ≤ 304*x := ((b x p).2 1 le_rfl).2.1
  refine ⟨f,⟨?_,?_,?_,?_,fun {x} p i hi => ((b x p).2 i hi).2.2⟩,
    fun x p => ⟨(b x p).1,l x p,r x p,fun _ v => assigned_image h (a x p) v⟩⟩
  · intro x _
    simp [Nat.ModEq,Nat.mod_one]
  · intro x p
    have := l x p
    omega
  · intro x p
    exact (r x p).trans (Nat.mul_le_mul_right _ (by decide))
  intro x y p q i hi j hj eq
  have c := (b x p).1
  have d := (b y q).1
  have e : f x=f y := by omega
  exact assigned_inj h (a x p) (e.symm ▸ a y q)

end ConjectureLab.Collatz.Census
