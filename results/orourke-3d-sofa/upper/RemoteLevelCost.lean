import ConjectureLab.Orourke.RemoteGrid

/-! Exact integer potentials on grids with diagonal edges.  Delete the
increments at the levels of exposed occupied sites before extending by zero. -/

namespace OrourkeSofa.Remote.LevelCost

open Finset

noncomputable section

def near (a b : ℕ) : Prop := a ≤ b + 1 ∧ b ≤ a + 1

variable {X : Type} {R : X → X → Prop}

def step (R : X → X → Prop) (x y : ℕ × X) : Prop := near x.1 y.1 ∧ R x.2 y.2

def triangles (R : X → X → Prop) (e : X → X → ℤ) : Prop :=
  ∀ x y z, R x y → R y z → R x z → e x y + e y z = e x z

def exactOn (R : X → X → Prop) : Prop :=
  ∀ e : X → X → ℤ, triangles R e →
    ∃ g : X → ℤ, ∀ x y, R x y → e x y = g y - g x

theorem base : exactOn (fun _ _ : Unit => True) := by
  intro e h
  refine ⟨fun _ => 0, ?_⟩
  rintro ⟨⟩ ⟨⟩ _
  change e () () = (0 : ℤ) - 0
  linarith only [h () () () trivial trivial trivial]

theorem lift (hr : ∀ x, R x x) (h : exactOn R) : exactOn (step R) := by
  intro e he
  obtain ⟨b, hb⟩ := h (fun x y => e (0,x) (0,y))
    (fun x y z a c d => he _ _ _ ⟨show near 0 0 by simp [near], a⟩ ⟨show near 0 0 by simp [near], c⟩ ⟨show near 0 0 by simp [near], d⟩)
  let g (i : ℕ) (x : X) := b x + ∑ k ∈ range i, e (k,x) (k+1,x)
  have v (i : ℕ) (x : X) : g (i+1) x = g i x + e (i,x) (i+1,x) := by
    simp only [g, sum_range_succ, add_assoc]
  have same (x y : X) (a : R x y) (i j : ℕ) (d : near i j) :
      step R (i,x) (j,y) := ⟨d, a⟩
  have refl (i : ℕ) : near i i := by unfold near; omega
  have up (i : ℕ) : near i (i+1) := by unfold near; omega
  have row (x y : X) (a : R x y) (i : ℕ) : e (i,x) (i,y) = g i y - g i x := by
    induction i with
    | zero => simpa [g] using hb x y a
    | succ i ih =>
      have h₁ := he _ _ _ (same x x (hr x) i _ (up i))
        (same x y a _ _ (refl (i+1))) (same x y a _ _ (up i))
      have h₂ := he _ _ _ (same x y a _ _ (refl i))
        (same y y (hr y) _ _ (up i)) (same x y a _ _ (up i))
      rw [v, v]
      omega
  refine ⟨fun p => g p.1 p.2, ?_⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨hij,a⟩
  change R x y at a
  change near i j at hij
  change e (i,x) (j,y) = g j y - g i x
  rcases (show j = i ∨ j = i+1 ∨ i = j+1 by unfold near at hij; omega) with rfl | rfl | rfl
  · exact row x y a _
  · have := he _ _ _ (same x y a _ _ (refl i)) (same y y (hr y) _ _ (up i))
      (same x y a _ _ hij)
    rw [v]
    linarith [row x y a i]
  · have := he _ _ _ (same x x (hr x) _ _ (up j)) (same x y a _ _ hij)
      (same x y a _ _ (refl j))
    rw [v]
    linarith [row x y a j]

abbrev Site := ℕ × ℕ × ℕ × Unit

def king : Site → Site → Prop := step (step (step (fun _ _ : Unit => True)))

theorem grid : exactOn king := by
  apply lift
  · intro x; exact ⟨by unfold near; omega, by unfold step near; simp⟩
  apply lift
  · intro x; exact ⟨by unfold near; omega, trivial⟩
  exact lift (fun _ => trivial) base

def compressed (B : Finset ℕ) (m : ℕ) : ℤ :=
  ∑ i ∈ range m, if i ∈ B then 0 else 1

theorem next (B : Finset ℕ) (m : ℕ) :
    compressed B (m+1) = compressed B m + if m ∈ B then 0 else 1 :=
  sum_range_succ _ _

theorem cost (B : Finset ℕ) (m : ℕ) :
    (m : ℤ) ≤ compressed B m + B.card := by
  have hc : (m : ℤ) = compressed B m + ((range m).filter (· ∈ B)).card := by
    rw [compressed, ← sum_boole, ← sum_add_distrib]
    have u (i : ℕ) : (if i ∈ B then (0 : ℤ) else 1) + (if i ∈ B then 1 else 0) = 1 := by
      split <;> simp
    simp only [u, sum_const, card_range, nsmul_eq_mul, mul_one]
  have hh : ((range m).filter (· ∈ B)) ⊆ B := fun i hi => (mem_filter.mp hi).2
  linarith [show (((range m).filter (· ∈ B)).card : ℤ) ≤ B.card by
    exact_mod_cast card_le_card hh]

theorem short (B : Finset ℕ) {i j : ℕ} (h : near i j) :
    |compressed B i - compressed B j| ≤ 1 := by
  unfold near at h
  rcases (show j = i ∨ j = i+1 ∨ i = j+1 by omega) with rfl | rfl | rfl
  · simp
  · rw [next, abs_le]; split <;> omega
  · rw [next, abs_le]; split <;> omega

theorem equal {B : Finset ℕ} {i j : ℕ} (h : near i j) (hi : i ∈ B) (hj : j ∈ B) :
    compressed B i = compressed B j := by
  unfold near at h
  rcases (show j = i ∨ j = i+1 ∨ i = j+1 by omega) with rfl | rfl | rfl
  · rfl
  · simp [next, hi]
  · simp [next, hj]

variable (A : X → Prop) [DecidablePred A] (B : Finset ℕ) (f : X → ℕ)

def increment (x y : X) : ℤ :=
  if A x ∧ A y then compressed B (f y) - compressed B (f x) else 0

variable (symm : ∀ x y, R x y → R y x)
  (adj : ∀ x y, A x → A y → R x y → near (f x) (f y))
  (mem : ∀ x y, A x → ¬A y → R x y → f x ∈ B)

include symm adj mem in
theorem triangle : triangles R (increment A B f) := by
  intro x y z hxy hyz hxz
  have eq (a b c : X) (ha : A a) (hb : A b) (hc : ¬A c)
      (ab : R a b) (ac : R a c) (bc : R b c) :
      compressed B (f a) = compressed B (f b) :=
    equal (adj a b ha hb ab) (mem a c ha hc ac) (mem b c hb hc bc)
  by_cases hx : A x <;> by_cases hy : A y <;> by_cases hz : A z <;>
    simp [increment, hx, hy, hz]
  · rw [eq x y z hx hy hz hxy hxz hyz, sub_self]
  · rw [eq x z y hx hz hy hxz hxy (symm _ _ hyz), sub_self]
  · rw [eq y z x hy hz hx hyz (symm _ _ hxy) (symm _ _ hxz), sub_self]

include symm adj mem in
theorem potential (h : exactOn R) :
    ∃ g : X → ℤ, (∀ x y, R x y → increment A B f x y = g y - g x) ∧
      (∀ x y, R x y → |g y - g x| ≤ 1) := by
  obtain ⟨g, hg⟩ := h _ (triangle A B f symm adj mem)
  refine ⟨g, hg, fun x y hxy => ?_⟩
  rw [← hg x y hxy, increment]
  split
  · rename_i hab
    rw [abs_sub_comm]
    exact short B (adj x y hab.1 hab.2 hxy)
  · simp

#print axioms base
#print axioms lift
#print axioms grid
#print axioms next
#print axioms cost
#print axioms short
#print axioms equal
#print axioms triangle
#print axioms potential

end
end OrourkeSofa.Remote.LevelCost
