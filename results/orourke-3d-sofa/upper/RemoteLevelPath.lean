import RemoteLevelCost

/-! A finite cube with its exterior padded by unoccupied lattice sites.
The potential is normalized at the origin.  Its restriction to the boundary
is zero, so that the estimate survives any number of facet changes. -/

namespace OrourkeSofa.Remote.LevelPath

open LevelCost Finset

noncomputable section

def atSite (x y z : ℕ) : Site := (x,y,z,())

def inside (l a : ℕ) : Prop := 1 ≤ a ∧ a ≤ l

def contains (l : ℕ) (p : Site) : Prop :=
  inside l p.1 ∧ inside l p.2.1 ∧ inside l p.2.2.1

theorem king_symm (p q : Site) (h : king p q) : king q p := by
  unfold king step near at *
  tauto

variable {l : ℕ} {g : Site → ℤ}

theorem line (u : ℕ → ℤ) (hu : ∀ i, |u (i+1) - u i| ≤ 1) (k : ℕ) :
    |u k - u 0| ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [abs_le] at ih ⊢
    have := abs_le.mp (hu k)
    omega

theorem center (hg : ∀ p q, king p q → |g q - g p| ≤ 1) (p : Site)
    (hp : contains l p) :
    |g p - g (atSite 0 0 0)| ≤ 3 * (l : ℤ) := by
  obtain ⟨x,y,z,⟨⟩⟩ := p
  simp only [contains, inside] at hp
  have hx := abs_le.mp (line (fun k => g (atSite k y z))
    (fun k => hg _ _ (by simp [atSite, king, step, near]; omega)) x)
  have hy := abs_le.mp (line (fun k => g (atSite 0 k z))
    (fun k => hg _ _ (by simp [atSite, king, step, near]; omega)) y)
  have hz := abs_le.mp (line (fun k => g (atSite 0 0 k))
    (fun k => hg _ _ (by simp [atSite, king, step, near]; omega)) z)
  change |g (atSite x y z) - g (atSite 0 0 0)| ≤ _
  rw [abs_le]
  omega

theorem constant_line (u : ℕ → ℤ) (hu : ∀ i, u (i+1) = u i) (k : ℕ) : u k = u 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hu, ih]

theorem outside (hg : ∀ p q, king p q → ¬contains l p → g q = g p)
    (p : Site) (hp : ¬contains l p) :
    g p = g (atSite 0 0 0) := by
  obtain ⟨x,y,z,⟨⟩⟩ := p
  simp only [contains] at hp
  have hx (a b : ℕ) (h : ¬inside l a ∨ ¬inside l b) :
      g (atSite x a b) = g (atSite 0 a b) := by
    apply constant_line (fun i => g (atSite i a b))
    exact fun i => hg _ _ (by simp [atSite, king, step, near]; omega)
      (by simp only [atSite, contains]; tauto)
  have hy (a b : ℕ) (h : ¬inside l a ∨ ¬inside l b) :
      g (atSite a y b) = g (atSite a 0 b) := by
    apply constant_line (fun i => g (atSite a i b))
    exact fun i => hg _ _ (by simp [atSite, king, step, near]; omega)
      (by simp only [atSite, contains]; tauto)
  have hz : g (atSite 0 0 z) = g (atSite 0 0 0) := by
    apply constant_line (fun i => g (atSite 0 0 i))
    exact fun i => hg _ _ (by simp [atSite, king, step, near]; omega) (by simp [atSite, contains, inside])
  have h0 : ¬inside l 0 := by simp [inside]
  change g (atSite x y z) = _
  by_cases xx : inside l x
  · rw [hx y z (by tauto), hy 0 z (.inl h0), hz]
  · rw [hy x z (.inl xx), hx 0 z (.inl h0), hz]

theorem chart (A : Site → Prop) [DecidablePred A] (B : Finset ℕ) (f : Site → ℕ)
    (sub : ∀ p, A p → contains l p)
    (adj : ∀ p q, A p → A q → king p q → near (f p) (f q))
    (mem : ∀ p q, A p → ¬A q → king p q → f p ∈ B) :
    ∃ u : Site → ℤ, (∀ p, A p → |u p| ≤ 3 * (l : ℤ)) ∧
      (∀ p q, king p q → ¬contains l p → u q = 0) ∧
      (∀ p q, A p → A q → king p q →
        compressed B (f q) - compressed B (f p) = u q - u p) := by
  obtain ⟨g, he, hg⟩ := potential A B f king_symm adj mem grid
  have out (p q : Site) (hpq : king p q) (hp : ¬contains l p) : g q = g p := by
    have h := he p q hpq
    have ha : ¬A p := fun ha => hp (sub p ha)
    simp [increment, ha] at h
    exact sub_eq_zero.mp h.symm
  refine ⟨fun p => g p - g (atSite 0 0 0), fun p hp => center hg p (sub p hp), ?_, ?_⟩
  · intro p q hpq hp
    change g q - g (atSite 0 0 0) = 0
    rw [out p q hpq hp, outside out p hp, sub_self]
  · intro p q hp hq hpq
    simpa [increment, hp, hq] using he p q hpq

/-- On a shortest walk, f has the value i at step i.
E includes every edge incident to a hub. -/
theorem geodesic (B E : Finset ℕ) (u : ℕ → ℤ) (m : ℕ)
    (hu : ∀ i ≤ m, |u i| ≤ 3 * (l : ℤ))
    (edge : ∀ i < m, i ∉ E →
      compressed B (i+1) - compressed B i = u (i+1) - u i) :
    (m : ℤ) ≤ B.card + 6 * (l : ℤ) + (6 * (l : ℤ) + 1) * E.card := by
  let k : ℤ := 6 * (l : ℤ) + 1
  have hk : 0 ≤ k := by unfold k; omega
  have h (i : ℕ) (hi : i ∈ range m) :
      compressed B (i+1) - compressed B i ≤
        u (i+1) - u i + (if i ∈ E then k else 0) := by
    rw [mem_range] at hi
    by_cases he : i ∈ E
    · have h₁ := abs_le.mp (hu i hi.le)
      have h₂ := abs_le.mp (hu (i+1) hi)
      have h₃ := abs_le.mp (short B (show near (i+1) i by unfold near; omega))
      simp only [he, ↓reduceIte, k]
      omega
    · simp [he, edge i hi he]
  have t := sum_le_sum h
  rw [sum_add_distrib, sum_range_sub, sum_range_sub, ← sum_filter, sum_const,
    nsmul_eq_mul] at t
  have le : (range m).filter (· ∈ E) ⊆ E := fun i hi => (mem_filter.mp hi).2
  have ht := mul_le_mul_of_nonneg_right
    (show (((range m).filter (· ∈ E)).card : ℤ) ≤ E.card by
      exact_mod_cast card_le_card le) hk
  have h0 : compressed B 0 = 0 := by simp [compressed]
  change (m : ℤ) ≤ B.card + 6 * (l : ℤ) + k * E.card
  linarith [cost B m, (abs_le.mp (hu 0 (Nat.zero_le m))).1,
    (abs_le.mp (hu m le_rfl)).2]

#print axioms king_symm
#print axioms line
#print axioms center
#print axioms constant_line
#print axioms outside
#print axioms chart
#print axioms geodesic

end
end OrourkeSofa.Remote.LevelPath
