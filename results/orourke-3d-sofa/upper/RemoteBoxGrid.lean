import RemoteBoxCut

/-!
# Unions of closed boxes separated by coordinate cuts

A finite binary tree gives the complexity used in the volume
inequality. An additional cut preserves the number of leaves,
including empty leaves. Repeated bisection approximates any compact
set from outside in the sup metric.
-/

namespace OrourkeSofa.Remote.BoxGrid

open Set MeasureTheory BoxCut
noncomputable section

inductive Grid : ℕ → Set P → Prop where
  | empty : Grid 1 ∅
  | block (l u : P) : Grid 1 (Icc l u)
  | join {m n : ℕ} {A B : Set P} (i : Fin 3) (s : ℝ) (a : Grid m A) (b : Grid n B)
      (h : A ⊆ BoxCut.low i s) (k : B ⊆ BoxCut.high i s) : Grid (m+n) (A ∪ B)

variable {A B : Set P} {l u : P} {i : Fin 3} {m n : ℕ} {t δ : ℝ}

theorem compact (g : Grid n A) : IsCompact A := by
  induction g with
  | empty => exact isCompact_empty
  | block => exact isCompact_Icc
  | join _ _ _ _ _ _ a b => exact a.union b

theorem positive (g : Grid n A) : 0 < n := by
  induction g <;> omega

theorem bottom (l u : P) (i : Fin 3) (t : ℝ) : Grid 1 (Icc l u ∩ BoxCut.low i t) := by
  let v := fun j => if j = i then min (u j) t else u j
  have e : Icc l u ∩ BoxCut.low i t = Icc l v := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨a,fun j => ?_⟩
      by_cases h : j = i
      · subst j
        simpa [v] using (le_min (b i) (show x i ≤ t from c))
      simpa [v,h] using b j
    rintro ⟨a,b⟩
    have h : x i ≤ min (u i) t := by simpa [v] using b i
    refine ⟨⟨a,fun j => ?_⟩,h.trans (min_le_right _ _)⟩
    by_cases e : j = i
    · subst j
      exact h.trans (min_le_left _ _)
    simpa [v,e] using b j
  rw [e]
  exact .block _ _

theorem top (l u : P) (i : Fin 3) (t : ℝ) : Grid 1 (Icc l u ∩ BoxCut.high i t) := by
  let v := fun j => if j = i then max (l j) t else l j
  have e : Icc l u ∩ BoxCut.high i t = Icc v u := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨fun j => ?_,b⟩
      by_cases h : j = i
      · subst j
        simpa [v] using (max_le (a i) (show t ≤ x i from c))
      simpa [v,h] using a j
    rintro ⟨a,b⟩
    have h : max (l i) t ≤ x i := by simpa [v] using a i
    refine ⟨⟨fun j => ?_,b⟩,(le_max_right _ _).trans h⟩
    by_cases e : j = i
    · subst j
      exact (le_max_left _ _).trans h
    simpa [v,e] using a j
  rw [e]
  exact .block _ _

theorem clip (g : Grid n A) (i : Fin 3) (t : ℝ) :
    Grid n (A ∩ BoxCut.low i t) ∧ Grid n (A ∩ BoxCut.high i t) := by
  induction g with
  | empty =>
    simp only [empty_inter]
    exact ⟨.empty,.empty⟩
  | block l u => exact ⟨bottom l u i t,top l u i t⟩
  | join j s _ _ h k a b =>
    rw [union_inter_distrib_right,union_inter_distrib_right]
    exact ⟨.join j s a.1 b.1 (inter_subset_left.trans h) (inter_subset_left.trans k),
      .join j s a.2 b.2 (inter_subset_left.trans h) (inter_subset_left.trans k)⟩

def near (T A : Set P) (δ : ℝ) := ∀ x ∈ T, ∃ y ∈ A, ∀ j, |x j-y j| ≤ δ

theorem bisection (A : Set P) (l u : P) (d : Fin 3 → ℕ)
    (w : ∀ i, u i-l i ≤ 2^(d i)*δ) :
    ∃ n T, Grid n T ∧ A ∩ Icc l u ⊆ T ∧ T ⊆ Icc l u ∧ near T A δ := by
  generalize e : ∑ i, d i = n
  induction n using Nat.strong_induction_on generalizing d l u with
  | ind n ih =>
    by_cases z : ∀ i, d i = 0
    · by_cases g : (A ∩ Icc l u).Nonempty
      · obtain ⟨x,b,c⟩ := g
        refine ⟨1,_,.block l u,inter_subset_right,Subset.refl _,fun y hy => ⟨x,b,fun j => ?_⟩⟩
        have a : u j - l j ≤ δ := by simpa [z j] using w j
        exact abs_le.mpr ⟨by linarith [c.2 j,hy.1 j],by linarith [c.1 j,hy.2 j]⟩
      exact ⟨1,∅,.empty,fun _ hx => False.elim (g ⟨_,hx⟩),empty_subset _,fun _ h => False.elim h⟩
    push Not at z
    obtain ⟨i,hi⟩ := z
    let r (j : Fin 3) := if j = i then d j - 1 else d j
    have small : ∑ j, r j < n := by
      rw [← e]
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
      · unfold r
        split <;> omega
      simp only [r,ite_true]
      omega
    let t := (l i+u i)/2
    let mid (v : P) (j) := if j = i then t else v j
    have half : 2^(d i)*δ = 2*(2^(r i)*δ) := by
      have f : d i = r i + 1 := by simp [r]; omega
      rw [f,pow_succ]
      ring
    have left (j) : mid u j - l j ≤ 2^(r j)*δ := by
      by_cases h : j = i
      · subst j
        simp only [mid,ite_true,t]
        linarith [w i]
      simpa [mid,r,h] using w j
    have right (j) : u j - mid l j ≤ 2^(r j)*δ := by
      by_cases h : j = i
      · subst j
        simp only [mid,ite_true,t]
        linarith [w i]
      simpa [mid,r,h] using w j
    obtain ⟨m,U,g,a,b,c⟩ := ih _ small l (mid u) r left rfl
    obtain ⟨k,V,f,p,q,h⟩ := ih _ small (mid l) u r right rfl
    have h1 : U ⊆ BoxCut.low i t := fun x hx => by simpa [BoxCut.low,mid] using (b hx).2 i
    have h2 : V ⊆ BoxCut.high i t := fun x hx => by simpa [BoxCut.high,mid] using (q hx).1 i
    refine ⟨m+k,_,.join i t g f h1 h2,?_,?_,fun x hx => hx.elim (c x) (h x)⟩
    · rintro x ⟨hx,hb,ht⟩
      rcases le_total (x i) t with s|s
      · refine Or.inl (a ⟨hx,hb,fun j => ?_⟩)
        by_cases g : j = i
        · subst j; simpa [mid] using s
        simpa [mid,g] using ht j
      refine Or.inr (p ⟨hx,fun j => ?_,ht⟩)
      by_cases g : j = i
      · subst j; simpa [mid] using s
      simpa [mid,g] using hb j
    rintro x (hx|hx)
    · have g := b hx
      refine ⟨g.1,fun j => ?_⟩
      by_cases e : j = i
      · subst j
        have d := g.2 i
        simp only [mid,ite_true,t] at d
        linarith [g.1 i]
      simpa [mid,e] using g.2 j
    have g := q hx
    refine ⟨fun j => ?_,g.2⟩
    by_cases e : j = i
    · subst j
      have d := g.1 i
      simp only [mid,ite_true,t] at d
      linarith [g.2 i]
    simpa [mid,e] using g.1 j

theorem approximate (c : IsCompact A) (h : 0 < δ) :
    ∃ n T, Grid n T ∧ A ⊆ T ∧ near T A δ := by
  obtain ⟨r,_,b⟩ := BoxCut.box c
  obtain ⟨m,g⟩ := exists_nat_gt (2*r/δ)
  have p : 2*r/δ ≤ (2:ℝ)^m := g.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le)
  obtain ⟨n,T,f,u,_,z⟩ := bisection (δ:=δ) A (fun _ => -r) (fun _ => r) (fun _ => m)
    (fun _ => by linarith [(div_le_iff₀ h).mp p])
  exact ⟨n,T,f,fun _ hx => u ⟨hx,b hx⟩,z⟩

#print axioms compact
#print axioms positive
#print axioms bottom
#print axioms top
#print axioms clip
#print axioms bisection
#print axioms approximate

end
end OrourkeSofa.Remote.BoxGrid
