import RemotePadded

/-!
# Elimination of translations for the padded corridor

No optimization over translations remains. Every failure has a witness
of at most four sites. All inequalities compare coordinate differences.
-/

namespace OrourkeSofa.Remote.WallTests

open Set Padded
noncomputable section

variable {I : Type} {M e : ℝ}

def places (p : I → P) (F : P → Prop) := ∃ t : P, ∀ i, F (p i + t)

def strip (p : I → P) (k : Fin 3) (e : ℝ) := ∀ i j, p i k - p j k ≤ 1+2*e

def tests (p : I → P) (M e : ℝ) :=
  (∀ i j, p i 1-p j 1 ≤ M+2+2*e) ∧
  (∀ i j r, p r 0-p i 0 ≤ 1+2*e ∨ p i 1-p j 1 ≤ 1+2*e) ∧
  (∀ i j s, p j 2-p s 2 ≤ 1+2*e ∨ p i 1-p j 1 ≤ 1+2*e) ∧
  (∀ i j r s, p r 0-p i 0 ≤ 1+2*e ∨ p j 2-p s 2 ≤ 1+2*e ∨ M-2*e ≤ p j 1-p i 1)

theorem necessary {p : I → P} (h : places p (room M e)) : tests p M e := by
  obtain ⟨t,h⟩ := h
  simp only [room,Pi.add_apply] at h
  refine ⟨fun i j => ?_,fun i j r => ?_,fun i j s => ?_,fun i j r s => ?_⟩
  · linarith only [(h i).2.2.1,(h j).2.1]
  · rcases (h i).2.2.2.2.1 with a|a
    · left; linarith only [a,(h r).1]
    · right; linarith only [a,(h j).2.1]
  · rcases (h j).2.2.2.2.2 with a|a
    · right; linarith only [a,(h i).2.2.1]
    · left; linarith only [a,(h s).2.2.2.1]
  · rcases (h i).2.2.2.2.1 with a|a
    · left; linarith only [a,(h r).1]
    right
    rcases (h j).2.2.2.2.2 with b|b
    · right; linarith only [a,b]
    · left; linarith only [b,(h s).2.2.2.1]

theorem extremum [Finite I] [Nonempty I] (f : I → ℝ) : ∃ i, ∀ j, f j ≤ f i := by
  obtain ⟨i,_,h⟩ := Set.exists_max_image univ f finite_univ univ_nonempty
  exact ⟨i,fun j => h j trivial⟩

theorem low [Finite I] [Nonempty I] (f : I → ℝ) : ∃ i, ∀ j, f i ≤ f j := by
  obtain ⟨i,_,h⟩ := Set.exists_min_image univ f finite_univ univ_nonempty
  exact ⟨i,fun j => h j trivial⟩

theorem sufficient [Finite I] {p : I → P} (hm : 0 < M) (h : tests p M e) :
    places p (room M e) := by
  rcases isEmpty_or_nonempty I with empty|filled
  · exact ⟨0,fun i => (empty.false i).elim⟩
  obtain ⟨r,hr⟩ := extremum (fun i => p i 0)
  obtain ⟨s,hs⟩ := low (fun i => p i 2)
  let b (i : I) := if p i 2-p s 2 ≤ 1+2*e then -e-p i 1 else M+1-e-p i 1
  obtain ⟨j,hj⟩ := extremum b
  obtain ⟨height,first,last,opposite⟩ := h
  refine ⟨![1+e-p r 0,b j,-e-p s 2],?_⟩
  intro i
  change p i 0+(1+e-p r 0) ≤ 1+e ∧ -e ≤ p i 1+b j ∧ p i 1+b j ≤ M+2+e ∧
    -e ≤ p i 2+(-e-p s 2) ∧ (-e ≤ p i 0+(1+e-p r 0) ∨ p i 1+b j ≤ 1+e) ∧
    (M+1-e ≤ p i 1+b j ∨ p i 2+(-e-p s 2) ≤ 1+e)
  have bi : -e-p i 1 ≤ b i := by unfold b; split <;> linarith
  refine ⟨by linarith [hr i],by linarith [hj i],?_,by linarith [hs i],?_,?_⟩
  · by_cases side : p j 2 - p s 2 ≤ 1+2*e
    · rw [show b j = -e-p j 1 from ite_eq_left side]
      linarith only [height i j]
    · rw [show b j = M+1-e-p j 1 from ite_eq_right side]
      linarith only [(last i j s).resolve_left side]
  · rcases le_or_gt (p r 0-p i 0) (1+2*e) with x|x
    · left; linarith
    right
    by_cases side : p j 2 - p s 2 ≤ 1+2*e
    · rw [show b j = -e-p j 1 from ite_eq_left side]
      linarith only [(first i j r).resolve_left x.not_ge]
    · rw [show b j = M+1-e-p j 1 from ite_eq_right side]
      linarith only [((opposite i j r s).resolve_left x.not_ge).resolve_left side]
  · by_cases side : p i 2 - p s 2 ≤ 1+2*e
    · right; linarith
    · left
      have le := hj i
      rw [show b i = M+1-e-p i 1 from ite_eq_right side] at le
      linarith

theorem walls [Finite I] (p : I → P) (hm : 0 < M) (e : ℝ) :
    places p (room M e) ↔ tests p M e := ⟨necessary,sufficient hm⟩

theorem entry [Finite I] (p : I → P) (e : ℝ) :
    places p (start e) ↔ strip p 1 e ∧ strip p 2 e := by
  constructor
  · rintro ⟨t,h⟩
    simp only [start,Pi.add_apply] at h
    exact ⟨fun i j => by linarith [(h i).2.2.1,(h j).2.1],
      fun i j => by linarith [(h i).2.2.2.2,(h j).2.2.2.1]⟩
  rintro ⟨a,b⟩
  rcases isEmpty_or_nonempty I with empty|filled
  · exact ⟨0,fun i => (empty.false i).elim⟩
  obtain ⟨r,hr⟩ := extremum (fun i => p i 0)
  obtain ⟨s,hs⟩ := low (fun i => p i 1)
  obtain ⟨u,hu⟩ := low (fun i => p i 2)
  refine ⟨![1+e-p r 0,-e-p s 1,-e-p u 2],?_⟩
  intro i
  simp [start]
  exact ⟨by linarith [hr i],by linarith [hs i],by linarith [a i s],
    by linarith [hu i],by linarith [b i u]⟩

theorem exit [Finite I] (p : I → P) (M e : ℝ) :
    places p (finish M e) ↔ strip p 0 e ∧ strip p 1 e := by
  constructor
  · rintro ⟨t,h⟩
    simp only [finish,Pi.add_apply] at h
    exact ⟨fun i j => by linarith [(h i).2.1,(h j).1],
      fun i j => by linarith [(h i).2.2.2.1,(h j).2.2.1]⟩
  rintro ⟨a,b⟩
  rcases isEmpty_or_nonempty I with empty|filled
  · exact ⟨0,fun i => (empty.false i).elim⟩
  obtain ⟨r,hr⟩ := low (fun i => p i 0)
  obtain ⟨s,hs⟩ := low (fun i => p i 1)
  obtain ⟨u,hu⟩ := low (fun i => p i 2)
  refine ⟨![-e-p r 0,M+1-e-p s 1,-e-p u 2],?_⟩
  intro i
  simp [finish]
  exact ⟨by linarith [hr i],by linarith [a i r],by linarith [hs i],
    by linarith [b i s],by linarith [hu i]⟩

#print axioms necessary
#print axioms extremum
#print axioms low
#print axioms sufficient
#print axioms walls
#print axioms entry
#print axioms exit

end
end OrourkeSofa.Remote.WallTests
