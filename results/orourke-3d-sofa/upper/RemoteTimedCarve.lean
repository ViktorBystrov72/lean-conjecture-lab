import RemoteTimedPassage

/-!
# Search by time tables alone

Fix the samples before selecting any material. The legal sites form
a finite graph. Maximizing over its components removes the search
over all subsets of the material box.
-/

namespace OrourkeSofa.Remote.TimedCarve

section

open Relation Discrete FiniteSearch TimedCode TimeMesh PoseSamples
variable {n R : ℕ} (M : ℚ) (D : ℕ → ℕ) (A : Tick n → Code n R)

def keep (i : Index n) := TimedCode.entry (5/(n:ℚ)) (atSite (A 0) i) ∧
  TimedCode.exit M (5/(n:ℚ)) (atSite (A (Fin.last n)) i) ∧
  ∀ a, TimedCode.room M (5/(n:ℚ)) (atSite (A a) i)

instance (i : Index n) : Decidable (keep M A i) := by
  unfold keep TimedCode.entry TimedCode.exit TimedCode.room
  infer_instance

def mask := Finset.univ.filter (keep M A)

def component (U : Finset (Index n)) (s : U) :=
  Finset.univ.filter (fun i : Index n => ∃ t : U, t.val = i ∧ reachable (cubeEdge U) s t)

def search (M v : ℚ) (R : ℕ) (D : ℕ → ℕ) (n : ℕ) :=
  ∃ A : Tick n → Code n R, TimedCode.speed D A ∧
    ∃ s : mask M A, v ≤ size (component (mask M A) s)

instance (v : ℚ) : Decidable (search M v R D n) := by unfold search; infer_instance

theorem masked (S : Finset (Index n)) : TimedCode.walls M S A ↔ S ⊆ mask M A := by
  constructor
  · rintro ⟨en,ex,r⟩ i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,en ⟨i,hi⟩,ex ⟨i,hi⟩,fun a => r a ⟨i,hi⟩⟩
  · intro h
    have k (i : S) : keep M A i.val := (Finset.mem_filter.mp (h i.property)).2
    exact ⟨fun i => (k i).1,fun i => (k i).2.1,fun a i => (k i).2.2 a⟩

variable {S U : Finset (Index n)} {s t : U}

theorem hit (h : ReflTransGen (cubeEdge U) s t) : t.val ∈ component U s :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,rfl,(reachable_iff _).mpr h⟩

theorem stays (U : Finset (Index n)) (s : U) : component U s ⊆ U := by
  intro i hi
  obtain ⟨t,rfl,_⟩ := (Finset.mem_filter.mp hi).2
  exact t.property

theorem backwards (h : ReflTransGen (cubeEdge U) s t) :
    ReflTransGen (cubeEdge U) t s := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head (fun i => ⟨(e i).2,(e i).1⟩) ih

theorem path (h : ReflTransGen (cubeEdge U) s t) :
    ReflTransGen (cubeEdge (component U s))
      ⟨s.val,hit (s:=s) .refl⟩ ⟨t.val,hit h⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail e

theorem connected (U : Finset (Index n)) (s : U) : Discrete.connected (component U s) := by
  refine ⟨⟨s.val,hit .refl⟩,?_⟩
  have join (i : component U s) : ReflTransGen (cubeEdge (component U s))
      ⟨s.val,hit (s:=s) .refl⟩ i := by
    obtain ⟨i,hi⟩ := i
    obtain ⟨t,rfl,k⟩ := (Finset.mem_filter.mp hi).2
    exact path ((reachable_iff _).mp k)
  exact fun a b => (reachable_iff _).mpr ((backwards (join a)).trans (join b))

theorem extend (h : Discrete.connected S) (sub : S ⊆ U) :
    ∃ s : U, S ⊆ component U s := by
  obtain ⟨i,hi⟩ := h.1
  let f : S → U := fun a => ⟨a.val,sub a.property⟩
  refine ⟨f ⟨i,hi⟩,fun j hj => ?_⟩
  have g := (reachable_iff _).mp (h.2 ⟨i,hi⟩ ⟨j,hj⟩)
  exact hit (ReflTransGen.lift (p:=cubeEdge U) f (fun _ _ e => e) _ _ g)

theorem equivalent (v : ℚ) : search M v R D n ↔ passes M v R D n := by
  constructor
  · rintro ⟨B,p,u,b⟩
    refine ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,B,connected _ u,?_,p⟩,b⟩
    exact (masked M B _).mpr (stays _ _)
  · rintro ⟨T,h,b⟩
    obtain ⟨B,k,r,p⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨u,c⟩ := extend k ((masked M B _).mp r)
    refine ⟨B,p,u,b.trans ?_⟩
    unfold size
    have := Finset.card_le_card c
    gcongr

theorem ordinary (hm : 0 < (M:ℝ)) (v : ℚ) :
    (∃ w ∈ physicalVolumes M, (v:ℝ) ≤ w) ↔ ∃ R D, ∀ n, 0 < n → search M v R D n := by
  simp only [equivalent,TimedPassage.rational hm]

#print axioms masked
#print axioms hit
#print axioms stays
#print axioms backwards
#print axioms path
#print axioms connected
#print axioms extend
#print axioms equivalent
#print axioms ordinary

end
end OrourkeSofa.Remote.TimedCarve
