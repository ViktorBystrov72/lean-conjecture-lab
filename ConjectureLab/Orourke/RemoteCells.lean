module

public import ConjectureLab.Orourke.RemotePassage
public import ConjectureLab.Orourke.RemoteRounding

/-!
# Closed meshes and the two directions of the finite test

A material selection and a labelled walk are the entire finite
certificate. Neither the definition of validity nor the definition of
its largest size quantifies over bodies or continuous motions.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set Relation RemoteGraph

noncomputable section

def step (n : ℕ) : ℝ := 1 / (n : ℝ)
def tol (n : ℕ) : ℝ := 1 + 2 * step n
def ratio (n : ℕ) : ℝ := (n : ℝ) / (n + 4)

lemma step_nonneg (n : ℕ) : 0 ≤ step n := by unfold step; positivity
lemma ratio_nonneg (n : ℕ) : 0 ≤ ratio n := by unfold ratio; positivity

lemma ratio_le (n : ℕ) : ratio n ≤ 1 :=
  (div_le_one (by positivity : 0 < (n : ℝ) + 4)).mpr (by linarith)

lemma ratio_tol {n : ℕ} (hn : 0 < n) : ratio n * (tol n + 2 * step n) ≤ 1 := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold ratio tol step
  field_simp
  exact le_of_eq (by ring)

lemma north_face : north ∈ face := by
  refine ⟨?_,0,by norm_num [north]⟩
  intro i
  fin_cases i <;> norm_num [north]

structure SolidGrid (n : ℕ) (I : Type) where
  cube : I → Set P
  site : I → P
  cover : ∀ p ∈ box, ∃ i, p ∈ cube i
  inside : ∀ i, cube i ⊆ box
  marked : ∀ i, site i ∈ cube i
  radius : ∀ i, ∀ p ∈ cube i, Near p (site i) (step n / 2)
  compact : ∀ i, IsCompact (cube i)
  path : ∀ i, IsPathConnected (cube i)

structure RotationGrid (n : ℕ) (J : Type) where
  cell : J → Set Q
  center : J → Q
  cover : ∀ q ∈ face, ∃ j, q ∈ cell j
  inside : ∀ j, cell j ⊆ face
  marked : ∀ j, center j ∈ cell j
  radius : ∀ j, ∀ q ∈ cell j, ‖quat q - quat (center j)‖ ≤ step n * Real.sqrt 3 / 80
  closed : ∀ j, IsClosed (cell j)
  path : ∀ j, IsPathConnected (cell j)

variable {n : ℕ} {I J : Type} (G : SolidGrid n I) (R : RotationGrid n J)

namespace SolidGrid

def raw (S : Set I) : Set P := ⋃ i : S, G.cube i
def solid (S : Set I) : Set P := (fun p => ratio n • p) '' G.raw S
def occupied (B : Set P) : Set I := {i | (B ∩ G.cube i).Nonempty}
def linked (S : Set I) : Prop :=
  S.Nonempty ∧ ∀ i j : S, ReflTransGen (Meets (fun u : S => G.cube u)) i j

abbrev sites (S : Set I) : S → P := fun i => G.site i

lemma raw_inside (S : Set I) : G.raw S ⊆ box :=
  iUnion_subset (fun i => G.inside i)

lemma solid_inside (S : Set I) : G.solid S ⊆ box := by
  rintro _ ⟨p,hp,rfl⟩
  have h (i : Fin 3) {b : ℝ} (hi : 0 ≤ p i ∧ p i ≤ b) :
      0 ≤ (ratio n • p) i ∧ (ratio n • p) i ≤ b := by
    change 0 ≤ ratio n * p i ∧ ratio n * p i ≤ b
    exact ⟨mul_nonneg (ratio_nonneg n) hi.1,
      (mul_le_of_le_one_left hi.1 (ratio_le n)).trans hi.2⟩
  obtain ⟨x,y,z⟩ := G.raw_inside S hp
  exact ⟨h 0 x,h 1 y,h 2 z⟩

lemma raw_compact [Finite I] (S : Set I) : IsCompact (G.raw S) :=
  isCompact_iUnion (fun i => G.compact i)

lemma scale_cont (k : ℕ) : Continuous (fun p : P => ratio k • p) := by fun_prop

lemma solid_compact [Finite I] (S : Set I) : IsCompact (G.solid S) :=
  (G.raw_compact S).image (scale_cont n)

lemma raw_path {S : Set I} (hS : G.linked S) : IsPathConnected (G.raw S) := by
  obtain ⟨i,hi⟩ := hS.1
  rw [isPathConnected_iff]
  refine ⟨⟨_,mem_iUnion.mpr ⟨⟨i,hi⟩,G.marked i⟩⟩,?_⟩
  intro x hx y hy
  obtain ⟨a,ha⟩ := mem_iUnion.mp hx
  obtain ⟨b,hb⟩ := mem_iUnion.mp hy
  exact passage_of_walk (fun u : S => G.cube u) (G.raw S) (fun _ => id)
    (fun u => G.path u) (fun _ => continuousOn_id)
    (fun u => by rw [image_id]; exact subset_iUnion (fun i : S => G.cube i) u)
    (fun u _ z hz _ => JoinedIn.refl (mem_iUnion.mpr ⟨u,hz⟩)) (hS.2 a b) ha hb

lemma solid_connected {S : Set I} (hS : G.linked S) : IsConnected (G.solid S) :=
  (G.raw_path hS).isConnected.image (fun p : P => ratio n • p) (scale_cont n).continuousOn

lemma body_covered {B : Set P} (hb : B ⊆ box) : B ⊆ G.raw (G.occupied B) := by
  intro p hp
  obtain ⟨i,hi⟩ := G.cover p (hb hp)
  exact mem_iUnion.mpr ⟨⟨i,p,hp,hi⟩,hi⟩

lemma occupied_linked [Finite I] {B : Set P} (hb : B ⊆ box) (hB : IsConnected B) :
    G.linked (G.occupied B) := by
  obtain ⟨p,hp⟩ := hB.nonempty
  obtain ⟨i,hi⟩ := G.cover p (hb hp)
  refine ⟨⟨i,p,hp,hi⟩,?_⟩
  intro a b
  exact walk_of_cover (fun u : G.occupied B => G.cube u) (fun u => (G.compact u).isClosed)
    hB.isPreconnected (fun _ h => mem_iUnion.mp (G.body_covered hb h)) a.property b.property

end SolidGrid

def Node (S : Set I) := {u : Bool × J // accepts u.1 (tol n) (R.center u.2) (G.sites S)}

instance [Finite J] (S : Set I) : Finite (Node G R S) := by unfold Node; infer_instance

abbrev patch {S : Set I} (v : Node G R S) := R.cell v.val.2

def Valid (S : Set I) : Prop :=
  G.linked S ∧ ∃ a b : Node G R S, a.val.1 = false ∧ north ∈ patch G R a ∧
    b.val.1 = true ∧ tall (tol n) (R.center b.val.2) (G.sites S) ∧
    ReflTransGen (Meets (patch G R)) a b

lemma select_points {B : Set P} (hb : B ⊆ box) {q : Q} {j : J} (hj : q ∈ R.cell j) :
    (∀ l, accepts l 1 q (pts B) →
      accepts l (tol n) (R.center j) (G.sites (G.occupied B))) ∧
    (tall 1 q (pts B) → tall (tol n) (R.center j) (G.sites (G.occupied B))) := by
  have pick (i : G.occupied B) : ∃ p : B, (p : P) ∈ G.cube i := by
    obtain ⟨p,hp,hi⟩ := i.property
    exact ⟨⟨p,hp⟩,hi⟩
  choose f hf using pick
  exact transfer f (step_nonneg n) (R.inside j (R.marked j)) (R.inside j hj)
    (by rw [norm_sub_rev]; exact R.radius j q hj)
    (fun p => hb p.property) (fun i => (G.radius i _ (hf i)).symm)

/-- The rotation trace need only be connected. -/
theorem encode_trace [Finite I] [Finite J] {B : Set P} (hb : B ⊆ box) (hB : IsConnected B)
    {T : Set Q} (ht : IsPreconnected T) (hf : T ⊆ face)
    (h : ∀ q ∈ T, ∃ l, accepts l 1 q (pts B))
    (h₀ : north ∈ T) (hl : accepts false 1 north (pts B))
    {r : Q} (h₁ : r ∈ T) (hu : accepts true 1 r (pts B)) (hy : tall 1 r (pts B)) :
    Valid G R (G.occupied B) := by
  obtain ⟨i,hi⟩ := R.cover north (hf h₀)
  obtain ⟨j,hj⟩ := R.cover r (hf h₁)
  have endWas := select_points G R hb hj
  let a : Node G R (G.occupied B) := ⟨(false,i),(select_points G R hb hi).1 false hl⟩
  let b : Node G R (G.occupied B) := ⟨(true,j),endWas.1 true hu⟩
  refine ⟨G.occupied_linked hb hB,a,b,rfl,hi,rfl,endWas.2 hy,?_⟩
  refine walk_of_cover (patch G R) (fun v => R.closed v.val.2) ht ?_
    ⟨north,h₀,hi⟩ ⟨r,h₁,hj⟩
  intro q hq
  obtain ⟨k,hk⟩ := R.cover q (hf hq)
  obtain ⟨l,hl'⟩ := h q hq
  exact ⟨⟨(l,k),(select_points G R hb hk).1 l hl'⟩,hk⟩

theorem encode [Finite I] [Finite J] {B : Set P} (hb : B ⊆ box) (hB : IsConnected B)
    (hp : passage B) : Valid G R (G.occupied B) := by
  obtain ⟨g,h,hg,hh,hp⟩ := hp
  let f := fun t => (hp.somePath t).1
  have hg' : g ∈ positions B := by simpa using hp.somePath_mem 0
  have hh' : h ∈ positions B := by simpa using hp.somePath_mem 1
  have hl := of_lower hg' (fun p h => (hg.2 p h).2.2)
  rw [hg.1] at hl
  have he := end_tests hh' hh
  refine encode_trace G R hb hB (isPreconnected_range (f:=f) hp.somePath.continuous.fst)
    ?_ ?_ ⟨0,by simp [f,hg.1]⟩ hl ⟨1,by simp [f]⟩ he.1 he.2
  · rintro _ ⟨t,rfl⟩
    exact (hp.somePath_mem t).1
  · rintro _ ⟨t,rfl⟩
    exact one_label hb (hp.somePath_mem t)

end
end OrourkeSofa.Remote
