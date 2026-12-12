module

public import ConjectureLab.Orourke.RemoteFinite

/-!
# An executable integer definition of the series coefficients

No real numbers, classical decisions, or external computation are used
in the definitions below. The unoptimized finite enumerations serve as
a reference. The directed-height enumeration in REMOTE_HEIGHTS.md is
substantially smaller.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Discrete

open FiniteSearch

variable {n : ℕ}

abbrev Z3 := Fin 3 → ℤ
abbrev Z4 := Fin 4 → ℤ

def m (n : ℕ) : ℤ := 80 * (n : ℤ)

def center (j : Facet n) : Z4 := fun k =>
  if k = j.1 then (if j.2.1 then m n else -m n)
  else 2 * ((j.2.2 k).val : ℤ) + 1 - m n

def radius (j : Facet n) (k : Fin 4) : ℤ := if k = j.1 then 0 else 1
def lo (j : Facet n) (k : Fin 4) : ℤ := center j k - radius j k
def hi (j : Facet n) (k : Fin 4) : ℤ := center j k + radius j k
def pole (n : ℕ) : Z4 := ![m n,0,0,0]

def touches (j l : Facet n) : Prop :=
  ∀ k, lo j k ≤ hi l k ∧ lo l k ≤ hi j k

def starts (j : Facet n) : Prop :=
  ∀ k, lo j k ≤ pole n k ∧ pole n k ≤ hi j k

def neighbors (i j : Index n) : Prop :=
  ∀ k, (i k).val ≤ (j k).val+1 ∧ (j k).val ≤ (i k).val+1

instance (j l : Facet n) : Decidable (touches j l) := by unfold touches; infer_instance
instance (j : Facet n) : Decidable (starts j) := by unfold starts; infer_instance
instance (i j : Index n) : Decidable (neighbors i j) := by unfold neighbors; infer_instance

def normSq (q : Z4) := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

def action (q : Z4) (p : Z3) : Z3 :=
  let a := q 0
  let b := q 1
  let c := q 2
  let d := q 3
  ![(a^2+b^2-c^2-d^2)*p 0 + 2*(b*c-a*d)*p 1 + 2*(b*d+a*c)*p 2,
    2*(b*c+a*d)*p 0 + (a^2-b^2+c^2-d^2)*p 1 + 2*(c*d-a*b)*p 2,
    2*(b*d-a*c)*p 0 + 2*(c*d+a*b)*p 1 + (a^2-b^2-c^2+d^2)*p 2]

def point (i : Index n) : Z3 := fun k => (i k).val
def valueAt (j : Facet n) (i : Index n) := action (center j) (point i)
def threshold (j : Facet n) : ℤ := ((n : ℤ)+2) * normSq (center j)

def gate (j : Facet n) (k : Fin 3) (a b : Index n) : Prop :=
  valueAt j a k - valueAt j b k ≤ threshold j

instance (j : Facet n) (k : Fin 3) (a b : Index n) : Decidable (gate j k a b) := by
  unfold gate
  infer_instance

variable (S : Finset (Index n))

def slab (j : Facet n) (k : Fin 3) := ∀ a b : S, gate j k a b

def lower (j : Facet n) := slab S j 2 ∧
  ∀ a b c : S, gate j 0 b a ∨ gate j 1 a c

def upper (j : Facet n) := slab S j 0 ∧
  ∀ a b c : S, gate j 2 a b ∨ gate j 1 c a

def retained (v : Bool × Facet n) := if v.1 then upper S v.2 else lower S v.2

instance (j : Facet n) (k : Fin 3) : Decidable (slab S j k) := by unfold slab; infer_instance
instance (j : Facet n) : Decidable (lower S j) := by unfold lower; infer_instance
instance (j : Facet n) : Decidable (upper S j) := by unfold upper; infer_instance
instance (v : Bool × Facet n) : Decidable (retained S v) := by
  unfold retained
  split <;> infer_instance

abbrev Vertex := {v : Bool × Facet n // retained S v}

def cubeEdge (a b : S) := neighbors a.val b.val
def edge (a b : Vertex S) := touches a.val.2 b.val.2

instance : DecidableRel (cubeEdge S) := fun _ _ => by unfold cubeEdge; infer_instance
instance : DecidableRel (edge S) := fun _ _ => by unfold edge; infer_instance

def connected := S.Nonempty ∧ ∀ a b : S, reachable (cubeEdge S) a b

def success : Prop := connected S ∧ ∃ a b : Vertex S, a.val.1 = false ∧ starts a.val.2 ∧
  b.val.1 = true ∧ slab S b.val.2 1 ∧ reachable (edge S) a b

instance : Decidable (connected S) := by unfold connected; infer_instance
instance : Decidable (success S) := by unfold success; infer_instance

def coefficient (n : ℕ) : ℕ :=
  (Finset.univ.filter (success (n:=n))).sup Finset.card

def dyadic (k : ℕ) := coefficient (2^k)
def digit (k : ℕ) := 8 * dyadic k - dyadic (k+1)

end OrourkeSofa.Remote.Discrete
