module

/-!
# An integer certificate for a strict interior mark

A slab [a/K,b/K] contains a continuum of orientations. In its midpoint frame,
write u = A x + B y and v = A y + B (N - x), with x,y in billionths. The shift
keeps every stored quantity nonnegative. A strip partitions the u projection.
A list of overlapping mark intervals covers every v compatible with the walls.
The soundness proof in RackGeometry handles all real points of a strip.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Rack

def D : Nat := 1000000000
def N : Nat := 4822876000
def K : Nat := 8192
def radius : Nat := 499995000

def digits : List (Nat × Nat) :=
  [(359,797), (359,1203), (390,390), (390,1610), (617,617), (617,1383), (716,1000),
   (797,359), (797,1641), (1000,716), (1000,1000), (1000,1284), (1203,359),
   (1203,1641), (1284,1000), (1383,617), (1383,1383), (1610,390),
   (1610,1610), (1641,797), (1641,1203)]

def mx (i : Nat) := (digits.getD i (0,0)).1 * (N / 2000)
def my (i : Nat) := (digits.getD i (0,0)).2 * (N / 2000)

structure Frame where
  A : Nat
  B : Nat
  Q : Nat
  w : Nat
  h : Nat

def frame (a b w h : Nat) : Frame :=
  ⟨4*K*K - (a+b)*(a+b), 4*K*(a+b), 4*K*K + (a+b)*(a+b), w, h⟩

def Frame.cap (f : Frame) := N - f.w
def Frame.u (f : Frame) (i : Nat) := f.A * mx i + f.B * my i
def Frame.v (f : Frame) (i : Nat) := f.A * my i + f.B * (N - mx i)

/-- A lower bound from either original wall or the whole v projection. -/
def below (f : Frame) (l r i : Nat) : Bool :=
  let v := f.v i
  let Q2 := f.Q*f.Q
  v ≤ (f.A+f.B)*f.w + f.h ||
  f.B*v + Q2*f.cap ≤ f.A*l + f.B*f.B*N + f.B*f.h ||
  f.A*v + f.B*r ≤ Q2*f.w + f.A*f.B*N + f.A*f.h

def above (f : Frame) (l r i : Nat) : Bool :=
  let v := f.v i
  let Q2 := f.Q*f.Q
  (f.A+f.B)*f.cap ≤ v + f.h ||
  f.A*r + f.B*f.B*N ≤ f.B*(v+f.h) + Q2*f.w ||
  Q2*f.cap + f.A*f.B*N ≤ f.A*(v+f.h) + f.B*l

def across (f : Frame) (l r i : Nat) : Bool :=
  i < 21 && f.u i ≤ l + f.h && r ≤ f.u i + f.h

def chain (f : Frame) (l r : Nat) : Nat → List Nat → Bool
  | i, [] => across f l r i && above f l r i
  | i, j :: rest =>
    across f l r i && f.v j ≤ f.v i + 2*f.h && chain f l r j rest

structure Strip where
  right : Nat
  first : Nat
  more : List Nat

def strips (f : Frame) : Nat → List Strip → Bool
  | _, [] => false
  | l, s :: rest =>
    below f l s.right s.first && chain f l s.right s.first s.more &&
      ((f.A + f.B)*f.cap ≤ s.right || strips f s.right rest)

structure Slab where
  last : Nat
  w : Nat
  h : Nat
  columns : List Strip

def wall (k w : Nat) : Bool :=
  2*w*(K*K+k*k) ≤ D*(K*K-k*k+2*k*K)

def good (a : Nat) (s : Slab) : Bool :=
  let b := s.last
  let f := frame a b s.w s.h
  a < b && b ≤ K && s.w ≤ N &&
  wall a s.w && wall b s.w &&
  f.h * (K + (b-a)) ≤ radius * f.Q * K &&
  strips f ((f.A+f.B)*s.w) s.columns

def check : Nat → List Slab → Bool
  | a, [] => a == K
  | a, s :: rest => good a s && check s.last rest

end ConjectureLab.Pack18.Rack
