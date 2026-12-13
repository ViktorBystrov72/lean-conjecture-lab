module

public import ConjectureLab.Pack18.FastVertex

/-! # Substitution of the specialized vertex test in row proofs -/
@[expose] public section
namespace ConjectureLab.Pack18.Clip.Fast

def localOp (mat : Matrix) (s : Input) (K : Nat) (m : Mark)
    (i : Nat) (ps : Poly) (c : Nat) : Option Poly :=
  let z := Code.arg c
  let o := mat.octet i
  match Code.op c with
  | 4 => remove ps c (o.nearest m (Code.label (z/4)) (z%4))
  | 5 =>
    let j := Code.label z
    if s.used j && m != j then remove ps c (o.avoid K i j) else none
  | _ => step s K i m ps c

theorem localOp_eq (mat : Matrix) (s : Input) (K : Nat) (m : Mark) :
    localOp mat s K m = mat.localStep s K m := by
  funext i p c
  simp only [localOp,Matrix.localStep,remove_eq]
  rfl

theorem localRow (s : Input) (K : Nat) (mat : Matrix) (hm : mat.Matches K)
    (m : Mark) (r : Row) (d : Certified s K m r)
    (es : List Edit) (r' : Row) (run : amend (localOp mat s K m) 0 r es = some r') :
    Certified s K m r' := by
  rw [localOp_eq] at run
  exact fastLocalRow s K mat hm m r d es r' run

def pairOp (mat : Matrix) (v : Table) (i : Nat) (ps : Poly) (c : Nat) :=
  remove ps c (mat.batch i v false)

theorem pairOp_eq (mat : Matrix) (v : Table) : pairOp mat v = mat.hit v := by
  funext i ps c
  exact remove_eq _ _ _

theorem transfer (s : Input) (K : Nat) (mat : Matrix) (hm : mat.Matches K)
    (m : Mark) (r : Row) (d : Certified s K m r)
    (j : Mark) (v : Table) (supply : Exported s K j v) (ne : (m != j) = true)
    (es : List Edit) (r' : Row) (run : amend (pairOp mat v) 0 r es = some r') :
    Certified s K m r' := by
  rw [pairOp_eq] at run
  exact Clip.transfer s K mat hm m r d j v supply ne es r' run

def scan (mat : Matrix) (v : Table) : Nat → Row → Bool
  | _, [] => true
  | i, p::r => (p.isEmpty || cycle (mat.batch i v true) p) && scan mat v (i+1) r

theorem scan_eq (mat : Matrix) (v : Table) (i : Nat) (r : Row) :
    scan mat v i r = mat.scan v i r := by
  induction r generalizing i with
  | nil => rfl
  | cons p r ih => rw [scan,Matrix.scan,cycle_eq,ih]

theorem publish (s : Input) (K : Nat) (mat : Matrix) (hm : mat.Matches K)
    (m : Mark) (r : Row) (d : Certified s K m r) (v : Table)
    (ok : v.ordered K && scan mat v 0 r) :
    Exported s K m v := by
  rw [scan_eq] at ok
  exact Clip.publish s K mat hm m r d v ok

end ConjectureLab.Pack18.Clip.Fast
