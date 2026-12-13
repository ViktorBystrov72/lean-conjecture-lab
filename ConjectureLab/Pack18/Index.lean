module

public import ConjectureLab.Pack18.SharedGrid

/-! # Logarithmic access to a row of direction costs -/
@[expose] public section
namespace ConjectureLab.Pack18.Clip
open Packed

inductive Index where
  | leaf (value : Nat)
  | node (pivot : Nat) (left right : Index)
  deriving Inhabited

def Index.read (i : Nat) : Index → Nat
  | .leaf w => w
  | .node j l r => if Nat.blt i j then l.read i else r.read i

structure Cache where
  mat : Matrix
  index : Index

def Cache.Matches (c : Cache) (K : Nat) :=
  c.mat.Matches K ∧ ∀ i, i<K → c.index.read i = costs K i

def Cache.enumerate (c : Cache) (K : Nat) :=
  (List.range K).map fun i => c.index.read i

theorem indexed (mat : Matrix) (K : Nat) (d : mat.Matches K) (idx : Index)
    (same : (Cache.mk mat idx).enumerate K = mat.weights) : (Cache.mk mat idx).Matches K := by
  refine ⟨d,?_⟩
  intro i hi
  have a := d.2 i hi
  rw [←same,Cache.enumerate,List.getElem?_map,List.getElem?_range hi] at a
  exact Option.some.inj a

def Cache.ordered (c : Cache) (v : Table) : Bool :=
  let one := c.mat.one
  let top := Nat.mul one flag
  let valid := Nat.mul one 1152921504606846975
  Nat.beq (Nat.land (Nat.sub (Nat.add top (Nat.land v.localBound valid))
    (Nat.land v.otherBound valid)) top) top

def Cache.batch (c : Cache) (i : Nat) (v : Table) (src : Bool) : Batch :=
  let mat := c.mat
  let col := if src then v.otherBound else v.localBound
  let alt := if src then v.localBound else v.otherBound
  let mark := Packed.mask (4*i)
  let p := Nat.add (Nat.land col (Nat.sub (Nat.mul mat.one 1152921504606846975) mark))
    (Nat.land alt mark)
  let k := Nat.add (if src then Nat.sub (Nat.mul mat.one (3*origin)) p
                    else Nat.add (Nat.mul mat.one origin) p) (c.index.read i)
  ⟨mat.one,mat.one*flag,if src then mat.negX else mat.posX,if src then mat.negY else mat.posY,k⟩

variable {c : Cache} {K i : Nat}

theorem Cache.ordered_eq (h : c.Matches K) (v : Table) : c.ordered v = v.ordered K := by
  unfold ordered
  rw [h.1.1]
  rfl

theorem Cache.batch_eq (h : c.Matches K) (hi : i < K) (v : Table) (src : Bool) :
    c.batch i v src = testTable K i v src := by
  rw [← Matrix.batch_eq h.1 hi]
  have eq : c.mat.weights.getD i 0 = c.index.read i := by
    rw [List.getD_eq_getElem?_getD,h.1.2 i hi,h.2 i hi]
    rfl
  unfold batch Matrix.batch
  rw [eq]
  rfl

end ConjectureLab.Pack18.Clip
