module

public import ConjectureLab.Pack18.Checkpoint

/-!
# Reusable projections on a fixed grid

The grid directions and lower support costs do not depend on the poses,
the rack assignment or the progress of the search. A materialized matrix
may replace them if its entries have been checked by the kernel.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip
open Packed

structure Matrix where
  one : Nat
  posX : Nat
  posY : Nat
  negX : Nat
  negY : Nat
  weights : List Nat

def matrixBase (K : Nat) (ws : List Nat) : Matrix :=
  let n := lanes K
  ⟨ones n,collect (ax K false) 0 n,collect (ay K false) 0 n,
    collect (ax K true) 0 n,collect (ay K true) 0 n,ws⟩

def costs (K i : Nat) := collect (gain K i) 0 (lanes K)

def Matrix.Matches (mat : Matrix) (K : Nat) : Prop :=
  mat = matrixBase K mat.weights ∧
  ∀ i, i < K → mat.weights[i]? = some (costs K i)

def matrix (K : Nat) := matrixBase K ((List.range K).map (costs K))

theorem data_matches (K : Nat) (mat : Matrix) (cert : mat = matrix K) :
    mat.Matches K := by
  subst mat
  refine ⟨rfl,?_⟩
  intro i hi
  change ((List.range K).map (costs K))[i]? = _
  rw [List.getElem?_map,List.getElem?_range hi]
  rfl

def Matrix.batch (mat : Matrix) (i : Nat) (v : Table) (src : Bool) : Batch :=
  let col := if src then v.otherBound else v.localBound
  let alt := if src then v.localBound else v.otherBound
  let mask := Packed.mask (4*i)
  let p := (col &&& (mat.one*(lim-1)-mask)) + (alt &&& mask)
  let k := (if src then mat.one*(3*origin)-p else mat.one*origin+p) + mat.weights.getD i 0
  ⟨mat.one,mat.one*flag,if src then mat.negX else mat.posX,if src then mat.negY else mat.posY,k⟩

variable {K i : Nat} {mat : Matrix} {v : Table} {r : Row} {p : Pose} {ps : Poly}

theorem Matrix.batch_eq (hm : mat.Matches K) (hi : i < K) (v : Table) (src : Bool) :
    mat.batch i v src = testTable K i v src := by
  have get : mat.weights.getD i 0 = costs K i := by
    rw [List.getD_eq_getElem?_getD,hm.2 _ hi]
    rfl
  rw [Matrix.batch,get]
  cases src <;> rw [hm.1] <;> rfl

def Matrix.scan (mat : Matrix) (v : Table) : Nat → Row → Bool
  | _, [] => true
  | i, p::r => (p.isEmpty || cycle (mat.batch i v true).test p) && mat.scan v (i+1) r

theorem Matrix.scan_sound {k : Nat} (hm : mat.Matches K) (ok : mat.scan v k r)
    (cell : r[i]? = some ps) (hp : Bound p ps) (limit : k+i < K) :
    InsideTable K (k+i) v true p := by
  induction r generalizing k i with
  | nil => simp at cell
  | cons x xs ih =>
    rw [scan,Bool.and_eq_true,Bool.or_eq_true] at ok
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at cell
      subst x
      rcases ok.1 with eq|good
      · exact False.elim (hp.1 (List.isEmpty_iff.mp eq))
      · rw [batch_eq hm (show k < K from limit)] at good
        exact cycle_sound good hp.2
    | succ i =>
      rw [show k+i.succ=k+1+i by omega]
      exact ih ok.2 cell (by omega)

def Matrix.check (mat : Matrix) (r : Row) (v : Table) (K : Nat) :=
  v.ordered K && mat.scan v 0 r

theorem publish (s : Input) (K : Nat) (mat : Matrix) (hm : mat.Matches K)
    (m : Mark) (r : Row) (d : Certified s K m r) (v : Table) (ok : mat.check r v K) :
    Exported s K m v := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨d.used,?_⟩
  intro L q h
  obtain ⟨j,u,hj,cell,hu⟩ := d.holds L q h
  have yes := Matrix.scan_sound hm b cell hu (by simpa using hj.1)
  exact ⟨a,j,hj,by simpa using yes⟩

def Matrix.hit (mat : Matrix) (v : Table) (i : Nat) (ps : Poly) (c : Nat) :=
  remove ps c (mat.batch i v false).test

theorem transfer (s : Input) (K : Nat) (mat : Matrix) (hm : mat.Matches K)
    (m : Mark) (r : Row) (d : Certified s K m r)
    (j : Mark) (v : Table) (supply : Exported s K j v) (ne : (m != j) = true)
    (es : List Edit) (r' : Row) (run : amend (mat.hit v) 0 r es = some r') :
    Certified s K m r' := by
  refine ⟨d.grid,d.used,?_⟩
  intro L a h
  have dis := h.apart m d.used j supply.used (bne_iff_ne.mp ne)
  apply amend_sound _ (d.holds L a h) run
  intro i hi x y c hx act
  rw [Matrix.hit,Matrix.batch_eq hm hi.1] at act
  exact packet_sound d.grid hi (supply.holds L a h) dis hx act

end ConjectureLab.Pack18.Clip
