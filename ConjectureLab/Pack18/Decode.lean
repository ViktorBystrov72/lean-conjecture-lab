module

public meta import Lean
public meta import ConjectureLab.Pack18.SharedGrid
public import ConjectureLab.Pack18.SharedGrid

/-!
# Reading proof hints and emitting kernel-checked declarations

The decoder, the search program and the files they read are outside the
logical argument. Every emitted theorem uses a lemma of Checkpoint with
ordinary reflexivity proofs of the integer computations. The kernel checks
these proofs independently of the code that produced them.
-/
public meta section
namespace ConjectureLab.Pack18.Clip.Generate
open Lean Elab Command

structure Cursor where
  buf : ByteArray
  pos : Nat := 0

abbrev Reader := StateT Cursor (Except String)

def number : Reader Nat := do
  let r ← get
  let some b := r.buf[r.pos]? | throw "missing integer"
  let n := b.toNat
  if r.pos+n+1 > r.buf.size then throw "short integer"
  let mut a := 0
  for k in [:n] do
    a := a*256 + r.buf[r.pos+n-k]!.toNat
  set {r with pos:=r.pos+n+1}
  return a

def many {α : Type} (read : Reader α) : Reader (List α) := do
  let n ← number
  let mut r := []
  for _ in [:n] do
    r := (← read) :: r
  return r.reverse

def readEdit : Reader Edit := do return ⟨← number,← many number⟩
def readJob : Reader Job := do return ⟨Code.label (← number),← many readEdit⟩
def readColumn (n : Nat) : Reader Nat := do
  let mut x := 0
  for i in [:n] do
    x := x + ((← number) <<< (128*i))
  return x

def readEvent : Reader Event := do
  let op ← number
  if op < 2 then
    let js ← many readJob
    match op,js with
    | 0,[] => return .double
    | 1,[j] => return .update j
    | _,_ => throw "invalid local event"
  let n ← number
  let a ← readColumn n
  let b ← readColumn n
  return .transfer (Code.label (op-2)) ⟨a,b⟩ (← many readJob)

def readCut : Reader Cut := do
  let i := Code.label (← number)
  let k ← number
  let n ← number
  let test := if k<2 then Test.x i n else if k<4 then Test.y i n else Test.angle i n 128
  return ⟨test,k%2==0⟩

def readInput : Reader (Input × Nat × Nat × List Event) := do
  let spec : Input := ⟨← number,← many readCut⟩
  let k ← number
  let j ← number
  let events ← many readEvent
  let r ← get
  if r.pos != r.buf.size then throw "extra bytes in trace"
  return (spec,k,j,events)

def listExpr (type : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x tail => mkApp3 (mkConst ``List.cons [0]) type x tail)
    (mkApp (mkConst ``List.nil [0]) type)

def markExpr (m : Mark) := mkApp (mkConst ``Code.label) (mkRawNatLit m.val)
def planeExpr (l : Plane) :=
  mkApp3 (mkConst ``Plane.mk) (mkRawNatLit l.a) (mkRawNatLit l.b) (mkRawNatLit l.k)

def rowExpr (r : Row) :=
  listExpr (mkConst ``Poly) (r.map fun ps => listExpr (mkConst ``Plane) (ps.map planeExpr))

def editsExpr (es : List Edit) :=
  listExpr (mkConst ``Edit) (es.map fun e => mkApp2 (mkConst ``Edit.mk) (mkRawNatLit e.index)
    (listExpr (mkConst ``Nat) (e.codes.map mkRawNatLit)))

def tabExpr (v : Table) :=
  mkApp2 (mkConst ``Table.mk) (mkRawNatLit v.localBound) (mkRawNatLit v.otherBound)

def cutExpr (c : Cut) :=
  let w := match c.test with
    | .x i n => mkApp2 (mkConst ``Test.x) (markExpr i) (toExpr n)
    | .y i n => mkApp2 (mkConst ``Test.y) (markExpr i) (toExpr n)
    | .angle i n d => mkApp3 (mkConst ``Test.angle) (markExpr i) (toExpr n) (toExpr d)
  mkApp2 (mkConst ``Cut.mk) w (toExpr c.upper)

def inputExpr (s : Input) := mkApp2 (mkConst ``Input.mk) (mkRawNatLit s.mask)
  (listExpr (mkConst ``Cut) (s.region.map cutExpr))

def reflexive (type val : Expr) := mkApp2 (mkConst ``Eq.refl [1]) type val
def yes := reflexive (mkConst ``Bool) (mkConst ``Bool.true)
def updated (r : Expr) :=
  reflexive (mkApp (mkConst ``Option [0]) (mkConst ``Row))
    (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Row) r)

def prove (name : Name) (type value : Expr) : CoreM Expr := do
  Lean.addDecl (.thmDecl {name,type,value,levelParams:=[]})
  return mkConst name

structure Known where
  data : Row
  expr : Expr
  proof : Expr
  deriving Inhabited

def rowProof (name : Name) (s : Expr) (k : Nat) (m : Mark) (row proof : Expr) : CoreM Expr :=
  do prove (mkPrivateName (← getEnv) name) (mkApp4 (mkConst ``Certified) s (mkRawNatLit k) (markExpr m) row) proof

def startKnown (name : Name) (s : Expr) (k : Nat) (m : Mark) : CoreM Known := do
  let d := initialRow k
  let r := rowExpr d
  let proof := mkApp4 (mkConst ``beginRow) s (mkRawNatLit k) (markExpr m) yes
  return ⟨d,r,← rowProof name s k m r proof⟩

def refineKnown (name : Name) (s : Expr) (k : Nat) (m : Mark) (old : Known) :
    CoreM Known := do
  let d := splitRow old.data
  let r := rowExpr d
  let proof := mkApp6 (mkConst ``doubleRow) s (mkRawNatLit k) (markExpr m) old.expr old.proof yes
  return ⟨d,r,← rowProof name s (2*k) m r proof⟩

structure Coeffs where
  mat : Matrix
  expr : Expr
  proof : Expr

def matrixExpr (m : Matrix) := mkApp6 (mkConst ``Matrix.mk) (mkRawNatLit m.one)
  (mkRawNatLit m.posX) (mkRawNatLit m.posY) (mkRawNatLit m.negX) (mkRawNatLit m.negY)
  (listExpr (mkConst ``Nat) (m.weights.map mkRawNatLit))

def gridKey (k : Nat) := (`ConjectureLab.Pack18.Shared).str s!"grid{k}"

def coefficients (name : Name) (k : Nat) (share := false) : CoreM Coeffs := do
  let env ← getEnv
  let key := gridKey k
  let mat := matrixBase k ((List.range k).map fun i => quadCosts k i 0 (k+1))
  if env.contains (key.str "checked") then
    return ⟨mat,mkConst key,mkConst (key.str "checked")⟩
  let key := if share then key else mkPrivateName env (name.str s!"grid{k}")
  let mt := mkConst ``Matrix
  Lean.addDecl (.defnDecl {name:=key, type:=mt, value:=matrixExpr mat, levelParams:=[], hints:=.abbrev, safety:=.safe}) (forceExpose:=true)
  let expr := mkConst key
  let size := mkRawNatLit k
  let nat := mkConst ``Nat
  let optNat := mkApp (mkConst ``Option [0]) nat
  let mut d := mkApp2 (mkConst ``none_checked) expr size
  let mut i := 0
  for w in mat.weights do
    let wc := mkRawNatLit w
    let read := reflexive optNat (mkApp2 (mkConst ``Option.some [0]) nat wc)
    let val := mkApp7 (mkConst ``next_checked) expr size (mkRawNatLit i) d wc read (reflexive nat wc)
    i := i+1
    let ty := mkApp3 (mkConst ``Checked) expr size (mkRawNatLit i)
    d ← prove (mkPrivateName env (key.str s!"row{i}")) ty val
  let ty := mkApp2 (mkConst ``Matrix.Matches) expr size
  let val := mkApp4 (mkConst ``shared_matches) expr size (reflexive mt expr) d
  return ⟨mat,expr,← prove (key.str "checked") ty val⟩

elab "#grid18 " k:num : command => do
  liftCoreM <| discard <| coefficients Name.anonymous k.getNat true

def offer (g : Coeffs) (name : Name) (s : Expr) (k : Nat) (m : Mark) (old : Known) (v : Table) :
    CoreM Expr := do
  let ty := mkApp4 (mkConst ``Exported) s (mkRawNatLit k) (markExpr m) (tabExpr v)
  let val := mkAppN (mkConst ``Fast.publish)
    #[s,mkRawNatLit k,g.expr,g.proof,markExpr m,old.expr,old.proof,tabExpr v,yes]
  prove (mkPrivateName (← getEnv) name) ty val

def process (g : Coeffs) (name : Name) (s : Input) (k : Nat) (old : Known) (j : Job)
    (partner : Option (Mark × Table × Expr)) : CoreM Known := do
  let op : Op := match partner with
    | some (_,v,_) => Fast.pairOp g.mat v
    | none => Fast.localOp g.mat s k j.owner
  let some d := amend op 0 old.data j.edits | throwError "rejected cut in {name}"
  let r := rowExpr d
  let se := inputExpr s
  let hd := #[se,mkRawNatLit k,g.expr,g.proof,markExpr j.owner,old.expr,old.proof]
  let tail := #[editsExpr j.edits,r,updated r]
  let proof := match partner with
    | some (m,v,w) => mkAppN (mkConst ``Fast.transfer)
      (#[se,mkRawNatLit k,g.expr,g.proof,markExpr j.owner,old.expr,old.proof,markExpr m,tabExpr v,w,yes] ++ tail)
    | none => mkAppN (mkConst ``Fast.localRow) (hd ++ tail)
  return ⟨d,r,← rowProof name se k j.owner r proof⟩

def build (name : Name) (file : System.FilePath) : CoreM Unit := do
  let bytes ← IO.FS.readBinFile file
  let .ok ((s,start,last,events),_) := readInput.run ⟨bytes,0⟩ | throwError "invalid certificate"
  let se := inputExpr s
  let mut k := start
  let mut known := Array.replicate 21 (default : Known)
  let verbose := (← IO.getEnv "CHECK18_PROGRESS").isSome
  let begin ← IO.monoMsNow
  for m in [:21] do
    let i := Code.label m
    if s.used i then
      known := known.set! m (← startKnown (name.str s!"base{m}") se k i)
  let mut g ← coefficients name k
  let mut idx := 0
  for ev in events do
    let tag := name.str s!"stage{idx}"
    if verbose && idx%10==0 then
      let msg := s!"{name} step {idx} / {events.length} size {k}, {(← IO.monoMsNow)-begin} ms"
      if let some path ← IO.getEnv "CHECK18_LOG" then
        IO.FS.withFile path .append fun file => file.putStrLn msg
      else IO.println msg
    match ev with
    | .double =>
      for m in [:21] do
        let i := Code.label m
        if s.used i then
          known := known.set! m (← refineKnown (tag.str s!"tile{m}") se k i known[m]!)
      k := 2*k
      g ← coefficients name k
    | .update j =>
      let i := j.owner.val
      known := known.set! i (← process g tag s k known[i]! j none)
    | .transfer m v ts =>
      let h ← offer g (tag.str "support") se k m known[m.val]! v
      for j in ts do
        let i := j.owner.val
        known := known.set! i (← process g (tag.str s!"tile{i}") s k known[i]! j (some (m,v,h)))
    idx := idx+1
  if last>0 then
    let m := Code.label (last-1)
    let old := known[m.val]!
    let proof := mkApp6 (mkConst ``lastRow) se (mkRawNatLit k) (markExpr m) old.expr old.proof yes
    discard <| prove name (mkApp (mkConst ``Impossible) se) proof

elab "#check18 " id:ident file:str : command => do
  let name := (← getCurrNamespace) ++ id.getId
  liftCoreM <| build name file.getString

end ConjectureLab.Pack18.Clip.Generate
