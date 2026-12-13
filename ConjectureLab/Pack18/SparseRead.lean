module

public meta import ConjectureLab.Pack18.BuildIndex
public meta import ConjectureLab.Pack18.Tickets
public import ConjectureLab.Pack18.BuildIndex
public import ConjectureLab.Pack18.Tickets

/-!
# Generating proof steps for nonempty cells only

The same integer input format is used for both row representations. The
decoding and lookup computations do not have to be trusted. Each transition
is an application of a soundness theorem with a reflexivity argument.
-/
public meta section
namespace ConjectureLab.Pack18.Clip.Generate.Sparse
open Lean Elab Command Guard

partial def column (n : Nat) : Reader Nat := do
  if n ≤ 8 then return ← readColumn n
  let m := n/2
  let left ← column m
  return left + ((← column (n-m)) <<< (128*m))

def event : Reader Event := do
  let op ← number
  if op < 2 then
    let js ← many readJob
    match op,js with
    | 0,[] => return .double
    | 1,[j] => return .update j
    | _,_ => throw "invalid local update"
  let n ← number
  let a ← column n
  let b ← column n
  return .transfer (Code.label (op-2)) ⟨a,b⟩ (← many readJob)

def input : Reader (Input × Nat × Nat × List Event) := do
  let mask ← number
  let cuts ← many readCut
  let level ← number
  let last ← number
  let steps ← many event
  let r ← get
  if r.pos != r.buf.size then throw "trailing bytes in proof data"
  return (⟨mask,cuts⟩,level,last,steps)

def cellsExpr : Cells → Expr
  | .nil => mkConst ``Cells.nil
  | .cons i ps r => mkApp3 (mkConst ``Cells.cons) (mkRawNatLit i)
      (listExpr (mkConst ``Plane) (ps.map planeExpr)) (cellsExpr r)

def someCells (z : Expr) :=
  reflexive (mkApp (mkConst ``Option [0]) (mkConst ``Cells))
    (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Cells) z)

structure State where
  data : Cells
  expr : Expr
  proof : Expr
  deriving Inhabited

structure Look where
  cache : Cache
  expr : Expr
  proof : Expr

def lookup (k : Nat) : CoreM Look := do
  let mat ← importMatrix k
  let key := cacheKey k
  return ⟨⟨mat,indexData mat.weights.toArray 0 k⟩,mkConst key,mkConst (key.str "checked")⟩

def known (name : Name) (s : Expr) (k : Nat) (m : Mark) (r v : Expr) : CoreM Expr := do
  let ty := mkApp4 (mkConst ``Cells.Certified) s (mkRawNatLit k) (markExpr m) r
  prove (mkPrivateName (← getEnv) name) ty v

def start (name : Name) (s : Expr) (k : Nat) (m : Mark) : CoreM State := do
  let d := Cells.first k
  let r := cellsExpr d
  let pf := mkApp4 (mkConst ``Cells.beginCells) s (mkRawNatLit k) (markExpr m) yes
  return ⟨d,r,← known name s k m r pf⟩

def grow (name : Name) (s : Expr) (k : Nat) (m : Mark) (old : State) : CoreM State := do
  let d := old.data.grow
  let r := cellsExpr d
  let pf := mkApp6 (mkConst ``Cells.refine) s (mkRawNatLit k) (markExpr m) old.expr old.proof yes
  return ⟨d,r,← known name s (2*k) m r pf⟩

def offer (g : Look) (name : Name) (s : Expr) (k : Nat) (m : Mark) (old : State) (v : Table) :
    CoreM Expr := do
  let ty := mkApp4 (mkConst ``Exported) s (mkRawNatLit k) (markExpr m) (tabExpr v)
  let pf := mkAppN (mkConst ``Cells.publish)
    #[s,mkRawNatLit k,g.expr,g.proof,markExpr m,old.expr,old.proof,tabExpr v,yes]
  prove (mkPrivateName (← getEnv) name) ty pf

def change (g : Look) (name : Name) (s : Input) (k : Nat) (old : State) (j : Job)
    (partner : Option (Mark × Table × Expr)) : CoreM State := do
  let op := match partner with
    | none => Fast.localOp g.cache.mat s k j.owner
    | some (_,v,_) => Cells.pair g.cache v
  let some d := Cells.change op old.data j.edits | throwError "invalid edit at {name}"
  let r := cellsExpr d
  let se := inputExpr s
  let hd := #[se,mkRawNatLit k,g.expr,g.proof,markExpr j.owner,old.expr,old.proof]
  let tl := #[editsExpr j.edits,r,someCells r]
  let pf := match partner with
    | none => mkAppN (mkConst ``Cells.update) (hd ++ tl)
    | some (m,v,p) => mkAppN (mkConst ``Cells.transfer) (hd ++ #[markExpr m,tabExpr v,p,yes] ++ tl)
  return ⟨d,r,← known name se k j.owner r pf⟩

def finish (name : Name) (file : System.FilePath) (owners : Array Nat) : CoreM Unit := do
  let begin ← IO.monoMsNow
  let bytes ← IO.FS.readBinFile file
  let .ok ((s,first,last,steps),_) := input.run ⟨bytes,0⟩ | throwError "invalid certificate"
  let se := inputExpr s
  let mut k := first
  let mut state := Array.replicate 21 (default : State)
  let verbose := (← IO.getEnv "CHECK18_PROGRESS").isSome
  for m in [:21] do
    let i := Code.label m
    if s.used i then
      state := state.set! m (← start (name.str s!"base{m}") se k i)
  let mut g ← lookup k
  let mut idx := 0
  for ev in steps do
    let tag := name.str s!"stage{idx}"
    if verbose && idx%10==0 then
      let msg := s!"{name} step {idx} / {steps.length} size {k}, {(← IO.monoMsNow)-begin} ms"
      if let some path ← IO.getEnv "CHECK18_LOG" then
        IO.FS.withFile path .append fun file => file.putStrLn msg
      else IO.println msg
    match ev with
    | .double =>
      for m in [:21] do
        let i := Code.label m
        if s.used i then
          state := state.set! m (← grow (tag.str s!"tile{m}") se k i state[m]!)
      k := 2*k
      g ← lookup k
    | .update j =>
      let i := j.owner.val
      state := state.set! i (← change g tag s k state[i]! j none)
    | .transfer m v ts =>
      let h ← offer g (tag.str "support") se k m state[m.val]! v
      for j in ts do
        let i := j.owner.val
        state := state.set! i (← change g (tag.str s!"tile{i}") s k state[i]! j (some (m,v,h)))
    idx := idx+1
  if last>0 then
    let m := Code.label (last-1)
    let pf := mkApp4 (mkConst ``Cells.contradiction) se (mkRawNatLit k) (markExpr m) state[m.val]!.proof
    discard <| prove name (mkApp (mkConst ``Impossible) se) pf
  let env ← getEnv
  for n in owners do
    let m := Code.label n
    let old := state[m.val]!
    let key := name.str s!"tile{n}"
    let id := if env.contains key then key else mkPrivateName env key
    unless env.contains id do throwError "missing ticket {key}"
    let ticket := mkConst id
    let bs := mkApp (mkConst ``Ticket.cells) ticket
    let pf := mkApp7 (mkConst ``Cells.enclose) se (mkRawNatLit k) (markExpr m) old.expr old.proof bs yes
    let ty := mkApp2 (mkConst ``Ticket.valid) se ticket
    discard <| prove (mkPrivateName env (name.str s!"covered{n}")) ty pf

elab "#exclude18 " id:ident path:str : command => do
  let name := (← getCurrNamespace) ++ id.getId
  liftCoreM <| finish name path.getString #[]

elab "#enclose18 " path:str " [" xs:num,* "]" : command => do
  let ns ← getCurrNamespace
  liftCoreM <| finish ns path.getString (xs.getElems.map TSyntax.getNat)

end ConjectureLab.Pack18.Clip.Generate.Sparse
