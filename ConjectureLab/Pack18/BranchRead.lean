module

public meta import ConjectureLab.Pack18.SparseRead
public meta import ConjectureLab.Pack18.Inheritance
public import ConjectureLab.Pack18.SparseRead
public import ConjectureLab.Pack18.Inheritance

/-! # Starting a trace from rows certified on a larger domain -/
public meta section
namespace ConjectureLab.Pack18.Clip.Generate.Sparse
open Lean Elab Command Guard

private def valOfLit (e : Expr) : CoreM Nat := do
  let some n := e.rawNatLit? | throwError "expected a natural number"
  return n

private partial def readPoly (e : Expr) : CoreM Poly := do
  if e.isAppOfArity ``List.nil 1 then return []
  unless e.isAppOfArity ``List.cons 3 do throwError "expected a list of lines"
  let a := e.appFn!.appArg!
  unless a.isAppOfArity ``Plane.mk 3 do throwError "expected a plane"
  let xs := a.getAppArgs
  let p : Plane := ⟨← valOfLit xs[0]!,← valOfLit xs[1]!,← valOfLit xs[2]!⟩
  return p :: (← readPoly e.appArg!)

private partial def readCells (e : Expr) : CoreM Cells := do
  if e.isConstOf ``Cells.nil then return .nil
  unless e.isAppOfArity ``Cells.cons 3 do throwError "expected a row"
  let xs := e.getAppArgs
  return .cons (← valOfLit xs[0]!) (← readPoly xs[1]!) (← readCells xs[2]!)

def inheritFrom (name : Name) (s : Expr) (k : Nat) (m : Mark) (path : Name) : CoreM State := do
  let ref := path.str s!"row{m.val}"
  let decl ← getConstInfo ref
  unless decl.type.isAppOfArity ``Cells.Certified 4 do throwError "unrecognized seed type"
  let fields := decl.type.getAppArgs
  let r := fields[3]!
  let parent := fields[0]!
  let lift := mkApp3 (mkConst ``refines_of_check) s parent yes
  let pf := mkApp7 (mkConst ``Cells.inheritRow) s parent lift (mkRawNatLit k)
    (markExpr m) r (mkConst ref)
  return ⟨← readCells r,r,← known name s k m r pf⟩

def branch (name : Name) (file : System.FilePath) (owners : Array Nat)
    (parent : Option Name) (publish : Bool) : CoreM Unit := do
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
      let tag := name.str s!"base{m}"
      let row ← match parent with
        | none => start tag se k i
        | some path => inheritFrom tag se k i path
      state := state.set! m row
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
  if publish then
    if last>0 then throwError "unexpected empty seed"
    for i in [:21] do
      let m := Code.label i
      if s.used m then
        let r := state[i]!
        let ty := mkApp4 (mkConst ``Cells.Certified) se (mkRawNatLit k) (markExpr m) r.expr
        discard <| prove (name.str s!"row{i}") ty r.proof
    return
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

elab "#seed18 " path:str : command => do
  let name ← getCurrNamespace
  liftCoreM <| branch name path.getString #[] none true

elab "#branch18 " root:ident id:ident path:str : command => do
  let name := (← getCurrNamespace) ++ id.getId
  liftCoreM <| branch name path.getString #[] (some root.getId) false

elab "#corners18 " root:ident path:str " [" xs:num,* "]" : command => do
  let ns ← getCurrNamespace
  liftCoreM <| branch ns path.getString (xs.getElems.map TSyntax.getNat) (some root.getId) false

end ConjectureLab.Pack18.Clip.Generate.Sparse
