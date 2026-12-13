module

public meta import ConjectureLab.Pack18.Decode
public meta import ConjectureLab.Pack18.Tickets
public import ConjectureLab.Pack18.Decode
public import ConjectureLab.Pack18.Tickets

/-! # Final enclosures at the end of a trace -/
public meta section
namespace ConjectureLab.Pack18.Clip.Generate
open Lean Elab Command Guard

def finish (name : Name) (file : System.FilePath) (owners : Array Nat) : CoreM Unit := do
  let bytes ← IO.FS.readBinFile file
  let .ok ((s,start,_,events),_) := readInput.run ⟨bytes,0⟩ | throwError "invalid certificate"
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
  let env ← getEnv
  for n in owners do
    let m := Code.label n
    let old := known[m.val]!
    let user := name.str s!"tile{n}"
    let id := if env.contains user then user else mkPrivateName env user
    unless env.contains id do throwError "missing ticket {user}"
    let ticket := mkConst id
    let cells := mkApp (mkConst ``Ticket.cells) ticket
    let pf := mkApp7 (mkConst ``enclose) se (mkRawNatLit k) (markExpr m) old.expr old.proof cells yes
    let ty := mkApp2 (mkConst ``Ticket.valid) se ticket
    discard <| prove (mkPrivateName env (name.str s!"covered{n}")) ty pf

elab "#bound18 " path:str " [" xs:num,* "]" : command => do
  let ns ← getCurrNamespace
  liftCoreM <| finish ns path.getString (xs.getElems.map TSyntax.getNat)

end ConjectureLab.Pack18.Clip.Generate
