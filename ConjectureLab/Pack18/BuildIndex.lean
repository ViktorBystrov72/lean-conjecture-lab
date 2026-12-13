module

public meta import ConjectureLab.Pack18.Decode
public meta import ConjectureLab.Pack18.SparseProof
public import ConjectureLab.Pack18.Decode
public import ConjectureLab.Pack18.SparseProof

/-! # Indexing tables once, with an equality checked by the kernel -/
public meta section
namespace ConjectureLab.Pack18.Clip.Generate
open Lean Elab Command

partial def indexData (xs : Array Nat) (l h : Nat) : Index :=
  if h ≤ l+1 then .leaf xs[l]!
  else
    let mid := (l+h)/2
    .node mid (indexData xs l mid) (indexData xs mid h)

def indexExpr : Index → Expr
  | .leaf n => mkApp (mkConst ``Index.leaf) (mkRawNatLit n)
  | .node j a b => mkApp3 (mkConst ``Index.node) (mkRawNatLit j) (indexExpr a) (indexExpr b)

partial def numbers (e : Expr) : CoreM (List Nat) := do
  if e.isAppOfArity ``List.nil 1 then return []
  unless e.isAppOfArity ``List.cons 3 do throwError "expected a list of costs"
  let some x := e.appFn!.appArg!.rawNatLit? | throwError "expected a literal cost"
  return x :: (← numbers e.appArg!)

def importMatrix (k : Nat) : CoreM Matrix := do
  let .defnInfo defn ← getConstInfo (gridKey k) | throwError "expected a matrix"
  let e := defn.value
  unless e.isAppOfArity ``Matrix.mk 6 do throwError "bad matrix representation"
  let a := e.getAppArgs
  let field (i : Nat) : CoreM Nat := do
    let some x := a[i]!.rawNatLit? | throwError "expected a packed column"
    return x
  return ⟨← field 0,← field 1,← field 2,← field 3,← field 4,← numbers a[5]!⟩

def cacheKey (k : Nat) := (gridKey k).str "cache"

def buildIndex (k : Nat) : CoreM Unit := do
  let mat ← importMatrix k
  let key := cacheKey k
  let mt := mkConst (gridKey k)
  let data := indexData mat.weights.toArray 0 k
  let c := mkApp2 (mkConst ``Cache.mk) mt (indexExpr data)
  Lean.addDecl (.defnDecl {name:=key,type:=mkConst ``Cache,value:=c,levelParams:=[],hints:=.abbrev,safety:=.safe}) (forceExpose:=true)
  let cache := mkConst key
  let size := mkRawNatLit k
  let ws := mkApp (mkConst ``Matrix.weights) mt
  let eq := reflexive (mkApp (mkConst ``List [0]) (mkConst ``Nat)) ws
  let pf := mkApp5 (mkConst ``indexed) mt size (mkConst ((gridKey k).str "checked"))
    (mkApp (mkConst ``Cache.index) cache) eq
  let ty := mkApp2 (mkConst ``Cache.Matches) cache size
  discard <| prove (key.str "checked") ty pf

elab "#index18 " k:num : command => liftCoreM <| buildIndex k.getNat

end ConjectureLab.Pack18.Clip.Generate
