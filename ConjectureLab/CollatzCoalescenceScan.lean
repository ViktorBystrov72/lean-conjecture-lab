module

public import ConjectureLab.CollatzCoalescenceTree

/-!
# Caching the trajectory labels along the binary tree
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

/-- The second entry stores a power of three, so the high-bit lift
and the comparison to the odd budget use the same multiplier. -/
abbrev Label := ℕ × ℕ
abbrev Branch := ℕ × List Label

def tick (b : ℕ) (l : Label) : Label :=
  let n := b*l.2+l.1
  if n%2=0 then (n/2,l.2) else ((3*n+1)/2,3*l.2)

def allowed (m : ℕ) (xs : List Label) : Bool :=
  xs.all fun l => decide (l.2 ≤ m)

def child (t m : ℕ) (node : Branch) (b : ℕ) : List Branch :=
  let w := node.2.map (tick b)
  if allowed m w then [(2^t*b+node.1,w)] else []

def scan (L p : ℕ) : ℕ → List Branch :=
  Nat.rec (motive:=fun _ => List Branch) [(0,(List.range (L+1)).map fun i => (i,1))]
    fun t prev => prev.flatMap fun node => child t (3^p) node 0 ++ child t (3^p) node 1

def leaves (L p t : ℕ) := (scan L p t).map Prod.fst

def label (t x : ℕ) : Label := (orbit shortcut t x,3^oddSteps t x)

def node (L t a : ℕ) : Branch :=
  (a,(List.range (L+1)).map fun i => label t (a+i))

theorem label_step (t x b : ℕ) : tick b (label t x) = label (t+1) (2^t*b+x) := by
  rw [label,label,oddSteps_add,oddSteps_affine,shortcut_orbit_add,orbit_shortcut_affine,
    mul_comm (3^_)]
  unfold tick
  simp only [orbit,oddSteps,shortcut,zero_add]
  split <;> simp [pow_succ']

theorem allowed_node (L p t a : ℕ) :
    allowed (3^p) (node L t a).2 = decide (∀ i < L+1, oddSteps t (a+i) ≤ p) := by
  rw [Bool.eq_iff_iff,allowed,List.all_eq_true,decide_eq_true_eq]
  simp [node,label,Nat.pow_le_pow_iff_right (by decide : 1 < 3)]

theorem child_node (L p t a b : ℕ) :
    child t (3^p) (node L t a) b =
      if ∀ i < L+1, oddSteps (t+1) (2^t*b+a+i) ≤ p then [node L (t+1) (2^t*b+a)] else [] := by
  have e : ((node L t a).2.map (tick b)) = (node L (t+1) (2^t*b+a)).2 := by
    simp [node,List.map_map,Function.comp_def,label_step,add_assoc]
  unfold child
  rw [e]
  simp only [allowed_node,decide_eq_true_eq]
  rfl

theorem scan_eq (L p t : ℕ) : scan L p t = (seedList L p t).map (node L t) := by
  induction t with
  | zero => simp [scan,seedList,node,label,oddSteps,orbit]
  | succ t ih =>
    change (scan L p t).flatMap _ = _
    rw [ih,List.flatMap_map,seedList,List.filter_flatMap,List.map_flatMap]
    apply congrArg (fun f => List.flatMap f (seedList L p t))
    funext a
    simp only [child_node,mul_zero,zero_add,mul_one,List.filter_cons,List.filter_nil,
      decide_eq_true_eq]
    split_ifs <;> simp

theorem leaves_eq (L p t : ℕ) : seedList L p t = leaves L p t := by
  simp [leaves,scan_eq,List.map_map,Function.comp_def,node]

end ConjectureLab.Collatz.Coalescence
