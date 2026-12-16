module

public import ConjectureLab.CollatzSparseValleyLayers

/-!
# Generating surviving binary classes without scanning a full interval

At depth j an entry for the low j bits stores a power of three
and the current image. Lifting by 2^j increases the image by
exactly that power of three. Compute both children by a local
update. The generated list agrees with the mathematical sieve.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section
namespace Sieve

structure Entry where
  residue : ℕ
  power : ℕ
  image : ℕ

def entry (j x : ℕ) : Entry := ⟨x,3^oddSteps j x,orbit shortcut j x⟩

def update (x a y : ℕ) : Entry :=
  if y%2=0 then ⟨x,a,y/2⟩ else ⟨x,3*a,(3*y+1)/2⟩

def left (e : Entry) := update e.residue e.power e.image

def right (j : ℕ) (e : Entry) :=
  update (2^j+e.residue) e.power (e.power+e.image)

def extend (j : ℕ) (xs : List Entry) : List Entry :=
  (xs.map left ++ xs.map (right j)).filter (fun e => decide (2^(j+1) ≤ e.power))

def build : ℕ → List Entry × List ℕ
  | 0 => ([⟨0,1,0⟩],[])
  | j+1 =>
    let prev := build j
    (extend j prev.1, prev.1.map (fun e => 2^j+e.residue) ++ prev.2)

theorem left_entry (j x : ℕ) : left (entry j x) = entry (j+1) x := by
  unfold left entry
  dsimp
  rw [oddSteps_add,shortcut_orbit_add,oddSteps]
  simp only [oddSteps,zero_add,orbit]
  by_cases even : orbit shortcut j x%2=0
  · simp [update,shortcut,even]
  simp [update,shortcut,even,pow_succ']

theorem right_entry (j x : ℕ) : right j (entry j x) = entry (j+1) (2^j+x) := by
  rw [← left_entry]
  have a : oddSteps j (2^j+x)=oddSteps j x := by simpa using oddSteps_affine j 1 x
  have b : orbit shortcut j (2^j+x)=3^oddSteps j x+orbit shortcut j x := by
    simpa using orbit_shortcut_affine j 1 x
  simp only [right,left,entry,a,b]

theorem extend_entry (j : ℕ) (xs : List ℕ) :
    extend j (xs.map (entry j)) = (refineAt j xs).map (entry (j+1)) := by
  have l : left ∘ entry j = entry (j+1) := funext (left_entry j)
  have r : right j ∘ entry j = entry (j+1) ∘ (fun x => 2^j+x) := funext (right_entry j)
  rw [extend,List.map_map,List.map_map,l,r,← List.map_map,← List.map_append,List.filter_map]
  rfl

theorem build_eq (j : ℕ) : build j = ((layer j).map (entry j),candidates j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [build,ih,candidates,layer]
    dsimp only
    rw [extend_entry,List.map_map]
    rfl

theorem tested (j : ℕ) : ((build j).2.length:ℝ)*(Descent.rate-1) ≤ Descent.rate^j-1 := by
  rw [build_eq]
  exact total_le _

end Sieve
end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
