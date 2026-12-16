import RemoteRailMaterial
import RemoteRailMirror

/-!
# Putting the two elbow paths together

The cyclic permutation of axes takes the lower turn to the upper
turn. Only translations are needed at the intervening tube and
at the entrance. Transfer from six gives the shorter lengths.
-/

namespace OrourkeSofa.Remote.RailTravel

open Matrix Set RailFrame RailPath RailMirror RailBody RailMaterial
noncomputable section

def advance (g : MatrixPose) : MatrixPose :=
  (C*g.1,C *ᵥ g.2 + ![0,7,0])
def entry : MatrixPose := (1,![-D,1,0])
def stop : MatrixPose := (C,![0,0,1])

theorem advance_cont : Continuous advance :=
  (continuous_const.matrix_mul continuous_fst).prodMk
    ((continuous_const.matrix_mulVec continuous_snd).add continuous_const)

theorem advance_apply (g : MatrixPose) (x : P) :
    applyPose (advance g) x =
      ![applyPose g x 2,applyPose g x 0+7,applyPose g x 1] := by
  have e : applyPose (advance g) x = C *ᵥ applyPose g x + ![0,7,0] := by
    simp only [applyPose,advance,mulVec_add,← mulVec_mulVec,add_assoc]
  rw [e]
  ext i
  fin_cases i <;> simp [C,dotProduct,Fin.sum_univ_succ]

theorem lower {g : MatrixPose} (h : g ∈ RailPath.allowed) : g ∈ legal 6 body := by
  refine ⟨h.1,fun x hx => (corridor_iff_pos (by norm_num : (0:ℝ) < 6) _).mpr ?_⟩
  obtain ⟨_,b,c,d,e,f,j⟩ := RailMaterial.clears h hx
  exact ⟨b,c,by linarith,e,j,Or.inr f⟩

theorem upper {g : MatrixPose} (h : g ∈ RailPath.allowed) : advance g ∈ legal 6 body := by
  refine ⟨SO.mul_mem C_mem h.1,fun x hx => ?_⟩
  obtain ⟨a,b,c,_,e,f,j⟩ := RailMaterial.clears h hx
  rw [advance_apply]
  apply (corridor_iff_pos (by norm_num : (0:ℝ) < 6) _).mpr
  refine ⟨f,show 0 ≤ applyPose g x 0+7 by linarith,
    show applyPose g x 0+7 ≤ 6+2 by linarith,c,Or.inl e,?_⟩
  exact j.imp_left (fun m => show 6+1 ≤ applyPose g x 0+7 by linarith)

theorem enter : enters body entry := by
  intro x hx
  obtain ⟨_,a,b,c,d,e⟩ := rectangle hx
  simp [inlet,applyPose,entry]
  exact ⟨by linarith,by linarith,by linarith,d,e⟩

theorem exit : exits 6 body (advance stop) := by
  intro x hx
  obtain ⟨a,_,b,c,d,e⟩ := rectangle hx
  rw [advance_apply]
  simp [outlet,applyPose,stop,C,dotProduct,Fin.sum_univ_succ]
  exact ⟨by linarith,by linarith,by linarith,by linarith,a⟩

theorem link {g t : MatrixPose} (m : g.1 = t.1) (a : g ∈ legal 6 body)
    (b : t ∈ legal 6 body) : JoinedIn (legal 6 body) g t := by
  rcases g with ⟨R,u⟩
  rcases t with ⟨S,v⟩
  change R = S at m
  subst S
  exact PoseLift.same (by norm_num) properties.1 properties.2.nonempty R u v a b

theorem six : travels 6 body := by
  have a : JoinedIn (legal 6 body) RailMirror.start stop := turn.mono (fun _ h => lower h)
  have b : JoinedIn (legal 6 body) (advance RailMirror.start) (advance stop) := by
    refine (turn.map advance_cont.continuousOn).mono ?_
    rintro _ ⟨g,hg,rfl⟩
    exact upper hg
  have i : entry ∈ legal 6 body := ⟨SO.one_mem,fun x hx => Or.inl (enter x hx)⟩
  have j : stop.1 = (advance RailMirror.start).1 := by simp [stop,advance,RailMirror.start]
  exact ⟨entry,advance stop,enter,exit,(link (show entry.1 = RailMirror.start.1 from rfl) i a.source_mem).trans
    (a.trans ((link j a.target_mem b.source_mem).trans b))⟩

theorem through {M : ℝ} (h : D-2 ≤ M) : travels M body :=
  Transfer.from_distant properties.1 properties.2 le_rfl h six

theorem sharp : IsCompact body ∧ IsConnected body ∧ Real.pi/1536 ≤ vol body ∧
    diameterSqLE body 33 ∧ (∃ p ∈ body, ∃ q ∈ body, sqDist p q = 33) ∧
    ∀ M, Real.sqrt 33-2 ≤ M → travels M body :=
  ⟨properties.1,properties.2,RailMaterial.volume,
    Compression.diameter properties.2 (by norm_num) (by norm_num) six,
    ⟨_,tips.1,_,tips.2,RailBody.length⟩,fun _ h => through h⟩

#print axioms advance_cont
#print axioms advance_apply
#print axioms lower
#print axioms upper
#print axioms enter
#print axioms exit
#print axioms link
#print axioms six
#print axioms through
#print axioms sharp

end
end OrourkeSofa.Remote.RailTravel
