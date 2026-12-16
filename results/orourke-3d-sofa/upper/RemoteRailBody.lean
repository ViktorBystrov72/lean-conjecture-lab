import RemoteRailPath
import RemoteBallFill

/-!
# The bent bar with two solid attachments

The three-segment spine carries a family of balls at both ends.
The radius grows linearly from zero up to 1/16 on each attachment.
-/

namespace OrourkeSofa.Remote.RailBody

open Set Matrix MeasureTheory RailFrame RailWalls RailBall RailPath BallFill
noncomputable section

def profile (a : ℝ) := min 1 (min (16/5*a) (16/5*(1-a)))
def spine := (fun a => point a (profile a)) '' Icc (0:ℝ) 1
def radius : ℝ := 1/16
def other (e : ℝ) := 1-nearEnd e
def attach (f : ℝ → ℝ) (z : ℝ × P) : P := point (f z.1) (1/4)+z.1 • z.2
def cone (f : ℝ → ℝ) : Set P :=
  attach f '' (Icc 0 radius ×ˢ roundBall 1)
def body : Set P := spine ∪ cone nearEnd ∪ cone other

theorem radius_pos : 0 < radius := by norm_num [radius]

theorem point_cont : Continuous (fun v : ℝ × ℝ => point v.1 v.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [point] <;> fun_prop

theorem arc {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : bar a (profile a) := by
  have p : 0 ≤ profile a :=
    le_min zero_le_one (le_min (by linarith [ha.1]) (by linarith [ha.2]))
  refine ⟨⟨p,min_le_left _ _⟩,?_,?_,?_⟩
  · have t : profile a ≤ 16/5*a := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  · have t : profile a ≤ 16/5*(1-a) := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  unfold profile
  rcases min_choice (1:ℝ) (min (16/5*a) (16/5*(1-a))) with i|i
  · exact Or.inr (Or.inl i)
  rw [i]
  rcases min_choice (16/5*a) (16/5*(1-a)) with j|j
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr (by linarith))

theorem spine_properties : IsCompact spine ∧ IsConnected spine := by
  have p : Continuous profile := by unfold profile; fun_prop
  have c : Continuous (fun a => point a (profile a)) :=
    point_cont.comp (continuous_id.prodMk p)
  exact ⟨isCompact_Icc.image c,(isConnected_Icc zero_le_one).image _ c.continuousOn⟩

theorem zero_ball {r : ℝ} (h : 0 ≤ r) : (0:P) ∈ roundBall r :=
  ⟨0,Metric.mem_closedBall_self h,rfl⟩

theorem cone_properties {f : ℝ → ℝ} (hf : Continuous f)
    (h : f 0 = 5/64 ∨ f 0 = 1-5/64) :
    IsCompact (cone f) ∧ IsConnected (cone f) ∧ (spine ∩ cone f).Nonempty := by
  have c : Continuous (attach f) :=
    (point_cont.comp ((hf.comp continuous_fst).prodMk continuous_const)).add
      (continuous_fst.smul continuous_snd)
  refine ⟨(isCompact_Icc.prod (compact 1)).image c,
    ((isConnected_Icc radius_pos.le).prod (connected zero_le_one)).image _ c.continuousOn,
    point (f 0) (1/4),⟨f 0,?_,?_⟩,⟨(0,0),⟨left_mem_Icc.mpr radius_pos.le,
      zero_ball zero_le_one⟩,by simp [attach]⟩⟩
  · rcases h with h|h <;> norm_num [h]
  · change point (f 0) (profile (f 0)) = _
    rw [show profile (f 0) = 1/4 by rcases h with h|h <;> norm_num [h,profile]]

theorem properties : IsCompact body ∧ IsConnected body := by
  obtain ⟨a,b⟩ := spine_properties
  obtain ⟨c,d,e⟩ := cone_properties (f:=nearEnd) (by unfold nearEnd; fun_prop)
    (Or.inl (by norm_num [nearEnd]))
  obtain ⟨v,w,x,h,i⟩ := cone_properties (f:=other) (by unfold other nearEnd; fun_prop)
    (Or.inr (by norm_num [other,nearEnd]))
  exact ⟨(a.union c).union v,IsConnected.union ⟨x,Or.inl h,i⟩ (IsConnected.union e b d) w⟩

theorem tips : point 0 0 ∈ body ∧ point 1 0 ∈ body := by
  constructor
  · exact Or.inl (Or.inl ⟨0,by norm_num,by norm_num [profile]⟩)
  · exact Or.inl (Or.inl ⟨1,by norm_num,by norm_num [profile]⟩)

theorem length : sqDist (point 0 0) (point 1 0) = 33 := by
  simpa [sqDist,point] using length_sq

#print axioms radius_pos
#print axioms point_cont
#print axioms arc
#print axioms spine_properties
#print axioms zero_ball
#print axioms cone_properties
#print axioms properties
#print axioms tips
#print axioms length

end
end OrourkeSofa.Remote.RailBody
