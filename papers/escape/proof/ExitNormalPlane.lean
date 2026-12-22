import ExitBearingFinal

/-! Relate fixed vectors of the reflection to the actual relative coordinates. -/
namespace Three.ExitNormal
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve RealPhase.Data RealPhase.Data.Restriction ExitMirror Set 
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track} {I : Set ℝ} {z : ℝ → State} {d : ℝ} {x : State} {r : Snapshot}


def lies (n : V ℝ) (x : State) := ExitMirror.turn n x.1=x.1 ∧ ExitMirror.turn n x.2=x.2

lemma one {a : V ℝ} (j : n≠0) : mirror n a=a ↔ a ⋆₃ n=0 := by
  rw [mirror,sub_eq_self,smul_eq_zero,or_iff_left j,div_eq_zero_iff,
    or_iff_left (norm_positive j).ne',mul_eq_zero,or_iff_right (by norm_num : (2:ℝ)≠0),
    dot_comm]

lemma sides (j : n≠0) : ExitMirror.turn n v=v ↔
    edgeAt v .x ⋆₃ n=0 ∧ edgeAt v .y ⋆₃ n=0 := by
  rw [←one j,←one j,←ExitMirror.edge,←ExitMirror.edge]
  exact ⟨fun e=>by rw [e];exact ⟨rfl,rfl⟩,fun h=>edge_ext h.1 h.2⟩

lemma actual (j : n≠0) : lies n (relative r) ↔ Frame.inPlane n r := by
  have a (q : Triple) : edgeAt q.pair .x=q.b-q.a := by funext i;rw [at_x];rfl
  have b (q : Triple) : edgeAt q.pair .y=q.c-q.b := by funext i;rw [at_y];rfl
  simp only [lies,relative,Frame.inPlane,sides j,a,b,and_assoc]

lemma fixed (v : Point) : ExitMirror.turn (pole v) v=v := by
  by_cases j : pole v=0
  · apply edge_ext <;> rw [ExitMirror.edge,j,SpanSpace.normal_zero]
  exact (sides j).mpr ⟨ExitColumn.dot_pole v _,ExitColumn.dot_pole v _⟩

lemma axis (j : n≠0) (e : ExitMirror.turn n v=v) : ∃ t : ℝ,pole v=t • n := by
  obtain ⟨a,b⟩ := (sides j).mp e
  apply tilt_real j
  rw [pole,double_cross,dot_comm,dot_comm n,a,b,zero_smul,zero_smul,sub_zero]

end
end Three.ExitNormal
