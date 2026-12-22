import ExitMirrorMap

/-! The reflection transports the Newton acceleration and the divided force. -/
namespace Three.ExitMirror
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve 
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track}


open ExitWave
lemma column (n : V ℝ) (m : Data) (v : Point) (g : ℝ) (i : Edge) (x : V ℝ) :
    turn n (ExitColumn.act m v g i x)=ExitColumn.act m (turn n v) g i (mirror n x) := by
  apply edge_ext <;>
    rw [edge,ExitColumn.edge,ExitColumn.edge,mirror_smul,ExitColumn.wt,ExitColumn.wt,
      invCube,invCube,dist]

lemma force (n : V ℝ) (m : Data) (v : Point) :
    turn n (A m v)=A m (turn n v) := by
  have z (x : Point) : tri (ExitColumn.drive m x (-1))=A m x := by
    simpa only [neg_neg,one_smul] using ExitColumn.total_drive m x (-1)
  rw [←z,←z (turn n v)]
  simp only [tri,ExitColumn.drive,map_add,column,edge]

def reflect (n : V ℝ) (H : Track) : Track := fun i=>
  ⟨fun r=>turn n (view H r) i,continuous_apply i |>.comp
    ((turn n).continuous_of_finiteDimensional.comp (view_cont H))⟩

lemma read (n : V ℝ) (H : Track) (r : J) :
    view (reflect n H) r=turn n (view H r) := rfl

lemma along (n : V ℝ) (v : Point) (H : Track) (r : J) :
    view (state (turn n v) (reflect n H)) r=turn n (view (state v H) r) := by
  rw [TailChart.line,TailChart.line,read,map_add,map_smul]

lemma safe (n : V ℝ) (p : Safe (state v H)) :
    Safe (state (turn n v) (reflect n H)) := by
  intro r
  rw [along]
  exact away n (p r)

end
end Three.ExitMirror
