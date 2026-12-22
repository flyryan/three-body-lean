import TwinForceFinal

/-! Exchanging consecutive edges is a force symmetry for equal end masses. -/
namespace Three.TwinFlip
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow PathForce SpanSpace TailAction OpenReading
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {i : Edge} {u w : V ℝ}


def exchange : Point →ₗ[ℝ] Point where
  toFun x := Sum.elim (edgeAt x .y) (edgeAt x .x)
  map_add' x y := by
    funext i
    cases i <;> simp only [edge_add,Pi.add_apply,Sum.elim_inl,Sum.elim_inr]
  map_smul' r x := by
    funext i
    cases i <;> simp only [edge_smul,Pi.smul_apply,Sum.elim_inl,Sum.elim_inr,RingHom.id_apply]

def other : Edge → Edge
  | .x => .y
  | .y => .x
  | .z => .z

lemma edge (x : Point) (i : Edge) :
    edgeAt (exchange x) i = edgeAt x (other i) := by
  have a : edgeAt (exchange x) .x = edgeAt x .y := by funext j; rw [at_x]; rfl
  have b : edgeAt (exchange x) .y = edgeAt x .x := by funext j; rw [at_y]; rfl
  cases i
  · exact a
  · exact b
  · rw [at_z,a,b,other,at_z,add_comm]

lemma distance (x : Point) (i : Edge) :
    RealPhase.dist (exchange x) i = RealPhase.dist x (other i) := by
  rw [RealPhase.dist,RealPhase.dist,edge]

lemma force (a : m.m₁=m.m₃) (x : Point) : exchange (A m x) = A m (exchange x) := by
  have xy (i : Fin 3) : exchange x (.inl i) = x (.inr i) := at_y _ _
  have yx (i : Fin 3) : exchange x (.inr i) = x (.inl i) := at_x _ _
  apply ExitMirror.edge_ext <;> rw [edge] <;> funext i <;>
    simp only [other,at_x,at_y,A,component,distance,edge,coeff,PathForce.axis,xy,yx,
      Sum.elim_inl,Sum.elim_inr,id_eq,Data.leftMass,Data.rightMass,a] <;> ring

theorem good (a : m.m₁=m.m₃) : TailAction.Good m exchange := by
  refine ⟨?_,force a⟩
  intro v p i
  rw [distance]
  exact p _

end
end Three.TwinFlip
