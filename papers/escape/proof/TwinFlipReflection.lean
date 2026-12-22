import TwinFlipSwap

/-! Combine the exchange with reflection in the perpendicular bisector. -/
namespace Three.TwinFlip
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow PathForce SpanSpace TailAction OpenReading
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {i : Edge} {u w : V ℝ}


def flip (n : V ℝ) := (ExitMirror.turn n).comp exchange

lemma edge_flip (n : V ℝ) (x : Point) (i : Edge) :
    edgeAt (flip n x) i=mirror n (edgeAt x (other i)) := by
  rw [flip,LinearMap.comp_apply,ExitMirror.edge,edge]

theorem preserves (a : m.m₁=m.m₃) (n : V ℝ) : TailAction.Good m (flip n) := by
  refine ⟨fun e => ExitMirror.away n ((good a).apart e),?_⟩
  intro v
  rw [flip,LinearMap.comp_apply,force a,ExitMirror.force]
  rfl

lemma interchange (e : u ⋆₃ u = w ⋆₃ w) : mirror (u-w) u = w ∧ mirror (u-w) w = u := by
  by_cases j : u-w=0
  · rw [j,sub_eq_zero.mp j]
    simp [mirror]
  have k := ImpulseGeometry.self_ne j
  have c : 2*((u-w) ⋆₃ u)/((u-w) ⋆₃ (u-w))=1 := by
    apply (div_eq_iff k).mpr
    rw [sub_dot,dot_sub,sub_dot,sub_dot,dot_comm w u]
    linear_combination e
  have l : 2*((u-w) ⋆₃ w)/((u-w) ⋆₃ (u-w))= -1 := by
    apply (div_eq_iff k).mpr
    rw [sub_dot,dot_sub,sub_dot,sub_dot,dot_comm w u]
    linear_combination e
  rw [mirror,mirror,c,l,one_smul,neg_one_smul]
  constructor <;> abel

end
end Three.TwinFlip
