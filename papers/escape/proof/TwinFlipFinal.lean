import TwinFlipReflection

/-! The velocity is fixed and every fixed pair has equal lengths. -/
namespace Three.TwinFlip
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow PathForce SpanSpace TailAction OpenReading
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {i : Edge} {u w : V ℝ}


def chord (v : Point) := edgeAt v .x - edgeAt v .y

theorem fixes (h₀ : balance v = 0) : flip (chord v) v = v := by
  have a := interchange (u:=edgeAt v .x) (w:=edgeAt v .y) (sub_eq_zero.mp h₀)
  apply ExitMirror.edge_ext
  · rw [edge_flip]
    exact a.2
  rw [edge_flip]
  exact a.1

theorem equal (k : flip n x = x) : balance x=0 := by
  have z := edge_flip n x .x
  rw [k,other] at z
  rw [balance,ImpulseSieve.speed,ImpulseSieve.speed,norm2,norm2,z,mirror_dot,sub_self]

end
end Three.TwinFlip
