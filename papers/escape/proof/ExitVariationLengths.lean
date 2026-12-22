import ExitVariationProjected

/-! The first change in the three squared distances. -/
namespace Three.ExitVariation
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology Set ExitLift ExitPlane ImpulseSieve ExitLine ExitRead 
variable {v w q x y : Point} {m : Data} {δ g s t : ℝ} {j : Edge}
  {G D : ℝ → Point} {f : MvPolynomial Edge ℝ}


open ExitInitial ExitLowest
open ExitRank (impact curve)

def scaled (t : ℝ) (x : Point) (i : Edge) := speed x i/t^2
def correction (x : Point) (G : ℝ → Point) (t : ℝ) (i : Edge) :=
  ExitPlane.slope x (G t) i+t*speed (G t) i

theorem expand (v q : Point) (s : ℝ) (G : ℝ→Point) (t : ℝ) :
    scaled t (line s v q + t • G t)=
      query (speed v) (ExitPlane.slope v q) (speed q) s (correction (line s v q) G t) t := by
  funext i
  rw [scaled,query,correction,add_comm,←ExitLine.line,expansion,expansion]
  simp only [orbit,curve,RingHom.id_apply,ExitPlane.slope,cov,
    dot_comm (edgeAt (G t) i) (edgeAt (line s v q) i)]
  ring

theorem direction (v q y : Point) (s : ℝ) (i : Edge) :
    ExitPlane.slope (line s v q) y i=
      impact s (ExitPlane.slope v y) (ExitPlane.slope q y) i := by
  simp only [ExitPlane.slope,cov,line,PathForce.edge_add,PathForce.edge_smul,add_dot,mul_dot,impact]
  ring

end
end Three.ExitVariation
