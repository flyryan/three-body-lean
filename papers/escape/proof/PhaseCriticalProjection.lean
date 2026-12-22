import PhaseBearingFinal

/-! Pass from a labeled midpoint configuration to the first Kepler displacement. -/
namespace Three.PhaseCritical
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}

def scale : Edge → ℝ
  | .x => 1
  | .y => -(1/2)
  | .z => 1/2

lemma project (a : Axial.H t q=0) : Ruler.x q=scale t • B t q := by
  have d:=(PhaseExclusion.zero q t).mp a
  funext k
  have g:=congrFun d k
  cases t <;> simp only [scale,B,sides,PhaseExclusion.middle,Ruler.x,Ruler.y,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply] at g ⊢
  · ring
  · linear_combination (1/2)*g
  linear_combination -(1/2)*g

lemma force (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    Ruler.μ m (PhaseExclusion.middle t)*twin m t =
      |scale t|^3*(2*PhasePotential.sum m t) := by
  cases t <;> simp only [twin,Axial.left,Axial.right,Jacobi.opposite] at w <;>
    norm_num [Ruler.μ,PhaseExclusion.middle,Ruler.leftForce,Ruler.unitForce,scale,
      PhasePotential.sum,core,flank,twin,apex,Axial.left,Axial.right,Jacobi.opposite,w] <;> ring

lemma similar (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : ¬PhaseRegion.Active t r) : Alike m r (PhaseExclusion.middle t) := by
  have n:=not_or.mp a
  have q:=(PhaseExclusion.zero _ _).mp (not_ne_iff.mp n.1)
  exact ⟨q,(PhaseExclusion.zero _ _).mp (not_ne_iff.mp n.2),
    LineLaunch.same_force (PhaseExclusion.central w) q⟩

end
end Three.PhaseCritical
