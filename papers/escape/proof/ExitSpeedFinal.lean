import ExitSpeedGravity

/-! An ordinary exit supplies all scaled continuation states. -/
namespace Three.ExitSpeed
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {Q V A : ℝ→ℝ} {u : ℝ}


theorem represented (c : m.Motion I z) (j : ∀ᶠ t in atTop,t∈I)
    (h : Scalene v) (l : flight v z) : ∀ᶠ t in atTop,fits m (z t) :=
  later m h l (velocity c j h.apart l)

end
end Three.ExitSpeed
