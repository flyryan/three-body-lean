import ExitUniformMatch

/-! Every scalene separated outgoing solution in the chart has algebraically independent squared distances. -/
namespace Three.ExitUniform
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology PathForce TailKernel TailChart TailFlight ExitPlane ExitVariation ExitFlight ExitLog ExitInput
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {h u : Params → Track}


theorem outgoing (p : Sol m g v b H) (n : g≠0) (a : Scalene v)
    (w : holds m g v b H f) : f=0 := by
  obtain ⟨u,e⟩:=TailChart.solve m (free_zero p.away)
  obtain ⟨h,r⟩:=TailChart.solve m (ExitFlight.safe a m one_ne_zero)
  exact ExitFlight.family a one_ne_zero n r (provide e r n (ExitInput.law e n p w))

end
end Three.ExitUniform
