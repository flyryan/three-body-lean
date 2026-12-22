import ExitSpatialArc

/-! The smallest invariant algebraic set through a spatial scalene exit is the full physical level. -/
namespace Three.ExitSpatial
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ExitEntry ExitSpeed RealPhase.Data ExitWave ExitNormal RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {I : Set ℝ} {z : ℝ → State} {p u₁ : ℝ → Triple} {S : Set Snapshot}
  {d E : ℝ} {ℓ : V ℝ} {n : V ℝ}


variable (c : m.CartesianMotion I p u₁) (i : s∈I) (j : ∀ᶠ t in atTop,t∈I)
    (a : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (k : (p s,u₁ s)∈m.shell E ℓ) (w : outside (p s,u₁ s))

lemma spin (k : (p s,u₁ s)∈m.shell E ℓ) (w : outside (p s,u₁ s)) : ℓ≠0 := by
  rintro rfl
  obtain ⟨n,y,z⟩:=Trace.state_plane k
  exact w n y z

include c i j a l k w

theorem hull : Trace.hull m (p s,u₁ s)=m.shell E ℓ :=
  ExitDefect.complete c i k (spin k w) (seven c i j a l w)

theorem equations :
    equationsOf (Trace.arc I p u₁)=equationsOf (m.shell E ℓ) ∧
    cartEquations (Trace.arc I p u₁)=cartEquations (m.shell E ℓ) ∧
    (cartEquations (Trace.arc I p u₁)).height=4 := by
  have y:=hull c i j a l k w
  have t:=(Trace.same_equations c i).1
  rw [y] at t
  refine ⟨?_,t,by rw [t];exact (m.shell_real E ℓ).2.2.2.2⟩
  rw [Trace.exact_ideal c i,←Trace.equations k.1,y]

end
end Three.ExitSpatial
