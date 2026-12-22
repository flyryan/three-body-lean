import ExitScaleneFree

/-! An all-degree result in the three original positions, in any inertial frame. -/
namespace Three.ExitScalene
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry ExitSpeed RealPhase.Data ExitTransfer
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {p u : ℝ→Triple} {S : Set Snapshot}


lemma slopes {w : Triple}
    (a : Tendsto (fun t=>t⁻¹ • (p t).a) atTop (𝓝 w.a))
    (b : Tendsto (fun t=>t⁻¹ • (p t).b) atTop (𝓝 w.b))
    (d : Tendsto (fun t=>t⁻¹ • (p t).c) atTop (𝓝 w.c)) :
    Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 w.pair) := by
  apply tendsto_pi_nhds.mpr
  rintro (i|i)
  · have r := b.sub a
    simp only [←smul_sub] at r
    exact tendsto_pi_nhds.mp r i
  · have r := d.sub b
    simp only [←smul_sub] at r
    exact tendsto_pi_nhds.mp r i

theorem cartesian {w : Triple} (c : Newton m I p u) (j : ∀ᶠ t in atTop, t∈I)
    (h : Scalene w.pair)
    (a : Tendsto (fun t=>t⁻¹ • (p t).a) atTop (𝓝 w.a))
    (b : Tendsto (fun t=>t⁻¹ • (p t).b) atTop (𝓝 w.b))
    (d : Tendsto (fun t=>t⁻¹ • (p t).c) atTop (𝓝 w.c))
    (e : ∀ t∈I, MvPolynomial.eval (lengths (p t)) f=0) : f=0 :=
  free c j h (slopes a b d) e

end
end Three.ExitScalene
