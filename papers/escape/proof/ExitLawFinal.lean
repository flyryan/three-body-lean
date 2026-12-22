import ExitLawFamilies

/-! Both codimensions occur for every prescribed scalene velocity diagram and all masses. -/
namespace Three.ExitLaw
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ExitEntry ExitSpeed RealPhase.Data ExitWave ExitNormal RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitSpatial
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {I : Set ℝ} {z : ℝ → State} {p u₁ : ℝ → Triple} {w : Triple} {S : Set Snapshot}
  {d E : ℝ} {ℓ : V ℝ} {n : V ℝ}


theorem examples (m : Data) (a : Scalene v) (d : ℕ) (e : d=4 ∨ d=6) :
    ∃ I : Set ℝ, ∃ p u : ℝ → Triple, m.CartesianMotion I p u ∧ Ici (0:ℝ) ⊆ I ∧
      Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v) ∧
      (cartEquations (Trace.arc I p u)).height=d := by
  obtain ⟨⟨I,p,u,c,k,l,t⟩,⟨H,q,y,b,f,r,w⟩⟩:=ExitBoth.examples m a
  have h : (0:ℝ)∈I:=k Set.self_mem_Ici
  have i : (0:ℝ)∈H:=f Set.self_mem_Ici
  rcases e with rfl|rfl
  · have j : ∀ᶠ t in atTop,t∈H := (eventually_ge_atTop (0:ℝ)).mono fun _ z=>f z
    have z : (q 0,y 0)∈m.shell (m.energy (q 0) (y 0)) (m.angular (q 0) (y 0)) :=
      ⟨Trace.valid b _ (Trace.holds i),rfl,rfl⟩
    exact ⟨H,q,y,b,f,r,(ExitSpatial.equations b i j a r z (w 0 i)).2.2⟩
  exact ⟨I,p,u,c,k,l,(t 0 h).2⟩

end
end Three.ExitLaw
