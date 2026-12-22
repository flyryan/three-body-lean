import ExitTiltRankFinal

/-! A spatial snapshot forces seven independent phase readings on the original Newtonian motion. -/
namespace Three.ExitSpatial
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ExitEntry ExitSpeed RealPhase.Data ExitWave ExitNormal RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {I : Set ℝ} {z : ℝ → State} {p u₁ : ℝ → Triple} {w : Triple} {S : Set Snapshot}
  {d E : ℝ} {ℓ : V ℝ} {n : V ℝ}


def outside (r : Snapshot) : Prop := ∀ n : V ℝ,n≠0 → ¬inPlane n r

lemma stays (c : m.CartesianMotion I p u₁) (i : s∈I) (k : t∈I)
    (w : outside (p s,u₁ s)) : outside (p t,u₁ t) := by
  intro n y z
  exact w n y (Trace.keep_plane (Trace.valid c _ (Trace.holds k)) z _
    (Trace.contains_arc c k (Trace.holds i)))

theorem seven (c : m.CartesianMotion I p u₁) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Scalene v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (w : outside (p s,u₁ s)) :
    ∃ x : ExitDefect.Seven → Phase, Three.Radial.Free sc (equationsOf (Trace.arc I p u₁)) x := by
  obtain ⟨t,k,v,b,g,d,H,y,r,e,t₀⟩:=(j.and (ExitSpeed.represented c.project j a l)).exists
  have n : ExitTransverse.cut v b≠0 := by
    intro h
    obtain ⟨n,j,z⟩ := (ExitNormal.classified e r y.open_area).mpr (ExitTransverse.zero.mp h)
    rw [t₀] at z
    exact stays c i k w n j ((ExitNormal.actual j).mp z)
  obtain ⟨h,z⟩:=TailChart.solve m (ExitFlight.safe y m one_ne_zero)
  exact ExitDefect.chart c k y r e t₀ z
    (ExitTiltRank.rank y (ExitDefect.positive r).ne' z n)

end
end Three.ExitSpatial
