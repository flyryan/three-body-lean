import ExitScaleneRatesFinal

/-! The height and all polynomial laws in both cases. -/
namespace Three.ExitLaw
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ExitEntry ExitSpeed RealPhase.Data ExitWave ExitNormal RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitSpatial
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {I : Set ℝ} {z : ℝ → State} {p u₁ : ℝ → Triple} {w : Triple} {S : Set Snapshot}
  {d E : ℝ} {ℓ : V ℝ} {n : V ℝ}


variable (c : m.CartesianMotion I p u₁) (i : s∈I) (j : ∀ᶠ t in atTop,t∈I)
    (a : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (k : (p s,u₁ s)∈m.shell E ℓ)

def detects (r : Snapshot) (S : Set Snapshot) (d : ℕ) :=
  Trace.hull m r=S ∧ equationsOf (Trace.arc I p u₁)=equationsOf S ∧
    cartEquations (Trace.arc I p u₁)=cartEquations S ∧
    (cartEquations (Trace.arc I p u₁)).height=d

include c i j a l k
theorem classify :
    (ℓ≠0 ∧ (∀ t∈I,outside (p t,u₁ t)) ∧
      detects (m:=m) (I:=I) (p:=p) (u₁:=u₁) (p s,u₁ s) (m.shell E ℓ) 4) ∨
    (∃ n : V ℝ,n≠0 ∧ (∀ t∈I,inPlane n (p t,u₁ t)) ∧
      detects (m:=m) (I:=I) (p:=p) (u₁:=u₁) (p s,u₁ s) (slice m E ℓ n) 6) := by
  by_cases w : outside (p s,u₁ s)
  · exact Or.inl ⟨ExitSpatial.spin k w,fun _ t=>stays c i t w,ExitSpatial.hull c i j a l k w,
      ExitSpatial.equations c i j a l k w⟩
  unfold outside at w
  push Not at w
  obtain ⟨n,z,y⟩:=w
  have h : (p s,u₁ s)∈slice m E ℓ n:=⟨k,y⟩
  exact Or.inr ⟨n,z,fun _ t=>Trace.keep_plane k.1 y _ (Trace.contains_arc c i (Trace.holds t)),
    ExitFlat.complete c i j a l h z,ExitFlat.equations c i j a l h z⟩

end
end Three.ExitLaw
