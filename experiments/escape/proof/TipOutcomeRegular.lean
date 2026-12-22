import TipIntervalsFinal

/-! Physical hull and family alternatives away from both exceptional launch tests. -/
namespace Three.TipOutcome
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle TipCriterion ImpulseSieve
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Entry m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
include c i j a l

theorem classify (k : (p s,w s)∈m.shell E ℓ) (f : ¬special m b (p s,w s)) :
    (ℓ≠0 ∧ (∀ t∈I,outside (p t,w t)) ∧
      ExitLaw.detects (m:=m) (I:=I) (p:=p) (u₁:=w) (p s,w s) (m.shell E ℓ) 4) ∨
    (∃ n : V ℝ,n≠0 ∧ (∀ t∈I,inPlane n (p t,w t)) ∧
      ExitLaw.detects (m:=m) (I:=I) (p:=p) (u₁:=w) (p s,w s) (slice m E ℓ n) 6) :=
  OpenLaw.classify c i k ((TipCriterion.criterion c i j a l k).mpr f)

variable
    (k : S ⊆ m.shell E ℓ) (o : m.Persists S) (e : m.algebraicOnEnergy E S)
    (r₀ : (p s,w s)∈S)
include k o e r₀

theorem families (f : ¬special m b (p s,w s)) (h : (cartEquations S).IsPrime) :
    (cartEquations S).height=(positionEquations S).height+4 ∧
    ¬finiteRates S ∧ (S=m.shell E ℓ ∨
      (∃ n : V ℝ,n≠0 ∧ S=slice m E ℓ n) ∨
      (ℓ=0 ∧ SpanSpace.saturated m E ℓ S ∧ wide m S)) := by
  have t := (TipCriterion.criterion c i j a l (k r₀)).mpr f
  obtain ⟨g,z⟩:=OpenFamily.families k h o e r₀ t
  exact ⟨CycleHeight.full k h o e r₀ t,g,
    z.imp_right (Or.imp_right fun ⟨b₀,u,y,_⟩=>⟨b₀,u,y⟩)⟩


end
end Three.TipOutcome
