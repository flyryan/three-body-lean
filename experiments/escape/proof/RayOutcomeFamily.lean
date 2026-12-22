import RayOvalFinal

/-! Any larger preserved prime family off a fixed line has relative height four. -/
namespace Three.RayOutcome
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle 
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : RayCycle.target m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : S ⊆ m.shell E ℓ) (o : m.Persists S) (e : m.algebraicOnEnergy E S)
    (r₀ : (p s,w s)∈S)
include c i j a l k o e r₀

theorem families (f : ¬LineLaunch.AlongLine (p s,w s)) (h : (cartEquations S).IsPrime) :
    (cartEquations S).height=(positionEquations S).height+4 ∧
    ¬finiteRates S ∧ (S=m.shell E ℓ ∨
      (∃ n : V ℝ,n≠0 ∧ S=slice m E ℓ n) ∨
      (ℓ=0 ∧ SpanSpace.saturated m E ℓ S ∧ wide m S)) := by
  have t := (RayCount.criterion c i j a l (k r₀)).mpr f
  obtain ⟨g,z⟩:=OpenFamily.families k h o e r₀ t
  exact ⟨CycleHeight.full k h o e r₀ t,g,
    z.imp_right (Or.imp_right fun ⟨b₀,u,y,_⟩=>⟨b₀,u,y⟩)⟩

theorem finite (h : (cartEquations S).IsPrime) (g : finiteRates S) :
    LineLaunch.AlongLine (p s,w s) ∧ ℓ=0 ∧ ∀ t∈I,Oval.Full S (p t) := by
  have f : LineLaunch.AlongLine (p s,w s) := by
    by_contra u
    exact (families c i j a l k o e r₀ u h).2.1 g
  have d:=RayOval.chamber c i j a l f (show m.energy (p s) (w s)=E from (k r₀).2.1)
  exact ⟨f,(k r₀).2.2.symm.trans d.1,RayOval.all c i j a l f e (RateFamilies.contains c i o r₀)⟩

end
end Three.RayOutcome
