import CycleOutcomeCriterion

/-! A preserved family meeting a scalene motion with a noncollinear, nonequilateral velocity limit. -/
namespace Three.CycleOutcome
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid CycleTips
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : CycleTips.ordinary b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : S ⊆ m.shell E ℓ) (o : m.Persists S) (e : m.algebraicOnEnergy E S)
    (r₀ : (p s,w s)∈S)
include c i j a l k o e r₀

theorem families (f : scalene I p) (h : (cartEquations S).IsPrime) :
    (cartEquations S).height=(positionEquations S).height+4 ∧
    ¬finiteRates S ∧ (S=m.shell E ℓ ∨
      (∃ n : V ℝ,n≠0 ∧ S=slice m E ℓ n) ∨
      (ℓ=0 ∧ SpanSpace.saturated m E ℓ S ∧ wide m S)) := by
  have t := (criterion c i j a l (k r₀)).mpr f
  obtain ⟨g,z⟩:=OpenFamily.families k h o e r₀ t
  exact ⟨CycleHeight.full k h o e r₀ t,g,
    z.imp_right (Or.imp_right fun ⟨b₀,u,y,_⟩=>⟨b₀,u,y⟩)⟩

theorem observed (f : scalene I p) :
    (∀ t∈I,(instant (p t) (w t) ∧ ℓ≠0 ∧ {v : Triple | (p t,v)∈S}={w t}) ∨
      (¬instant (p t) (w t) ∧ Oval.Full S (p t))) ∧
    RateDate.dates I p S={t : ℝ | t∈I ∧ instant (p t) (w t)} ∧
    (RateDate.dates I p S).Subsingleton :=
  OpenFamily.observed c i j a.apart l k o e r₀ ((criterion c i j a l (k r₀)).mpr f)

theorem obstruction
    (d : ((cartEquations S).IsPrime ∧ finiteRates S) ∨ ¬(RateDate.dates I p S).Subsingleton) :
    ∃! t,IsoCartesian.pairs t (Trace.arc I p w) := by
  have y : ¬scalene I p := by
    intro f
    rcases d with ⟨h,u⟩|u
    · exact (families c i j a l k o e r₀ f h).2.1 u
    exact u (observed c i j a l k o e r₀ f).2.2
  have g := Classical.byContradiction fun z=>y ((exists_iff (w:=w)).mpr z)
  refine IsoCartesian.unique c i g ?_
  intro b₀
  have t := (IsoEqual.arc_iff c i).mpr b₀
  apply (CycleShape.represented j a l (S:=Trace.arc I p w) (w:=w) (Set.Subset.refl _)).2
  rintro _ ⟨u,k',rfl⟩
  exact t u k'

end
end Three.CycleOutcome
