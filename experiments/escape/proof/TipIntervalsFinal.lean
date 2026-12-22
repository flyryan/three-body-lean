import TipIntervalsCoordinate

/-! Any polynomial certifying finitely many velocities must vanish on every placement of this arc. -/
namespace Three.TipIntervals
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle TipCriterion MvPolynomial RateHull RateWidth RateModel RateDates
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Entry m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (e : m.algebraicOnEnergy E S) (y : Trace.arc I p w⊆S)
include c i j a l e y

theorem dates : (Ici s ∩ RateDate.dates I p S).Finite := by
  obtain ⟨_,_,f⟩:=choice c i j a l
  apply f.subset
  intro t k
  exact ⟨k.1,fun x=>RateWidth.infinite (x E S e y) k.2.2⟩

theorem trapped (g : R)
    (k : ∀ q : Triple,eval q.pair g≠0 → (fibre S q).Finite) :
    ∀ t∈I,eval (p t).pair g=0 := by
  have u : ∀ r∈Trace.arc I p w,eval r.1.pair g=0 :=
    RateFamilies.exceptional (g:=g) (S:=S) c i (TipCriterion.free c i j a l) e y k
  exact fun t z=>u (p t,w t) (Trace.holds z)

end
end Three.TipIntervals
