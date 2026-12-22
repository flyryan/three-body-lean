import PhaseMidpointSlice

/-! In the midpoint portion, preservation is equivalent to allowing complete apsidal fibers. -/
namespace Three.PhaseMidpoint
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot}


def closed (m : Data) (t : Edge) (ℓ : V ℝ) (T : Set Snapshot) :=
  ∀ r∈T, ∀ b∈PhaseCompass.level m t ℓ (m.energy r.1 r.2),
    ApsisEnergy.apsis m (PhaseExclusion.middle t) b=
      ApsisEnergy.apsis m (PhaseExclusion.middle t) r → b∈T

theorem persisting (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (v : T ⊆ whole m ℓ t true) (m₀ : T ⊆ PhaseSelect.midpoint t)
    (q : closed m t ℓ T) : m.Persists T := by
  intro I p z c s x i o d
  have y:=euler l w (v d) (m₀ d)
  have b:=(ApsisEnergy.same y).mp (contains_arc c i (holds o))
  exact q _ d _ b.1 b.2

theorem exact_test (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (v : T ⊆ whole m ℓ t true) (m₀ : T ⊆ PhaseSelect.midpoint t)
    (a : LineComplete.sliced m T) :
    m.Persists T ↔ closed m t ℓ T := by
  refine ⟨?_,persisting l w v m₀⟩
  intro u r i b y z
  have d:=euler l w (v i) (m₀ i)
  exact PhaseCompass.includes_hull a u (v i).1 i ((ApsisEnergy.same d).mpr ⟨y,z⟩)

theorem necessary (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (v : S ⊆ whole m ℓ t true) (a : LineComplete.polynomial m S) (u : m.Persists S) :
    LineComplete.polynomial m (portion t S) ∧ closed m t ℓ (portion t S) := by
  have g:=polynomial a (fun _ d=>(v d).1) t
  exact ⟨g,(exact_test (T:=portion t S) l w (fun _ i=>v i.1) (fun _ i=>i.2) g.sliced).mp (stays l w u v)⟩

end
end Three.PhaseMidpoint
