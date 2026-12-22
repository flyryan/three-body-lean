import ExitOrdinaryChart

/-! The equation ideal and every infinite future set of observation dates. -/
namespace Three.ExitOrdinary
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ExitEntry ExitSpeed RealPhase.Data ExitSensor
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {I : Set ℝ} {z : ℝ → State} {p u₁ : ℝ → Triple} {w : Triple}


open ExitScalene

lemma relative_arc (c : m.Motion I (fun t=>relative (p t,u₁ t))) (j : ∀ᶠ t in atTop,t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v)) :
    ∃ x : Label → Phase, Three.Radial.Free sc (equationsOf (Trace.arc I p u₁)) x := by
  obtain ⟨x,a⟩ := any c j h l
  exact ⟨x,fun _ e=>a _ (Trace.on_arc.mp e)⟩

theorem ordinary (c : m.CartesianMotion I p u₁) (j : ∀ᶠ t in atTop,t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v)) :
    ∃ x : Label → Phase, Three.Radial.Free sc (equationsOf (Trace.arc I p u₁)) x :=
  relative_arc c.project j h l

theorem free (c : Newton m I p u₁) (j : ∀ᶠ t in atTop,t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v)) :
    ∃ x : Label → Phase, Three.Radial.Free sc (equationsOf (Trace.arc I p u₁)) x :=
  relative_arc c.project j h l

lemma finite (c : Newton m I p u₁) (j : ∀ᶠ t in atTop,t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (a : P ∉ equationsOf (Trace.arc I p u₁)) (i : s∈I) :
    {t : ℝ | s≤t ∧ Window.along p u₁ P t=0}.Finite := by
  have b : P ∉ equationsOf (Trace.arc I (fun t=>m.body (p t).pair)
      (fun t=>m.body (u₁ t).pair)) := by
    simpa only [Trace.on_arc,relative,body_pair] using a
  simpa only [Window.along,Window.point,relative,body_pair] using ExitEventually.finite c.center j
    h.apart (by simpa only [body_pair] using l) b i

end
end Three.ExitOrdinary
