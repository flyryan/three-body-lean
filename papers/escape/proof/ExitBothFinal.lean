import ExitBothRelative

/-! Construct planar and fully spatial physical motions with identical velocity limits. -/
namespace Three.ExitBoth
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve RealPhase.Data RealPhase.Data.Restriction ExitMirror Set ExitOffset ExitNormal
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track} {I : Set ℝ} {z : ℝ → State} {d : ℝ} {x : State} {r : Snapshot}


theorem prescribe (m : Data) (a : Scalene v) (w : Prop) :
    ∃ I : Set ℝ, ∃ p u : ℝ → Triple,
      m.CartesianMotion I p u ∧ Ici (0:ℝ) ⊆ I ∧
      Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v) ∧
      Tendsto (fun t=>(u t).pair) atTop (𝓝 v) ∧
      ∀ t∈I, StateType (pole v) w (p t,u t) := by
  obtain ⟨b,e⟩ := option a.open_area w
  obtain ⟨J,f,⟨c,j,q,r,_⟩,u⟩ := ExitOffset.attain m a.apart b
  have h : ∀ᶠ t in atTop,t∈J := (eventually_ge_atTop (0:ℝ)).mono fun _ x=>j x
  refine ⟨J,_,_,c.lift,j,by simp only [body_pair];exact q,
    by simp only [body_pair];exact r,?_⟩
  intro t i
  refine ⟨fun y=>?_,?_⟩
  · obtain ⟨n,k,d⟩:=(u a.open_area t i).mpr (e.mpr y)
    obtain ⟨s,l,o⟩ := (h.and (pole_fixed q (h.mono fun _ b=>propagate c i b k d) k)).exists
    rw [← actual a.open_area,relative,body_pair,body_pair,Prod.mk.eta]
    exact propagate c l i a.open_area o
  · intro y n k d
    rw [←actual k,relative,body_pair,body_pair,Prod.mk.eta] at d
    exact y (e.mp ((u a.open_area t i).mp ⟨n,k,d⟩))

theorem examples (m : Data) (a : Scalene v) :
    (∃ I : Set ℝ, ∃ p u : ℝ → Triple, m.CartesianMotion I p u ∧ Ici (0:ℝ) ⊆ I ∧
      Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v) ∧
      ∀ t∈I, Frame.inPlane (pole v) (p t,u t) ∧
        (cartEquations (Trace.arc I p u)).height=6) ∧
    (∃ I : Set ℝ, ∃ p u : ℝ → Triple, m.CartesianMotion I p u ∧ Ici (0:ℝ) ⊆ I ∧
      Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v) ∧
      ∀ t∈I, ∀ n : V ℝ,n≠0 → ¬Frame.inPlane n (p t,u t)) := by
  constructor
  · obtain ⟨I,p,u,c,j,q,_,r⟩:=prescribe m a True
    refine ⟨I,p,u,c,j,q,fun t i=>?_⟩
    have f := (r t i).1 trivial
    have h : ∀ᶠ s in atTop,s∈I := (eventually_ge_atTop (0:ℝ)).mono fun _ x=>j x
    have k : (p t,u t)∈PlaneGap.slice m (m.energy (p t) (u t))
        (m.angular (p t) (u t)) (pole v) := ⟨⟨Trace.valid c _ (Trace.holds i),rfl,rfl⟩,f⟩
    exact ⟨f,(ExitFlat.equations c i h a q k a.open_area).2.2⟩
  · obtain ⟨I,p,u,c,j,q,_,r⟩:=prescribe m a False
    exact ⟨I,p,u,c,j,q,fun t i=>(r t i).2 id⟩

end
end Three.ExitBoth
