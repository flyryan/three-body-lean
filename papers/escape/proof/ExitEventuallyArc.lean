import ExitEventuallyReturn

/-! Eventual nonvanishing is equivalent to failure of an identity on the arc. -/
namespace Three.ExitEventually
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitMotion ExitSpeed RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {P : Phase} {p u : ℝ → Triple}


theorem nonzero (c : m.CartesianMotion I p u) (j : ∀ᶠ t in atTop,t∈I)
    (h : Apart v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (b : P ∉ equationsOf (Trace.arc I p u)) :
    ∀ᶠ t in atTop,Window.along p u P t≠0 := by
  rcases late c.project j h l P with e|e
  · have zero : ∀ᶠ t in atTop,Window.along p u P t=0 := e
    obtain ⟨T,r⟩ := eventually_atTop.mp (zero.and j)
    have w : ∀ᶠ t in 𝓝[>] T,t≠T → Window.along p u P t≠0 :=
      (Window.isolated c b (r T le_rfl).2).filter_mono nhdsWithin_le_nhds
    have pos : ∀ᶠ t in 𝓝[>] T,T<t := self_mem_nhdsWithin
    obtain ⟨t,q,d⟩:=(w.and pos).exists
    exact False.elim (q d.ne' (r t d.le).1)
  · exact e

theorem finite (c : m.CartesianMotion I p u) (j : ∀ᶠ t in atTop,t∈I)
    (h : Apart v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (b : P ∉ equationsOf (Trace.arc I p u)) (i : s∈I) :
    {t : ℝ | s≤t ∧ Window.along p u P t=0}.Finite := by
  obtain ⟨R,r⟩ := eventually_atTop.mp ((nonzero c j h l b).and j)
  have d : Set.Icc s R ⊆ I := c.interval.Icc_subset i (r R le_rfl).2
  apply (Window.finite c b isCompact_Icc d).subset
  rintro t ⟨e,w⟩
  exact ⟨⟨e,le_of_not_gt (fun f=>(r _ f.le).1 w)⟩,w⟩

theorem after (c : m.CartesianMotion I p u) (j : ∀ᶠ t in atTop,t∈I)
    (i : s∈I) (w : s≤t) : t∈I := by
  obtain ⟨r,d,e⟩ := (j.and (eventually_ge_atTop t)).exists
  exact c.interval.Icc_subset i d ⟨w,e⟩

end
end Three.ExitEventually
