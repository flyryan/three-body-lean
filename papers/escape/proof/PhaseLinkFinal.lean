import PhaseLinkSegment

/-! A rational family between the physical two-choice region and any signed candidate. -/
namespace Three.PhaseLink
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ : ℝ→ℝ} {η : ℝ}

theorem link (l : ℓ≠0) (a : Available m h t j ℓ)
    (p : A≠0) (u : R≠0) (n : width j A D≠0) (q : R^2=A^2+D^2) (β : ℝ) :
    ∃ x y z b : ℝ→ℝ, Segment m h t j ℓ x y z b ∧
       x 1=A ∧ y 1=D ∧ z 1=R ∧ b 1=β := by
  obtain ⟨x,y,z,g,f,k,o,energy⟩:=a
  obtain ⟨i,ni,hi,ci⟩:=coordinate g.ne' k
  obtain ⟨j₁,nj,hj,cj⟩:=coordinate p q
  refine ⟨line x A,fun t=>altitude (line x A t) (line i j₁ t),
    fun t=>side (line x A t) (line i j₁ t),line 0 β,?_,by simp,?_,?_,by simp⟩
  · apply segment m h t l (path x A) (path i j₁) (path 0 β)
    all_goals simp only [PhasePath.start,finish,hi,hj,ci,cj]
    all_goals assumption
  · simpa only [finish] using hj
  simpa only [finish] using cj

end
end Three.PhaseLink
