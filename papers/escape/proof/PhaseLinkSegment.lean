import PhaseLinkRegular

/-! The needed denominators only have to be nonzero at the endpoints. -/
namespace Three.PhaseLink
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ : ℝ→ℝ} {η : ℝ}

structure Segment (m : Data) (h : ℝ) (t : Edge) (j : Bool) (ℓ : V ℝ)
    (x y z b : ℝ→ℝ) : Prop where
  base : Regular x
  depth : Regular y
  length : Regular z
  slope : Regular b
  initial : width j (x 0) (y 0)≠0
  target : width j (x 1) (y 1)≠0
  rule : Regular (fun s=>budget m h t j ℓ (x s) (y s) (z s) (b s))
  surplus : 0<budget m h t j ℓ (x 0) (y 0) (z 0) (b 0)
  positive : ∀ᶠ s in 𝓝 (0:ℝ),
    0<x s ∧ 0<z s ∧ (z s)^2=(x s)^2+(y s)^2 ∧ width j (x s) (y s)≠0

theorem segment (m : Data) (h : ℝ) (t : Edge) (l : ℓ≠0)
    (x : Regular f₁) (y : Regular f₂) (b : Regular f₄)
    (p : 0<f₁ 0) (u : f₁ 1≠0) (i : f₂ 0≠0) (o : f₂ 1≠0)
    (r : 0<side (f₁ 0) (f₂ 0)) (v : side (f₁ 1) (f₂ 1)≠0)
    (n : width j (f₁ 0) (altitude (f₁ 0) (f₂ 0))≠0)
    (d : width j (f₁ 1) (altitude (f₁ 1) (f₂ 1))≠0)
    (a : 0<budget m h t j ℓ (f₁ 0) (altitude (f₁ 0) (f₂ 0)) (side (f₁ 0) (f₂ 0)) (f₄ 0)) :
    Segment m h t j ℓ f₁ (fun s=>altitude (f₁ s) (f₂ s)) (fun s=>side (f₁ s) (f₂ s)) f₄ := by
  have g:=altitude_reg x y i o
  have f:=side_reg x y i o
  refine ⟨x,g,f,b,n,d,amount m h t l x g f b p.ne' u r.ne' v n d,a,?_⟩
  filter_upwards [near_pos x p,near_pos f r,near_ne y i,near_ne (widths j x g) n] with s P Q I N
  exact ⟨P,Q,equation (f₁ s) I,N⟩

end
end Three.PhaseLink
