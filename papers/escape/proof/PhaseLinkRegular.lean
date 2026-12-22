import PhaseLinkConic

/-! Closures of endpoint-regular rational functions under the two choices of rotating radius and the energy formula. -/
namespace Three.PhaseLink
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ : ℝ→ℝ} {η : ℝ}

lemma widths (j : Bool) (x : Regular f₁) (y : Regular f₂) :
    Regular (fun s=>width j (f₁ s) (f₂ s)) := by
  cases j
  · exact y
  exact x

lemma amount (m : Data) (h : ℝ) (t : Edge) (l : ℓ≠0)
    (x : Regular f₁) (y : Regular f₂) (z : Regular f₃) (b : Regular f₄)
    (p : f₁ 0≠0) (u : f₁ 1≠0) (r : f₃ 0≠0) (v : f₃ 1≠0)
    (n : width j (f₁ 0) (f₂ 0)≠0) (d : width j (f₁ 1) (f₂ 1)≠0) :
    Regular (fun s=>budget m h t j ℓ (f₁ s) (f₂ s) (f₃ s) (f₄ s)) := by
  have g:=(widths j x y).sq
  have k:=(Regular.const (toll m t j ℓ)).div g (pow_ne_zero 2 n) (pow_ne_zero 2 d)
  have i:=((Regular.const h).add ((Regular.const (core m t)).div x p u)).add
    ((Regular.const (flank m t)).div z r v)
  have a:=(Regular.const 2).mul (i.sub k)
  have w:=((Regular.const (mu m t (!j))).mul g).mul b.sq
  have f:=(coefficient m t j l).ne'
  exact (a.sub w).div (Regular.const _) f f

lemma near_pos (z : Regular f₁) (p : 0<f₁ 0) : ∀ᶠ s in 𝓝 (0:ℝ), 0<f₁ s :=
  z.cont.eventually (lt_mem_nhds p)

lemma near_ne (z : Regular f₁) (p : f₁ 0≠0) : ∀ᶠ s in 𝓝 (0:ℝ), f₁ s≠0 :=
  z.cont.eventually (isOpen_ne.mem_nhds p)

end
end Three.PhaseLink
