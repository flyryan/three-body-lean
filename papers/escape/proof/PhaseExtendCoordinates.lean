import PhaseExtendSlide

/-! The twelve relative Cartesian readings are affine functions of the free axial rate. -/
namespace Three.PhaseExtend
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}

lemma position (m : Data) (t : Edge) (j : Bool) (X Y : V ℝ)
    (x : Regular f₁) (y : Regular f₂) (i : Idx) :
    Regular (fun s=>(site m t j X Y (f₁ s) (f₂ s)).pair i) := by
  simp only [site,body_pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ((widths (!j) x y).mul (Regular.const _)).add ((widths j x y).mul (Regular.const _))

lemma velocity (m : Data) (t : Edge) (j : Bool) (ℓ : V ℝ) (u : Y ⋆₃ Y=1)
    (x : Regular f₁) (b : Regular f₄) (n : f₁ 0≠0) (k : f₁ 1≠0) (i : Idx) :
    LinearAfter W (fun s a=>(PhaseRates.rate m t j ℓ (f₁ s • Y) a (f₄ s)).pair i) := by
  simp only [vector m t j ℓ u,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have z:=((x.sq.inv (pow_ne_zero 2 n) (pow_ne_zero 2 k)).mul x)
  let v:=Stretch.slide t j ℓ i
  let w:=Stretch.slide t (!j) Y i
  let d:=Stretch.slide t (!j) (turn m t j ℓ ×₃ Y) i
  refine ⟨_,_,((b.mul x).mul (Regular.const w)).add (z.mul (Regular.const d)),Regular.const v,?_⟩
  intro s a _
  dsimp only [v,w,d]
  rw [add_comm (a * _),mul_comm a]

theorem coordinates (g : Segment m h t j ℓ f₁ f₂ f₃ f₄) (d : Basis j ℓ e X Y)
    (i : Idx ⊕ Idx) : LinearAfter W
    (fun s a=>cartVars (PhaseResolve.start m t j ℓ X Y (f₁ s) (f₂ s) a (f₄ s)) i) := by
  cases i with
  | inl i => exact velocity m t j ℓ d.2.1 (widths j g.base g.depth) g.slope g.initial g.target i
  | inr i => exact (position m t j X Y g.base g.depth i).lift

end
end Three.PhaseExtend
