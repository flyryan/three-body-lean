import PhaseRadiusDerivative

/-! Constant separation of the equal pair at a persistent midpoint fixes the tangential speed. -/
namespace Three.PhaseRadius
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


lemma edge_norm (t : Edge) : 0 < |PhaseCritical.scale t| := by
  cases t <;> norm_num [PhaseCritical.scale]

theorem balance (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : m.Valid r) (n : ¬Active t r)
    (z : B t r.2.pair ⋆₃ B t r.2.pair + B t r.1.pair ⋆₃ B t (m.acceleration r.1).pair=0) :
    RealPhase.dist r.1.pair t*(B t r.2.pair ⋆₃ B t r.2.pair)*twin m t=
      2*PhasePotential.sum m t := by
  have f:=PhaseCritical.similar w n
  have d:=base_pos (Axial.base_ne a t)
  have p:=edge_norm t
  have v:=PhaseCritical.radius (not_ne_iff.mp (not_or.mp n).1)
  change len (Ruler.x r.1.pair)=_ at v
  have y (c : ℝ) : B t (c • r.1.pair)=c • B t r.1.pair:=Axial.scale c t false _
  rw [f.acceleration,y,dot_mul,←base_sq t r.1.pair,v] at z
  have h:=PhaseCritical.force w
  have e : RealPhase.dist r.1.pair t*(B t r.2.pair ⋆₃ B t r.2.pair)*
      |PhaseCritical.scale t|^3=Ruler.μ m (PhaseExclusion.middle t):=by
    field_simp at z
    linarith only [z]
  apply mul_right_cancel₀ (pow_ne_zero 3 p.ne')
  rw [mul_right_comm _ (twin m t),e,h,mul_comm]

end
end Three.PhaseRadius
