import PhaseCompassLaunch

/-! The Kepler vector at the prescribed turning radius is a fixed multiple of the heading. -/
namespace Three.PhaseCompass
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim ApsisEnergy
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {d J : ℝ}


def factor (m : Data) (t : Edge) (ℓ : V ℝ) (k : ℝ) :=
  let q:=PhaseExclusion.middle t
  let R:=separation m t ℓ
  let a:=PhaseCritical.scale t
  (specific m q k+Ruler.μ m q/(|a| * R))*a*R

lemma radial (a : tangent m t ℓ e r) :
    Ruler.x r.1.pair ⋆₃ Ruler.x r.2.pair=0 := by
  obtain ⟨n,b⟩:=PhaseRim.middle a
  rw [PhaseCritical.project a.2.2.1,PhaseCritical.project (not_ne_iff.mp (not_or.mp n).2),
    mul_dot,dot_mul,b,mul_zero,mul_zero]

lemma coefficient {q : ℝ} (a : r∈locus m q k ℓ)
    (b : Ruler.x r.1.pair ⋆₃ Ruler.x r.2.pair=0) :
    apsis m q r=(specific m q k+Ruler.μ m q/LineKepler.radius r) • Ruler.x r.1.pair := by
  have d:=ApsisEnergy.reading a.1 a.2
  rw [LineKepler.energy,Hodograph.energy] at d
  rw [apsis,LineKepler.eccentric,Hodograph.eccentric,LineKepler.moment,double_cross,
    dot_comm (Ruler.x r.2.pair) (Ruler.x r.1.pair),b,zero_smul,sub_zero,
    LineKepler.bearing,smul_smul,←sub_smul]
  congr 1
  rw [mul_div_assoc] at d
  rw [←div_eq_mul_inv]
  linarith only [d]

theorem heading (a : tangent m t ℓ e r)
    (y : r∈level m t ℓ k) (x : B t r.1.pair=separation m t ℓ • X) :
    apsis m (PhaseExclusion.middle t) r=factor m t ℓ k • X := by
  rw [coefficient y (radial a),PhaseCritical.radius a.2.2.1,a.2.1,
    PhaseCritical.project a.2.2.1,x,smul_smul,smul_smul]
  rfl

end
end Three.PhaseCompass
